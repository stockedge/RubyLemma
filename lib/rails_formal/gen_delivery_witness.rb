# frozen_string_literal: true
require_relative "gen_delivery_sqlite"

module RailsFormal
  module GenDeliveryWitness
    DELIVERY = File.read(File.join(__dir__,"delivery_witness.lean"),encoding:"UTF-8")

    def expand_auto_retry(spec)
      jobs,plans,limit = spec.values_at("jobs","auto_retry","max_retries")
      @restart_after_retry = spec.fetch("restart_after_retry",false)
      raise ArgumentError,"invalid retry policy" unless (spec.keys - %w[jobs auto_retry max_retries restart_after_retry db job_deltas db_partitions invariants]).empty? &&
        [true,false].include?(@restart_after_retry) &&
        Integer === limit && limit.between?(0,126) && Array === jobs && jobs.size.between?(1,32) &&
        jobs.all?(String) && jobs.uniq == jobs && Hash === plans && plans.size == jobs.size
      @retry_limit = limit
      @retry_plans = jobs.map do |key|
        xs = plans[key]
        raise ArgumentError,"invalid retry outcomes" unless Array === xs && xs.size.between?(1,127) &&
          (xs - %w[raise_before raise_after ok]).empty? && (xs.include?("ok") || xs.size > limit)
        xs
      end
      program = jobs.map { |key| ["enqueue",key] }
      jobs.each_with_index do |key,i|
        @retry_plans[i].take(limit+1).each do |r|
          program << ["once",key,[r]]
          break if r == "ok"
        end
      end
      raise ArgumentError,"retry horizon" if program.size > 128
      {"jobs"=>jobs,"threads"=>[program],"db"=>delivery_database(spec,jobs),"invariants"=>spec.fetch("invariants",[])}
    end

    def delivery_database(spec,jobs)
      db = spec.fetch("db",{})
      @job_deltas = spec.fetch("job_deltas",{})
      raise ArgumentError,"invalid job deltas" unless Hash === db && db.keys.all?(String) &&
        Hash === @job_deltas && @job_deltas.all? { |job,changes|
          jobs.include?(job) && Hash === changes && (changes.keys - db.keys).empty? && changes.values.all?(Integer)
        }
      if spec.key?("db_partitions")
        parts = spec["db_partitions"]
        raise ArgumentError,"invalid DB partition" unless Array === parts && parts.size.between?(2,9) &&
          parts.all? { |part| Array === part && !part.empty? && part.all?(String) } &&
          parts.flatten(1).sort == db.keys.sort
        @routes = db.keys.map { |key| parts.index { |part| part.include?(key) } }
      end
      db
    end

    def expand_fifo(spec)
      jobs,batches = spec.values_at("jobs","fifo")
      raise ArgumentError,"invalid FIFO schedule" unless (spec.keys - %w[jobs fifo db job_deltas invariants db_partitions]).empty? &&
        Array === jobs && jobs.size.between?(1,32) && jobs.all?(String) && jobs.uniq == jobs &&
        Array === batches && !batches.empty? && jobs.size + batches.size <= 128
      pending,program,seen = [],[],{}
      db = delivery_database(spec,jobs)
      @fifo_pending = {0=>[]}
      batches.each do |batch|
        arrivals,outcome = batch
        raise ArgumentError,"invalid FIFO batch" unless Array === batch && batch.size == 2 &&
          Array === arrivals && %w[ok retry crash drop].include?(outcome)
        arrivals.each do |key|
          raise ArgumentError,"invalid FIFO arrival" unless jobs.include?(key) && !seen[key]
          seen[key] = true
          pending << key
          program << ["enqueue",key]
        end
        raise ArgumentError,"empty FIFO dispatch" if pending.empty?
        key = pending.shift
        program << ["once",key,[outcome]]
        pending << key if %w[retry crash].include?(outcome)
        @fifo_pending[program.length] = pending.dup
      end
      raise ArgumentError,"missing FIFO arrival" unless seen.size == jobs.size
      @fifo = batches
      {"jobs"=>jobs,"threads"=>[program],"db"=>db,"invariants"=>spec.fetch("invariants",[])}
    end

    def expand_rotation(spec)
      jobs,plans = spec.values_at("jobs","round_robin")
      raise ArgumentError,"invalid rotation" unless (spec.keys - %w[jobs round_robin]).empty? &&
        Array === jobs && jobs.size.between?(1,32) && jobs.all?(String) && jobs.uniq == jobs &&
        Hash === plans && plans.size == jobs.size && jobs.all? { |j| plans.key?(j) }
      @rotation = jobs.map { |j| plans.fetch(j) }
      raise ArgumentError,"invalid outcomes" unless @rotation.all? { |xs|
        Array === xs && !xs.empty? && (xs - %w[retry crash ok drop]).empty? &&
          (xs.take(xs.length-1) - %w[retry crash]).empty?
      }
      rounds = @rotation.map(&:length).max
      raise ArgumentError,"invalid rotation horizon" unless jobs.size*(rounds+1) <= 128 &&
        @rotation.all? { |xs| xs.length == rounds || %w[drop ok].include?(xs.last) }
      program = jobs.map { |j| ["enqueue",j] }
      rounds.times do |r|
        jobs.each_with_index do |j,i|
          # A terminal job keeps its slot. Both interpreters skip it without an outcome.
          program << ["once",j,[@rotation[i].fetch(r,@rotation[i].last)]]
        end
      end
      {"jobs"=>jobs,"threads"=>[program]}
    end

    # A checked graph gets one concrete sample, preferring a crash when enabled.
    # Refutations must use the original witness, including its outcome choices.
    def delivery_path(result)
      state = initial_state
      prefixes = [state["db"].values] if @retry_plans
      trace = []
      if result["status"] == "checked"
        @threads.sum(&:length).times do
          choices = @threads.each_index.flat_map { |i| successors(state,i) }
          state,event = choices.find { |_,e| e[2] == "crash" } || choices.first
          return unless state
          trace << event
          prefixes << state["db"].values if prefixes
        end
        return if violation(state,true)
        reason = "delivered"
      else
        return unless %w[lost_job duplicate_effect delivery_incomplete worker_exception].include?(result["reason"]) ||
          result["reason"] == "committed_invariant"
        trace = result.fetch("trace")
        trace.each do |event|
          i = event.first
          return unless Integer === i && i.between?(0,@threads.size-1)
          state,_ = successors(state,i).find { |_,e| e == event }
          return unless state
          prefixes << state["db"].values if prefixes
        end
        reason = result["reason"]
        return unless state == result["state"]
      end
      [trace,state,reason,prefixes]
    end

    def posting_balance_proof(proof,keys)
      report = {"scope"=>"all_finite_posting_prefixes","status"=>"unknown","theorems"=>[]}
      report["run_theorems"] = []
      @invariants.each_with_index do |(cells,total),i|
        unless cells.sum { |key| @initial["db"].fetch(key) } == total
          return report.merge("reason"=>"initial_balance","invariant"=>i)
        end
        bad = @jobs.find do |job|
          delta = @job_deltas.fetch(job,{})
          !cells.sum { |key| delta.fetch(key,0) }.zero?
        end
        return report.merge("reason"=>"nonzero_delta","job"=>bad,"invariant"=>i) if bad
        name = "arbitraryPostingBalance#{i}"
        indices = cells.map { |key| keys.index(key) }.inspect
        proof << <<~LEAN

          theorem #{name} (xs : List (List Int)) (valid : ∀ d ∈ xs, d ∈ start.deltas) (n : Nat) :
              selectedSum ((xs.take n).foldl post start.core.db) #{indices} = (#{total} : Int) :=
            postingBalance start.core.db start.deltas #{indices} (#{total}) (by decide) (by decide) xs valid n

          theorem deliveryRunBalance#{i} (events : List (Nat × Option Outcome)) (t : Delivery.State)
              (executed : run start events = some t) :
              selectedSum t.core.db #{indices} = (#{total} : Int) := by
            rw [jobRunBalance start t events #{indices} (by decide) (by decide) executed]
            decide
        LEAN
        report["theorems"] << name
        report["run_theorems"] << "deliveryRunBalance#{i}"
      end
      report
    end

    def delivery_witness(result,dir)
      unknown = {"status"=>"unknown","reason"=>"unsupported_delivery"}
      return unknown if @jobs.size > 32 || @threads.size > 32 || @threads.sum(&:length) > 128
      return unknown unless @initial["db"].size <= 128 && @initial["db"].keys.all?(String)
      jobs = @jobs.each_with_index.to_h
      keys = @initial["db"].keys
      outcome = lambda do |v|
        case v
        when "raise_before" then "(bodyFailure false)"
        when "raise_after" then "(bodyFailure true)"
        else ".#{v}"
        end
      end
      programs = @threads.map do |program|
        ops = program.map do |op,key,value,*extra|
          return unknown unless extra.empty?
          case op
          when "raise" then ".sql (.fault #{key.dump})"
          when *GenTraceWitness::TX_OPS.keys then ".sql .#{GenTraceWitness::TX_OPS.fetch(op)}"
          when "db_add" then ".sql (.dbAdd #{keys.index(key)} (#{value}))"
          when "enqueue","recover" then ".#{op} #{jobs.fetch(key)}"
          when "once","attempt","publish"
            ".#{op} #{jobs.fetch(key)} [#{value.map(&outcome).join(',')}]"
          else return unknown
          end
        end
        "[#{ops.join(',')}]"
      end
      trace,state,reason,prefixes = delivery_path(result)
      return unknown unless trace && !state[:tx]
      expected = {"db"=>state["db"],"effects"=>state[:effects],"queue"=>state[:queue]}
      if state[:failures]
        expected["failures"] = trace.filter_map { |i,cmd| [i,cmd[1]] if cmd.first == "raise" }
      end
      events = trace.map { |i,_,r| "(#{i},#{r ? "some #{outcome.call(r)}" : "none"})" }
      mode = @publication || "pending"
      claim = case reason
      when "worker_exception"
        return unknown unless state[:failures]&.any?
        tags = state[:failures].map { |name| name ? "some #{name.dump}" : "none" }
        "s.todo.all List.isEmpty && s.staged.isEmpty && s.saves.isEmpty && s.core.pending.isEmpty && s.core.saves.isEmpty && s.core.failures == [#{tags.join(',')}]"
      when "committed_invariant"
        cells,total = @invariants.find { |names,v| names.sum { |key| state["db"].fetch(key) } != v }
        sum = cells.map { |key| "(s.core.db[#{keys.index(key)}]?.getD 0)" }.join(" + ")
        "(#{sum}) != (#{total} : Int)"
      when "lost_job" then "s.queue.contains .lost"
      when "duplicate_effect" then "s.effects.any (fun n => n > 1)"
      when "delivered","delivery_incomplete"
        neg = reason == "delivered" ? "" : "!"
        "s.todo.all List.isEmpty && #{neg}(s.queue.all (fun p => p == .ack) && s.effects.all (fun n => n == 1))"
      end
      queue = @jobs.map { |k| "."+state[:queue].fetch(k,"absent") }
      deltas = @jobs.map do |j|
        changes = (@job_deltas || {}).fetch(j,{})
        "[#{keys.map { |key| changes.fetch(key,0) }.join(',')}]"
      end unless @job_deltas.nil? || (@job_deltas.empty? && @invariants.empty?)
      base = GenTraceWitness::MODEL + DELIVERY + <<~LEAN

        open Delivery
        def start := initial [#{programs.join(',')}] [#{@initial["db"].values.join(',')}] .#{mode} #{@jobs.size} [#{deltas&.join(',')}]
      LEAN
      proof = base + <<~LEAN
        def schedule : List (Nat × Option Outcome) := [#{events.join(',')}]
        theorem deliveryWitness :
            (run start schedule).map (fun s =>
              s.core.owner.isNone && s.core.db == [#{keys.map { |k| state["db"].fetch(k) }.join(',')}] &&
              s.queue == [#{queue.join(',')}] && s.effects == [#{@jobs.map { |k| state[:effects][k] }.join(',')}] &&
              (#{claim})) = some true := by decide
      LEAN
      if @retry_plans
        plans = @retry_plans.map { |xs| "[#{xs.map(&outcome).join(',')}]" }
        proof += <<~LEAN

          def retryLimit : Nat := #{@retry_limit}
          def retryPlans : List (List Outcome) := [#{plans.join(',')}]
          theorem retryPolicyChecked :
              (start.todo == [retryProgram retryLimit retryPlans]) = true := by decide
          theorem retryDatabases :
              databasePrefixes start schedule = some #{prefixes.inspect.delete(" ")} := by decide
        LEAN
        unless @invariants.empty?
          checks = @invariants.map do |cells,total|
            sum = cells.map { |key| "(s.core.db[#{keys.index(key)}]?.getD 0)" }.join(" + ")
            "((#{sum}) == (#{total} : Int))"
          end
          proof += <<~LEAN

            def balanced (s : Delivery.State) : Bool := #{checks.join(" && ")}
          LEAN
          if reason == "committed_invariant"
            proof += <<~LEAN
              theorem retryViolation : (run start schedule).map balanced = some false := by decide
            LEAN
          end
          proof += <<~LEAN unless reason == "committed_invariant" && trace.empty?
            def safeEvents := #{reason == "committed_invariant" ? "schedule.dropLast" : "schedule"}
            theorem retryBalances (n : Nat) :
                (run start (safeEvents.take n)).map balanced = some true :=
              checkedPrefix balanced start safeEvents (by decide) n
          LEAN
        end
      end
      if @routes
        views = @routes.uniq.sort.map do |part|
          values = keys.each_with_index.filter_map { |key,i| state["db"].fetch(key) if @routes[i] == part }
          "[#{values.join(',')}]"
        end
        proof += <<~LEAN

          def routes : List Nat := [#{@routes.join(',')}]
          theorem partitionWitness :
              (run start schedule).map (fun s =>
                (List.range #{views.size}).map (fun i => fileView i routes s.core.db)) =
                  some [#{views.join(',')}] := by decide
        LEAN
      end
      if @fifo
        pending = @fifo_pending.fetch(trace.length)
        dispatched = trace.filter_map { |_,cmd,r| jobs.fetch(cmd[1]) if r }
        completions = GenDeliverySqlite.completion_order(trace).map { |key,slot| "(#{jobs.fetch(key)},#{slot})" }
        batches = @fifo.map do |arrivals,r|
          "([#{arrivals.map { |key| jobs.fetch(key) }.join(',')}],.#{r})"
        end
        proof += <<~LEAN

          def batches : List Batch := [#{batches.join(',')}]
          theorem fifoCompletionOrder :
              (workerTicks start schedule).map completionOrder = some [#{completions.join(',')}] := by decide
          theorem recoveredFIFO :
              diskReplay (none,[]) (batches.take #{dispatched.size}) =
                ([#{dispatched.join(',')}],[#{pending.map { |j| jobs.fetch(j) }.join(',')}]) := by decide
          theorem fifoReplay : (fifoHeads [] batches).length = batches.length ∧
              (start.todo == [fifoProgram batches]) = true := by decide
        LEAN
      end
      if @rotation
        plans = @rotation.map { |xs| "[#{xs.map { |x| "."+x }.join(',')}]" }
        proof += <<~LEAN

          def plans : List (List Outcome) := [#{plans.join(',')}]
          theorem rotationReplay :
              workerTicks start schedule = some
                (List.replicate plans.length none ++
                  (List.range (schedule.length - plans.length)).map (rotation plans)) := by decide
        LEAN
      end
      bounds = {}
      if reason == "delivered" && trace.none? { |_,cmd,_| cmd.first == "attempt" }
        previous = Hash.new(0)
        trace.each_with_index do |(_, (op,key), outcome), index|
          next unless op == "once" && outcome
          row = bounds[key] ||= {"window"=>0,"failures"=>0}
          row["window"] = [row["window"],index+1-previous[key]].max
          previous[key] = index+1
          row["failures"] += 1 unless outcome == "ok"
          row["deadline_steps"] = (row["failures"]+1)*row["window"]
        end
        return unknown unless bounds.size == jobs.size
        budgets = jobs.map do |key,j|
          w,f,d = bounds.fetch(key).values_at("window","failures","deadline_steps")
          "(#{j},#{w},#{f},#{d})"
        end
        proof += <<~LEAN

          def sample := workerTicks start schedule
          def ticks := sample.getD []
          def budgets : List (Nat × Nat × Nat × Nat) := [#{budgets.join(',')}]
          theorem observedBudgets :
              budgets.map Prod.fst = List.range #{@jobs.size} ∧
              budgets.all (fun (j,w,f,d) => decide (0 < w ∧ d = (f+1)*w ∧
                monitor (fun i => ticks[i]?.getD none) j w f ticks.length = .settled)) = true := by decide
          theorem allSettled : sample = some ticks ∧
              (List.range #{@jobs.size}).all (fun j => decide (replayJob ticks j = (.ack,1))) = true := by decide
          theorem jointContinuation (events : Nat → Tick)
              (agrees : ∀ i < ticks.length, events i = ticks[i]?.getD none)
              (n : Nat) (later : ticks.length ≤ n) (j : Nat) (valid : j < #{@jobs.size}) :
              stream (fun i => localOutcome j (events i)) n = (.ack,1) := by
            have done := List.all_eq_true.mp allSettled.2 j (List.mem_range.mpr valid)
            exact stableExtension ticks j (of_decide_eq_true done) events agrees n later
        LEAN
      end
      balance = posting_balance_proof(proof,keys) if (@retry_plans || @fifo) && !@invariants.empty?
      return unknown if proof.bytesize > 131072
      cert = GenAudit.verify(dir,"delivery_witness.lean",proof)
      all_deliveries = {"status"=>"unknown","reason"=>reason}
      if reason == "delivered"
        fuel = @threads.sum(&:length)
        closure = base + <<~LEAN
          set_option maxHeartbeats 4000000
          set_option maxRecDepth 8192
          theorem deliveryClosure : allDeliveryStates deliveryProgress #{fuel} start = true := by decide +kernel
          theorem deliveryExists :
              ∃ events t, run start events = some t ∧ settled t = true ∧ events.length ≤ #{fuel} :=
            deliveryExtension #{fuel} start deliveryClosure
          theorem noDuplicateEffect (events : List (Nat × Option Outcome)) (t : Delivery.State)
              (h : run start events = some t) : t.effects.all (· ≤ 1) = true := by
            have ok := deliveryRunSafe deliveryProgress #{fuel} start t deliveryClosure events h
            simp only [deliveryProgress, Bool.and_eq_true] at ok
            exact ok.1
          theorem deliveryBound (events : List (Nat × Option Outcome)) (t : Delivery.State)
              (h : run start events = some t) : events.length ≤ #{fuel} :=
            runBound deliveryProgress #{fuel} start t deliveryClosure events h
          theorem deliveryOnce (events : List (Nat × Option Outcome)) (t : Delivery.State)
              (h : run start events = some t) (stop : ∀ i r, step t i r = none) : settled t = true :=
            deliveryAtStop #{fuel} start t deliveryClosure events h stop
        LEAN
        all_deliveries = GenAudit.verify(dir,"delivery_closure.lean",closure)
      end
      if !@invariants.empty? && !@retry_plans && !@fifo
        tx_balance = {"status"=>"unknown","reason"=>"committed_invariant"}
        unless reason == "committed_invariant"
          checks = @invariants.map do |cells,total|
            "(selectedSum s.core.db #{cells.map { |key| keys.index(key) }.inspect} == (#{total} : Int))"
          end
          fuel = @threads.sum(&:length)
          source = base + <<~LEAN
            set_option maxHeartbeats 4000000
            set_option maxRecDepth 8192
            def balances (s : Delivery.State) : Bool := #{checks.join(" && ")}
            theorem transactionClosure : allDeliveryStates balances #{fuel} start = true := by decide +kernel
            theorem transactionBalance (events : List (Nat × Option Outcome)) (t : Delivery.State)
                (h : run start events = some t) : balances t = true :=
              deliveryRunSafe balances #{fuel} start t transactionClosure events h
          LEAN
          tx_balance = GenAudit.verify(dir,"transaction_balance.lean",source)
        end
      end
      balance["status"] = "proved" if balance && !balance["reason"] && cert["status"] == "proved"
      {"reason"=>reason,"scope"=>"one_schedule","trace"=>trace,"expected"=>expected,
       "posting_balance"=>balance,
       "transaction_balance"=>tx_balance,
       "all_deliveries"=>all_deliveries,
       "certificate"=>cert,"observed_budgets"=>(bounds if cert["status"] == "proved" && !bounds.empty?),
       "sqlite"=>GenDeliverySqlite.replay(@initial["db"],@jobs,mode,trace,expected,
         fifo:pending,deltas:@job_deltas || {},routes:@routes,retry_limit:@retry_limit,
         restart_after_retry:@restart_after_retry,partial_retry:@retry_plans && reason == "committed_invariant",
         db_prefixes:prefixes)}
    rescue KeyError,ArgumentError,TypeError
      unknown
    end
  end
end
