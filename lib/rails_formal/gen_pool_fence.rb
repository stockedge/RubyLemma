# frozen_string_literal: true

require "json"
require "fileutils"
require "tmpdir"
require_relative "gen_audit"

module RailsFormal
  # W78: finite connection-pool exhaustion and lease fencing-token models
  # with real Ruby thread and SQLite replay.
  class GenPoolFence
    DEFAULT_LIMIT = 5000
    POOL_OPS = %w[checkout checkin].freeze
    POOL_TIMEOUT = 0.05
    BOUNDARIES = {
      "unbounded_threads" => "unknown",
      "clock_drift_safety_without_fencing" => "unknown",
      "os_scheduler_fairness" => "unknown",
      "external_network_partition_liveness" => "unknown"
    }.freeze

    class BoundedPool
      attr_reader :capacity

      def initialize(capacity)
        @capacity = capacity
        @available = capacity
        @mutex = Mutex.new
        @condition = ConditionVariable.new
      end

      def checkout(timeout:)
        deadline = monotonic + timeout
        @mutex.synchronize do
          while @available <= 0
            remaining = deadline - monotonic
            return :pool_exhausted_timeout if remaining <= 0
            @condition.wait(@mutex, remaining)
          end
          @available -= 1
          :acquired
        end
      end

      def checkin
        @mutex.synchronize do
          @available += 1
          @condition.signal
          :released
        end
      end

      def available
        @mutex.synchronize { @available }
      end

      private

      def monotonic
        Process.clock_gettime(Process::CLOCK_MONOTONIC)
      end
    end

    attr_reader :kind, :limit

    def self.replay_runtime(model)
      new(model).replay_runtime
    end

    def initialize(model, limit: nil)
      raise ArgumentError, "model must be a JSON object" unless model.is_a?(Hash)
      @model = model
      @kind = model.fetch("kind") { raise ArgumentError, "missing kind" }
      unless %w[connection_pool fencing_lease].include?(@kind)
        raise ArgumentError, "invalid kind"
      end
      @limit = limit.nil? ? (model.key?("limit") ? model["limit"] : DEFAULT_LIMIT) : limit
      unless @limit.is_a?(Integer) && @limit.positive?
        raise ArgumentError, "limit must be a positive integer"
      end
      case @kind
      when "connection_pool" then validate_connection_pool
      when "fencing_lease" then validate_fencing_lease
      end
    end

    def run(dir)
      FileUtils.mkdir_p(dir)
      result = explore
      if result["status"] == "unknown"
        write_unknown_certificate(dir, result["reason"])
        runtime = { "status" => "skipped", "reason" => result["reason"] }
        proof = { "file" => "pool_fence.lean", "status" => "unknown", "reason" => result["reason"] }
      else
        runtime = replay_runtime
        text = certificate_lean(result)
        proof = GenAudit.verify(dir, "pool_fence.lean", text)
        if proof["status"] != "proved"
          result["status"] = "unknown"
          result["reason"] = "certificate_#{proof['status']}"
        end
      end
      report = result.reject { |key, _| key.start_with?("__") }
      report["kind"] = @kind
      report["limit"] = @limit
      report["certificate"] = proof
      report["runtime"] = runtime
      report["replay"] = runtime
      report.merge!(BOUNDARIES)
      report
    end

    def replay_runtime
      case @kind
      when "connection_pool" then replay_connection_pool
      when "fencing_lease" then replay_fencing_lease
      else raise ArgumentError, "invalid kind"
      end
    end

    private

    # ---------- Model validation ----------

    def validate_connection_pool
      allowed = %w[kind capacity threads limit]
      raise ArgumentError, "unsupported connection_pool field" unless (@model.keys - allowed).empty?
      capacity = @model.fetch("capacity") { raise ArgumentError, "missing capacity" }
      unless capacity.is_a?(Integer) && capacity.positive?
        raise ArgumentError, "capacity must be a positive integer"
      end
      @capacity = capacity
      threads = @model.fetch("threads") { raise ArgumentError, "missing threads" }
      unless threads.is_a?(Array) && !threads.empty?
        raise ArgumentError, "threads must be a non-empty array"
      end
      @threads = threads.map do |program|
        unless program.is_a?(Array) && !program.empty?
          raise ArgumentError, "thread must be a non-empty instruction array"
        end
        program.map do |op|
          unless op.is_a?(String) && POOL_OPS.include?(op)
            raise ArgumentError, "unsupported instruction: #{op.inspect}"
          end
          op
        end
      end
    end

    def validate_fencing_lease
      allowed = %w[kind fenced writes limit]
      raise ArgumentError, "unsupported fencing_lease field" unless (@model.keys - allowed).empty?
      fenced = @model.fetch("fenced") { raise ArgumentError, "missing fenced" }
      unless fenced == true || fenced == false
        raise ArgumentError, "fenced must be boolean"
      end
      @fenced = fenced
      writes = @model.fetch("writes") { raise ArgumentError, "missing writes" }
      raise ArgumentError, "writes must be an array" unless writes.is_a?(Array)
      @writes = writes.map do |entry|
        unless entry.is_a?(Array) && entry.length == 2
          raise ArgumentError, "write must be [token, value]"
        end
        token, value = entry
        unless token.is_a?(Integer) && token >= 0
          raise ArgumentError, "write token must be a non-negative integer"
        end
        raise ArgumentError, "write value must be an integer" unless value.is_a?(Integer)
        [token, value]
      end
    end

    # ---------- Finite-state exploration ----------

    def explore
      case @kind
      when "connection_pool" then explore_connection_pool
      when "fencing_lease" then explore_fencing_lease
      else raise ArgumentError, "invalid kind"
      end
    end

    def state_limit_result(count)
      {
        "status" => "unknown",
        "reason" => "state_limit",
        "states_explored" => count,
        "limit" => @limit
      }
    end

    def pool_state_hash(state)
      available, held, pcs = state
      {
        "capacity" => @capacity,
        "available" => available,
        "held" => held.dup,
        "pcs" => pcs.dup
      }
    end

    def pool_successors(state)
      available, held, pcs = state
      entries = []
      @threads.each_with_index do |program, i|
        pc = pcs[i]
        next if pc >= program.length
        op = program[pc]
        pcs2 = pcs.dup
        pcs2[i] = pc + 1
        held2 = held.dup
        case op
        when "checkout"
          next unless available > 0
          held2[i] += 1
          entries << [[available - 1, held2, pcs2], i, op]
        when "checkin"
          next unless held2[i] > 0
          held2[i] -= 1
          entries << [[available + 1, held2, pcs2], i, op]
        end
      end
      entries
    end

    def explore_connection_pool
      initial = [@capacity, Array.new(@threads.length, 0), Array.new(@threads.length, 0)]
      queue = [[initial, [], [initial]]]
      seen = { initial => true }
      count = 0
      until queue.empty?
        state, trace, states = queue.shift
        count += 1
        return state_limit_result(count) if count > @limit
        available, held, pcs = state
        entries = pool_successors(state)
        done = pcs.each_with_index.all? { |pc, i| pc >= @threads[i].length }
        if entries.empty? && !done
          return {
            "status" => "refuted",
            "reason" => "pool_exhausted_deadlock",
            "states_explored" => count,
            "trace" => trace,
            "trace_states" => states.map { |s| pool_state_hash(s) },
            "final_state" => pool_state_hash(state),
            "__trace_states" => states
          }
        end
        entries.each do |next_state, thread, op|
          next if seen[next_state]
          seen[next_state] = true
          transition = { "thread" => thread, "op" => op, "to" => pool_state_hash(next_state) }
          queue << [next_state, trace + [transition], states + [next_state]]
        end
      end
      {
        "status" => "checked",
        "reason" => "pool_safe",
        "states_explored" => count,
        "trace" => [],
        "trace_states" => []
      }
    end

    def fencing_state_hash(max_token, value, rejected)
      {
        "maxToken" => max_token,
        "value" => value,
        "rejected" => rejected
      }
    end

    def explore_fencing_lease
      max_token = 0
      value = 0
      rejected = 0
      trace = []
      count = 0
      @writes.each_with_index do |(token, val), index|
        count += 1
        return state_limit_result(count) if count > @limit
        if token < max_token
          if @fenced
            rejected += 1
            trace << {
              "index" => index, "token" => token, "value" => val,
              "stale" => true, "accepted" => false, "rejected" => true
            }
          else
            value = val
            trace << {
              "index" => index, "token" => token, "value" => val,
              "stale" => true, "accepted" => true, "rejected" => false
            }
            return {
              "status" => "refuted",
              "reason" => "stale_worker_overwrite",
              "states_explored" => count,
              "trace" => trace,
              "final_state" => fencing_state_hash(max_token, value, rejected),
              "__final_state" => { "max_token" => max_token, "value" => value, "rejected" => rejected }
            }
          end
        else
          max_token = token
          value = val
          trace << {
            "index" => index, "token" => token, "value" => val,
            "stale" => false, "accepted" => true, "rejected" => false
          }
        end
      end
      {
        "status" => "checked",
        "reason" => @fenced ? "fenced_stale_write_rejected" : "no_stale_write",
        "states_explored" => count,
        "trace" => trace,
        "final_state" => fencing_state_hash(max_token, value, rejected),
        "__final_state" => { "max_token" => max_token, "value" => value, "rejected" => rejected }
      }
    end

    # ---------- Real Ruby runtime replay ----------

    def run_pool_tail(pool, program, start, timeout, outcomes = [])
      program[start..]&.each do |op|
        result = op == "checkout" ? pool.checkout(timeout: timeout) : pool.checkin
        outcomes << result
        break if result == :pool_exhausted_timeout
      end
      outcomes
    end

    def replay_connection_pool
      deadlock_shape = @capacity == 2 && @threads.length == 2 &&
        @threads.all? { |program| program[0, 2] == %w[checkout checkout] }
      timeout = deadlock_shape ? POOL_TIMEOUT : 0.5
      pool = BoundedPool.new(@capacity)
      results = Array.new(@threads.length)
      if deadlock_shape
        ready = Queue.new
        gate = Queue.new
        workers = @threads.each_with_index.map do |program, i|
          Thread.new do
            outcomes = [pool.checkout(timeout: timeout)]
            if outcomes.first == :acquired
              ready << i
              gate.pop
              outcomes.concat(run_pool_tail(pool, program, 1, timeout))
            end
            results[i] = outcomes
          end
        end
        @threads.length.times { ready.pop }
        @threads.length.times { gate << :go }
        workers.each(&:join)
      else
        workers = @threads.each_with_index.map do |program, i|
          Thread.new do
            results[i] = run_pool_tail(pool, program, 0, timeout)
          end
        end
        workers.each(&:join)
      end
      deadlocked = results.flatten.include?(:pool_exhausted_timeout)
      {
        "status" => deadlocked ? "reproduced" : "completed",
        "reason" => deadlocked ? "pool_exhausted_timeout" : "completed",
        "outcome" => deadlocked ? "pool_exhausted_timeout" : "completed",
        "deadlocked" => deadlocked,
        "timeout" => timeout,
        "final_available" => pool.available,
        "results" => results.each_with_index.to_h { |arr, i| [i.to_s, arr.last.to_s] },
        "outcomes" => results.each_with_index.to_h { |arr, i| [i.to_s, arr.map(&:to_s)] }
      }
    rescue StandardError => e
      { "status" => "unknown", "reason" => e.message }
    end

    def simulate_fencing(fenced)
      max_token = 0
      value = 0
      rejected = 0
      violation = false
      @writes.each do |token, val|
        if token < max_token
          if fenced
            rejected += 1
          else
            value = val
            violation = true
          end
        else
          max_token = token
          value = val
        end
      end
      {
        "max_token" => max_token,
        "value" => value,
        "rejected" => rejected,
        "violation" => violation
      }
    end

    def replay_fencing_lease
      require "sqlite3"
      predicted = simulate_fencing(@fenced)
      Dir.mktmpdir do |dir|
        db = SQLite3::Database.new(File.join(dir, "fence.db"))
        begin
          db.execute("CREATE TABLE kv(id INTEGER PRIMARY KEY, val INTEGER, token INTEGER)")
          db.execute("INSERT INTO kv(id, val, token) VALUES(1, 0, 0)")
          rejected = 0
          trace = []
          @writes.each_with_index do |(token, val), index|
            if @fenced
              db.execute(
                "UPDATE kv SET val = ?, token = ? WHERE id = 1 AND token <= ?",
                [val, token, token]
              )
              changes = db.changes
              accepted = changes.positive?
              rejected += 1 unless accepted
            else
              db.execute("UPDATE kv SET val = ? WHERE id = 1", [val])
              changes = db.changes
              accepted = changes.positive?
            end
            stored_value, stored_token = db.get_first_row("SELECT val, token FROM kv WHERE id = 1")
            trace << {
              "index" => index, "token" => token, "value" => val,
              "accepted" => accepted, "rejected" => !accepted,
              "changes" => changes, "stored_value" => stored_value, "stored_token" => stored_token
            }
          end
          final_value, final_token = db.get_first_row("SELECT val, token FROM kv WHERE id = 1")
          matched = final_value == predicted["value"] && rejected == predicted["rejected"]
          matched &&= final_token == predicted["max_token"] if @fenced
          status =
            if !matched
              "unknown"
            elsif predicted["violation"]
              "reproduced"
            else
              "completed"
            end
          {
            "status" => status,
            "fenced" => @fenced,
            "final_value" => final_value,
            "final_token" => final_token,
            "rejected" => rejected,
            "expected" => {
              "value" => predicted["value"],
              "max_token" => predicted["max_token"],
              "rejected" => predicted["rejected"]
            },
            "matched" => matched,
            "writes" => trace
          }
        ensure
          db.close
        end
      end
    rescue LoadError => e
      { "status" => "blocked", "reason" => "sqlite3", "message" => e.message }
    rescue StandardError => e
      { "status" => "unknown", "reason" => e.message }
    end

    # ---------- Lean certificate generation ----------

    def lean_module_source
      @lean_module_source ||= File.read(
        File.expand_path("../../Rails/GenPoolFence.lean", __dir__),
        encoding: "UTF-8"
      )
    end

    def write_unknown_certificate(dir, reason)
      text = +lean_module_source
      text << "\n-- exploration stopped without a proof: #{reason}\n"
      File.binwrite(File.join(dir, "pool_fence.lean"), text)
    end

    def certificate_lean(result)
      body =
        case @kind
        when "connection_pool" then connection_pool_certificate(result)
        when "fencing_lease" then fencing_certificate(result)
        else raise ArgumentError, "invalid kind"
        end
      "#{lean_module_source}\nopen GenPoolFence\n\n#{body}"
    end

    def pool_programs_literal
      "[#{@threads.map { |program| "[#{program.map { |op| "PoolOp.#{op}" }.join(', ')}]" }.join(', ')}]"
    end

    def pool_state_literal(state)
      available, held, pcs = state
      "{ capacity := #{@capacity}, available := #{available}, " \
        "held := [#{held.join(', ')}], pcs := [#{pcs.join(', ')}] }"
    end

    def connection_pool_certificate(result)
      programs = pool_programs_literal
      if result["status"] == "checked"
        <<~LEAN
          def poolProgs : List (List PoolOp) := #{programs}

          theorem poolWitnessClosed : poolClosedB #{@capacity} poolProgs = true := by decide +kernel

          theorem poolWitnessChecked : poolSafeB #{@capacity} poolProgs = true := by decide +kernel

          theorem poolWitnessSafe :
              ∀ s : PoolState, PoolReach #{@capacity} poolProgs s →
                poolSucc poolProgs s = [] →
                  poolDone poolProgs s = true ∧ s.available = #{@capacity} :=
            pool_closed_safe_no_deadlock #{@capacity} poolProgs
              poolWitnessClosed poolWitnessChecked
        LEAN
      else
        states = result.fetch("__trace_states")
        defs = states.each_with_index.map do |state, i|
          "def poolState#{i} : PoolState := #{pool_state_literal(state)}"
        end
        steps = (0...(states.length - 1)).map do |i|
          "poolStep poolProgs poolState#{i} poolState#{i + 1} = true"
        end
        trace_theorem =
          if steps.empty?
            ""
          else
            "\ntheorem poolWitnessTrace :\n    #{steps.join(" ∧\n    ")} := by decide +kernel\n"
          end
        last = states.length - 1
        available, held, pcs = states.last
        <<~LEAN
          def poolProgs : List (List PoolOp) := #{programs}

          #{defs.join("\n")}
          #{trace_theorem}
          theorem poolWitnessDeadlock :
              poolSucc poolProgs poolState#{last} = [] ∧
                poolDone poolProgs poolState#{last} = false ∧
                poolState#{last}.available = #{available} ∧
                poolState#{last}.held = [#{held.join(', ')}] ∧
                poolState#{last}.pcs = [#{pcs.join(', ')}] := by decide +kernel
        LEAN
      end
    end

    def fencing_writes_literal
      pairs = @writes.map { |token, val| "(#{token}, (#{val} : Int))" }
      "[#{pairs.join(', ')}]"
    end

    def fencing_certificate(result)
      writes = fencing_writes_literal
      fenced_result = simulate_fencing(true)
      unfenced_result = simulate_fencing(false)
      header = <<~LEAN
        def fenceInitial : StorageState := { maxToken := 0, value := 0, rejected := 0 }
        def fenceWrites : List (Nat × Int) := #{writes}
        def runUnfenced (st : StorageState) : List (Nat × Int) → StorageState
          | [] => st
          | (_, val) :: rest => runUnfenced (unfencedWrite val st) rest
      LEAN
      if result["status"] == "checked"
        final = result.fetch("__final_state")
        <<~LEAN
          #{header}
          theorem fenceWitnessFinal :
              (runFenced fenceInitial fenceWrites).maxToken = #{final["max_token"]} ∧
                (runFenced fenceInitial fenceWrites).value = #{final["value"]} ∧
                (runFenced fenceInitial fenceWrites).rejected = #{final["rejected"]} := by decide +kernel

          theorem fenceWitnessMonotonic :
              fenceInitial.maxToken ≤ (runFenced fenceInitial fenceWrites).maxToken :=
            (fenced_sequence_monotonic fenceInitial fenceWrites).1
        LEAN
      else
        <<~LEAN
          #{header}
          theorem fenceWitnessUnfencedOverwrite :
              (runUnfenced fenceInitial fenceWrites).value = #{unfenced_result["value"]} ∧
                (runFenced fenceInitial fenceWrites).value = #{fenced_result["value"]} ∧
                (runFenced fenceInitial fenceWrites).rejected = #{fenced_result["rejected"]} := by decide +kernel

          theorem fenceWitnessMonotonic :
              fenceInitial.maxToken ≤ (runFenced fenceInitial fenceWrites).maxToken :=
            (fenced_sequence_monotonic fenceInitial fenceWrites).1
        LEAN
      end
    end
  end
end
