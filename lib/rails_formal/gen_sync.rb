# frozen_string_literal: true

require "json"
require "fileutils"
require_relative "gen_audit"

module RailsFormal
  # W73: Finite-state exploration and real Ruby replay for condition variables,
  # read-write lock upgrades, and delivery deduplication.
  class GenSync
    DEFAULT_LIMIT = 5000
    RW_OPS = %w[rlock runlock wlock wunlock upgrade].freeze
    BOUNDARIES = {
      "unbounded_threads" => "unknown",
      "os_scheduler_fairness" => "unknown",
      "external_broker_exactly_once" => "unknown",
      "model_correspondence" => "unknown"
    }.freeze

    class RubyRWLock
      attr_reader :readers, :writer

      def initialize
        @mutex = Mutex.new
        @cv = ConditionVariable.new
        @readers = []
        @writer = nil
      end

      def rlock(tid, timeout:)
        deadline = monotonic + timeout
        @mutex.synchronize do
          loop do
            if @writer.nil? && !@readers.include?(tid)
              @readers << tid
              return :acquired
            end
            remaining = deadline - monotonic
            return :timeout if remaining <= 0
            @cv.wait(@mutex, remaining)
          end
        end
      end

      def runlock(tid)
        @mutex.synchronize do
          before = @readers.length
          @readers.delete(tid)
          @cv.broadcast
          before == @readers.length ? :not_owner : :released
        end
      end

      def wlock(tid, timeout:)
        deadline = monotonic + timeout
        @mutex.synchronize do
          loop do
            if @writer.nil? && @readers.empty?
              @writer = tid
              return :acquired
            end
            remaining = deadline - monotonic
            return :timeout if remaining <= 0
            @cv.wait(@mutex, remaining)
          end
        end
      end

      def wunlock(tid)
        @mutex.synchronize do
          if @writer == tid
            @writer = nil
            @cv.broadcast
            :released
          else
            :not_owner
          end
        end
      end

      def upgrade(tid, timeout:)
        deadline = monotonic + timeout
        @mutex.synchronize do
          loop do
            if @writer.nil? && @readers == [tid]
              @readers = []
              @writer = tid
              @cv.broadcast
              return :upgraded
            end
            remaining = deadline - monotonic
            return :deadlock_timeout if remaining <= 0
            @cv.wait(@mutex, remaining)
          end
        end
      end

      private

      def monotonic
        Process.clock_gettime(Process::CLOCK_MONOTONIC)
      end
    end

    class RubyReceiver
      attr_reader :inbox, :effects

      def initialize
        @inbox = []
        @effects = Hash.new(0)
      end

      def deliver(id)
        unless @inbox.include?(id)
          @inbox.unshift(id)
          @effects[id] += 1
        end
      end

      def evict(id)
        @inbox.delete(id)
      end
    end

    def self.replay_runtime(model)
      new(model).replay_runtime
    end

    def initialize(model, limit: nil)
      raise ArgumentError, "model must be a JSON object" unless model.is_a?(Hash)
      @model = model
      @kind = model.fetch("kind") { raise ArgumentError, "missing kind" }
      raise ArgumentError, "invalid kind" unless %w[condvar rwlock dedup_delivery].include?(@kind)
      @limit = limit.nil? ? (model.key?("limit") ? model["limit"] : DEFAULT_LIMIT) : limit
      raise ArgumentError, "limit must be a positive integer" unless @limit.is_a?(Integer) && @limit.positive?

      case @kind
      when "condvar"
        validate_condvar
      when "rwlock"
        validate_rwlock
      when "dedup_delivery"
        validate_dedup
      end
    end

    attr_reader :kind, :limit

    def run(dir)
      FileUtils.mkdir_p(dir)
      result = explore
      if result["status"] == "unknown"
        write_unknown_certificate(dir, result["reason"])
        runtime = { "status" => "skipped", "reason" => result["reason"] }
        proof = { "file" => "sync_witness.lean", "status" => "unknown", "reason" => result["reason"] }
      else
        runtime = replay_runtime
        text = certificate_lean(result)
        proof = GenAudit.verify(dir, "sync_witness.lean", text)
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
      when "condvar" then replay_condvar
      when "rwlock" then replay_rwlock
      when "dedup_delivery" then replay_dedup
      else raise ArgumentError, "invalid kind"
      end
    end

    private

    # ---------- Model validation ----------

    def validate_condvar
      guarded = @model.fetch("guarded") { raise ArgumentError, "missing guarded" }
      raise ArgumentError, "guarded must be boolean" unless guarded == true || guarded == false
      @guarded = guarded
      threads = @model.fetch("threads") { raise ArgumentError, "missing threads" }
      valid = threads == 2 || (threads.is_a?(Array) && threads.length == 2)
      raise ArgumentError, "condvar requires 2 threads" unless valid
    end

    def validate_rwlock
      threads = @model.fetch("threads") { raise ArgumentError, "missing threads" }
      raise ArgumentError, "threads must be a non-empty array" unless threads.is_a?(Array) && !threads.empty?
      @threads = threads.map do |program|
        raise ArgumentError, "each thread must be an instruction array" unless program.is_a?(Array)
        program.map do |op|
          raise ArgumentError, "unsupported instruction: #{op.inspect}" unless op.is_a?(String) && RW_OPS.include?(op)
          op
        end
      end
    end

    def validate_dedup
      eviction = @model.fetch("eviction") { raise ArgumentError, "missing eviction" }
      raise ArgumentError, "eviction must be boolean" unless eviction == true || eviction == false
      @eviction = eviction
      events = @model.fetch("events") { raise ArgumentError, "missing events" }
      raise ArgumentError, "events must be an array" unless events.is_a?(Array)
      parsed = events.map { |event| parse_dedup_event(event) }
      if !@eviction && parsed.any? { |op, _| op == :evict }
        raise ArgumentError, "evict event requires eviction: true"
      end
      if @eviction && parsed.none? { |op, _| op == :evict }
        parsed = parsed.flat_map do |op, id|
          op == :deliver ? [[:deliver, id], [:evict, id]] : [[op, id]]
        end
      end
      @dedup_ops = parsed
    end

    def parse_dedup_event(event)
      case event
      when Integer
        validate_event_id(event)
        [:deliver, event]
      when String
        if (match = event.match(/\A\s*(deliver|evict)\s*[:\s]\s*(\d+)\s*\z/i))
          [:deliver, :evict].include?(match[1].downcase.to_sym) ? [match[1].downcase.to_sym, validate_event_id(match[2].to_i)] : nil
        elsif (match = event.match(/\A\s*(\d+)\s*\z/))
          [:deliver, validate_event_id(match[1].to_i)]
        else
          raise ArgumentError, "unsupported event: #{event.inspect}"
        end
      when Array
        raise ArgumentError, "event array must have [op, id]" unless event.length == 2
        op = dedup_op_symbol(event[0])
        id = validate_event_id(event[1])
        [op, id]
      when Hash
        if event.key?("op") && event.key?("id")
          [dedup_op_symbol(event["op"]), validate_event_id(event["id"])]
        elsif event.key?("type") && event.key?("id")
          [dedup_op_symbol(event["type"]), validate_event_id(event["id"])]
        elsif event.keys == ["deliver"] && event["deliver"].is_a?(Integer)
          [:deliver, validate_event_id(event["deliver"])]
        elsif event.keys == ["evict"] && event["evict"].is_a?(Integer)
          [:evict, validate_event_id(event["evict"])]
        else
          raise ArgumentError, "unsupported event: #{event.inspect}"
        end
      else
        raise ArgumentError, "unsupported event: #{event.inspect}"
      end
    end

    def dedup_op_symbol(value)
      raise ArgumentError, "invalid dedup operation" unless value.is_a?(String)
      case value
      when "deliver" then :deliver
      when "evict" then :evict
      else raise ArgumentError, "unsupported dedup operation: #{value.inspect}"
      end
    end

    def validate_event_id(id)
      raise ArgumentError, "event id must be a non-negative integer" unless id.is_a?(Integer) && id >= 0
      id
    end

    # ---------- Exploration ----------

    def explore
      case @kind
      when "condvar" then explore_condvar
      when "rwlock" then explore_rwlock
      when "dedup_delivery" then explore_dedup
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

    # ----- Condition variable BFS -----

    def cv_state_hash(state)
      ready, owner, waiter, signaler = state
      {
        "ready" => ready,
        "owner" => owner,
        "waiter" => waiter.to_s,
        "signaler" => signaler
      }
    end

    def cv_succ_entries(state, guarded)
      ready, owner, waiter, signaler = state
      entries = []
      if waiter == :running && owner.nil?
        if guarded
          if ready
            entries << [[ready, owner, :done, signaler], "waiter", "check_ready"]
          else
            entries << [[ready, owner, :waiting, signaler], "waiter", "wait"]
          end
        else
          entries << [[ready, owner, :waiting, signaler], "waiter", "unguarded_wait"]
        end
      end
      case signaler
      when 0
        entries << [[ready, 1, waiter, 1], "signaler", "lock"] if owner.nil?
      when 1
        entries << [[true, 1, waiter, 2], "signaler", "set_ready"] if owner == 1
      when 2
        if owner == 1
          next_waiter = waiter == :waiting ? :done : waiter
          entries << [[ready, 1, next_waiter, 3], "signaler", "signal"]
        end
      when 3
        entries << [[ready, nil, waiter, 4], "signaler", "unlock"] if owner == 1
      end
      entries
    end

    def explore_condvar
      initial = [false, nil, :running, 0]
      queue = [[initial, [], [initial]]]
      seen = { initial => true }
      count = 0
      until queue.empty?
        state, trace, states = queue.shift
        count += 1
        return state_limit_result(count) if count > @limit
        successors = cv_succ_entries(state, @guarded)
        if successors.empty? && !(state[2] == :done && state[3] == 4)
          reason = @guarded ? "condvar_deadlock" : "lost_wakeup"
          return {
            "status" => "refuted",
            "reason" => reason,
            "states_explored" => count,
            "trace" => trace,
            "trace_states" => states.map { |s| cv_state_hash(s) },
            "__trace_states" => states
          }
        end
        successors.each do |next_state, actor, op|
          next if seen[next_state]
          seen[next_state] = true
          transition = { "actor" => actor, "op" => op, "to" => cv_state_hash(next_state) }
          queue << [next_state, trace + [transition], states + [next_state]]
        end
      end
      {
        "status" => "checked",
        "reason" => @guarded ? "guarded_no_lost_wakeup" : "unguarded_no_deadlock",
        "states_explored" => count,
        "trace" => [],
        "trace_states" => []
      }
    end

    # ----- RWLock BFS -----

    def rw_state_hash(state)
      readers, writer, pcs = state
      { "readers" => readers.dup, "writer" => writer, "pcs" => pcs.dup }
    end

    def rw_succ_entries(state)
      readers, writer, pcs = state
      entries = []
      @threads.each_with_index do |program, i|
        pc = pcs[i]
        next if pc >= program.length
        op = program[pc]
        pcs2 = pcs.dup
        pcs2[i] = pc + 1
        case op
        when "rlock"
          if writer.nil? && !readers.include?(i)
            entries << [[[i] + readers, writer, pcs2], i, op]
          end
        when "runlock"
          if readers.include?(i)
            entries << [[readers.reject { |x| x == i }, writer, pcs2], i, op]
          end
        when "wlock"
          if writer.nil? && readers.empty?
            entries << [[readers.dup, i, pcs2], i, op]
          end
        when "wunlock"
          if writer == i
            entries << [[readers.dup, nil, pcs2], i, op]
          end
        when "upgrade"
          if writer.nil? && readers == [i]
            entries << [[[], i, pcs2], i, op]
          end
        end
      end
      entries
    end

    def rw_bad_reason(state, successors)
      readers, writer, pcs = state
      return "exclusive_violation" if !writer.nil? && !readers.empty?
      if successors.empty?
        done = pcs.each_with_index.all? { |pc, i| pc == @threads[i].length }
        unless done && writer.nil? && readers.empty?
          unless done
            pending_upgrade = pcs.each_with_index.any? do |pc, i|
              pc < @threads[i].length && @threads[i][pc] == "upgrade"
            end
            return pending_upgrade ? "upgrade_deadlock" : "deadlock"
          end
          return "lock_leak"
        end
      end
      nil
    end

    def explore_rwlock
      initial = [[], nil, Array.new(@threads.length, 0)]
      queue = [[initial, [], [initial]]]
      seen = { initial => true }
      count = 0
      until queue.empty?
        state, trace, states = queue.shift
        count += 1
        return state_limit_result(count) if count > @limit
        successors = rw_succ_entries(state)
        bad = rw_bad_reason(state, successors)
        if bad
          return {
            "status" => "refuted",
            "reason" => bad,
            "states_explored" => count,
            "trace" => trace,
            "trace_states" => states.map { |s| rw_state_hash(s) },
            "final_state" => rw_state_hash(state),
            "__trace_states" => states
          }
        end
        successors.each do |next_state, thread, op|
          key = [next_state[0].dup, next_state[1], next_state[2].dup]
          next if seen[key]
          seen[key] = true
          transition = { "thread" => thread, "op" => op, "to" => rw_state_hash(next_state) }
          queue << [next_state, trace + [transition], states + [next_state]]
        end
      end
      {
        "status" => "checked",
        "reason" => "exclusive_safe",
        "states_explored" => count,
        "trace" => [],
        "trace_states" => []
      }
    end

    # ----- Dedup delivery BFS -----

    def effects_report(effects)
      effects.keys.sort.each_with_object({}) { |id, out| out[id.to_s] = effects[id] }
    end

    def explore_dedup
      initial = [0, [], {}]
      queue = [[initial, []]]
      seen = { [0, [], []] => true }
      count = 0
      final_state = initial
      until queue.empty?
        state, trace = queue.shift
        index, inbox, effects = state
        final_state = state
        count += 1
        return state_limit_result(count) if count > @limit
        if effects.values.any? { |value| value > 1 }
          return {
            "status" => "refuted",
            "reason" => "duplicate_effect",
            "states_explored" => count,
            "trace" => trace,
            "effects" => effects_report(effects),
            "inbox" => inbox.dup
          }
        end
        break if index >= @dedup_ops.length
        op, id = @dedup_ops[index]
        inbox2 = inbox.dup
        effects2 = effects.dup
        if op == :deliver
          unless inbox2.include?(id)
            inbox2.unshift(id)
            effects2[id] = (effects2[id] || 0) + 1
          end
          transition = { "op" => "deliver", "id" => id }
        else
          inbox2.delete(id)
          transition = { "op" => "evict", "id" => id }
        end
        next_state = [index + 1, inbox2, effects2]
        key = [index + 1, inbox2, effects2.sort_by { |k, _| k }]
        next if seen[key]
        seen[key] = true
        queue << [next_state, trace + [transition]]
      end
      _index, inbox, effects = final_state
      {
        "status" => "checked",
        "reason" => "persistent_at_most_once",
        "states_explored" => count,
        "trace" => [],
        "effects" => effects_report(effects),
        "inbox" => inbox.dup
      }
    end

    # ---------- Real Ruby runtime replay ----------

    def replay_condvar
      mutex = Mutex.new
      cv = ConditionVariable.new
      ready = false
      signal_done = Queue.new
      signaler = Thread.new do
        mutex.synchronize do
          ready = true
          cv.signal
        end
        signal_done << :signaled
      end
      signal_done.pop
      signaler.join

      outcome_queue = Queue.new
      waiter = Thread.new do
        outcome = mutex.synchronize do
          if @guarded
            until ready
              cv.wait(mutex, 0.05)
            end
            :completed
          else
            result = cv.wait(mutex, 0.05)
            result.nil? ? :timed_out : :signaled
          end
        end
        outcome_queue << outcome
      end
      outcome = outcome_queue.pop
      waiter.join

      status =
        if @guarded
          outcome == :completed ? "completed" : "unexpected"
        else
          outcome == :timed_out ? "reproduced" : "completed"
        end
      {
        "status" => status,
        "guarded" => @guarded,
        "outcome" => outcome.to_s,
        "ready" => ready,
        "signal_before_wait" => true
      }
    end

    def run_rw_program(lock, tid, program, start_index)
      outcomes = []
      blocked = false
      index = start_index
      while index < program.length
        op = program[index]
        result =
          case op
          when "rlock" then lock.rlock(tid, timeout: 0.2)
          when "runlock" then lock.runlock(tid)
          when "wlock" then lock.wlock(tid, timeout: 0.2)
          when "wunlock" then lock.wunlock(tid)
          when "upgrade" then lock.upgrade(tid, timeout: 0.05)
          else raise ArgumentError, "unsupported instruction: #{op.inspect}"
          end
        outcomes << result
        if result == :timeout || result == :deadlock_timeout
          blocked = true
          break
        end
        index += 1
      end
      { outcomes: outcomes, blocked: blocked }
    end

    def replay_rwlock
      lock = RubyRWLock.new
      results = {}
      ready_queue = Queue.new
      barrier = Queue.new
      has_upgrade = @threads.any? { |program| program.include?("upgrade") }

      workers = @threads.each_with_index.map do |program, i|
        Thread.new do
          outcomes = []
          if has_upgrade
            split = program.index("upgrade")
            if split
              prefix = program[0...split]
              pre = run_rw_program(lock, i, prefix, 0)
              outcomes.concat(pre[:outcomes])
              ready_queue << i
              barrier.pop
              unless pre[:blocked]
                rest = run_rw_program(lock, i, program, split)
                outcomes.concat(rest[:outcomes])
              end
            else
              ready_queue << i
              barrier.pop
              outcomes.concat(run_rw_program(lock, i, program, 0)[:outcomes])
            end
          else
            ready_queue << i
            barrier.pop
            outcomes.concat(run_rw_program(lock, i, program, 0)[:outcomes])
          end
          results[i] = outcomes
        end
      end
      @threads.length.times { ready_queue.pop }
      @threads.length.times { barrier << :go }
      workers.each(&:join)

      blocked = results.values.flatten.any? { |r| r == :timeout || r == :deadlock_timeout }
      {
        "status" => blocked ? "reproduced" : "completed",
        "deadlocked" => blocked,
        "results" => results.keys.sort.to_h { |i| [i.to_s, results[i].last.to_s] },
        "outcomes" => results.keys.sort.to_h { |i| [i.to_s, results[i].map(&:to_s)] }
      }
    end

    def replay_dedup
      receiver = RubyReceiver.new
      @dedup_ops.each do |op, id|
        op == :deliver ? receiver.deliver(id) : receiver.evict(id)
      end
      effects = effects_report(receiver.effects)
      duplicate = receiver.effects.values.any? { |value| value > 1 }
      {
        "status" => duplicate ? "reproduced" : "completed",
        "duplicate_effect" => duplicate,
        "effects" => effects,
        "inbox" => receiver.inbox.dup
      }
    end

    # ---------- Lean certificate generation ----------

    def lean_module_source
      @lean_module_source ||= File.read(File.expand_path("../../Rails/GenSync.lean", __dir__), encoding: "UTF-8")
    end

    def write_unknown_certificate(dir, reason)
      text = +lean_module_source
      text << "\n-- exploration stopped without a proof: #{reason}\n"
      File.binwrite(File.join(dir, "sync_witness.lean"), text)
    end

    def cv_lean_literal(state)
      ready, owner, waiter, signaler = state
      owner_text = owner.nil? ? "none" : "some #{owner}"
      "{ ready := #{ready}, owner := #{owner_text}, waiter := CVPhase.#{waiter}, signaler := #{signaler} }"
    end

    def rw_programs_literal
      "[#{@threads.map { |program| "[#{program.map { |op| "RWOp.#{op}" }.join(', ')}]" }.join(', ')}]"
    end

    def rw_state_literal(state)
      readers, writer, pcs = state
      writer_text = writer.nil? ? "none" : "some #{writer}"
      "{ readers := [#{readers.join(', ')}], writer := #{writer_text}, pcs := [#{pcs.join(', ')}] }"
    end

    def dedup_ops_literal
      "[#{@dedup_ops.map { |op, id| "DedupOp.#{op} #{id}" }.join(', ')}]"
    end

    def certificate_lean(result)
      body =
        case @kind
        when "condvar" then condvar_certificate(result)
        when "rwlock" then rwlock_certificate(result)
        when "dedup_delivery" then dedup_certificate(result)
        else raise ArgumentError, "invalid kind"
        end
      "#{lean_module_source}\nopen GenSync\n\n#{body}"
    end

    def condvar_certificate(result)
      if result["status"] == "checked"
        <<~LEAN
          theorem syncWitnessChecked : cvSafeB true = true := by decide +kernel

          theorem syncWitnessGuarded :
              ∀ s : CVState, CVReach true s → CVTerminal true s → CVDone s :=
            guarded_condvar_no_lost_wakeup
        LEAN
      else
        states = result.fetch("__trace_states")
        defs = states.each_with_index.map do |state, i|
          "def syncState#{i} : CVState := #{cv_lean_literal(state)}"
        end
        steps = (0...(states.length - 1)).map do |i|
          "cvStep #{@guarded} syncState#{i} syncState#{i + 1} = true"
        end
        last = states.length - 1
        final = states.last
        <<~LEAN
          #{defs.join("\n")}

          theorem syncWitnessTrace :
              #{steps.join(" ∧\n    ")} := by decide +kernel

          theorem syncWitnessDeadlock :
              cvSucc #{@guarded} syncState#{last} = [] ∧
              ¬ (syncState#{last}.waiter = CVPhase.done ∧ syncState#{last}.signaler = 4) ∧
              syncState#{last}.waiter = CVPhase.#{final[2]} ∧
              syncState#{last}.signaler = #{final[3]} := by decide +kernel

          theorem syncWitnessNotSafe : cvSafeB #{@guarded} = false := by decide +kernel
        LEAN
      end
    end

    def rwlock_certificate(result)
      if result["status"] == "checked"
        <<~LEAN
          def syncProgs : List (List RWOp) := #{rw_programs_literal}

          theorem syncWitnessChecked : rwSafeB syncProgs = true := by decide +kernel

          theorem syncWitnessExclusive :
              (∀ s : RWState, RWReach syncProgs s → ∀ tid, s.writer = some tid → s.readers = []) ∧
              (∀ s : RWState, RWReach syncProgs s → ∀ a b,
                s.writer = some a → s.writer = some b → a = b) :=
            rwlock_exclusive_no_concurrent_write syncProgs
        LEAN
      else
        states = result.fetch("__trace_states")
        defs = states.each_with_index.map do |state, i|
          "def syncState#{i} : RWState := #{rw_state_literal(state)}"
        end
        steps = (0...(states.length - 1)).map do |i|
          "rwStep syncProgs syncState#{i} syncState#{i + 1} = true"
        end
        last = states.length - 1
        terminal_theorem =
          if %w[deadlock upgrade_deadlock].include?(result["reason"])
            <<~LEAN

              theorem syncWitnessTerminal :
                  rwSucc syncProgs syncState#{last} = [] ∧
                  rwUnfinished syncProgs syncState#{last} = true := by decide +kernel
            LEAN
          else
            ""
          end
        <<~LEAN
          def syncProgs : List (List RWOp) := #{rw_programs_literal}

          #{defs.join("\n")}

          theorem syncWitnessTrace :
              #{steps.join(" ∧\n    ")} := by decide +kernel

          theorem syncWitnessNotSafe : rwSafeB syncProgs = false := by decide +kernel
          #{terminal_theorem}
        LEAN
      end
    end

    def dedup_certificate(result)
      ops = dedup_ops_literal
      if result["status"] == "checked"
        effects = result.fetch("effects")
        effect_claims = effects.keys.map(&:to_i).sort.map do |id|
          "countId #{id} (runDedup syncOps).effects = #{effects[id.to_s]}"
        end
        effect_theorem =
          if effect_claims.empty?
            ""
          else
            "\ntheorem syncWitnessEffects :\n    #{effect_claims.join(" ∧\n    ")} := by decide +kernel\n"
          end
        <<~LEAN
          def syncOps : List DedupOp := #{ops}

          theorem syncWitnessPersistent : DedupPersistent syncOps := by decide +kernel

          theorem syncWitnessChecked : dedupAtMostOnceB syncOps = true := by decide +kernel
          #{effect_theorem}
        LEAN
      else
        effects = result.fetch("effects")
        duplicate = effects.keys.map(&:to_i).sort.find { |id| effects[id.to_s].to_i > 1 }
        count = effects.fetch(duplicate.to_s)
        <<~LEAN
          def syncOps : List DedupOp := #{ops}

          theorem syncWitnessDuplicate :
              countId #{duplicate} (runDedup syncOps).effects = #{count} ∧
              dedupAtMostOnceB syncOps = false := by decide +kernel
        LEAN
      end
    end
  end
end
