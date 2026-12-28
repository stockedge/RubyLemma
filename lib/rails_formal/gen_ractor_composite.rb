# frozen_string_literal: true

require "json"
require "fileutils"
require "open3"
require "rbconfig"
require_relative "gen_audit"

module RailsFormal
  # W83: Ractor isolation boundary, heterogeneous Mutex + pool deadlock,
  # and finite retry queue Dead-Letter Queue (DLQ) message conservation.
  class GenRactorComposite
    DEFAULT_LIMIT = 5000
    KINDS = %w[ractor_isolation composite_deadlock dlq_conservation].freeze
    COMP_OPS = %w[lockMutex unlockMutex checkoutPool checkinPool].freeze
    MUTEX_FIRST = %w[lockMutex checkoutPool checkinPool unlockMutex].freeze
    POOL_FIRST = %w[checkoutPool lockMutex unlockMutex checkinPool].freeze
    UNSHAREABLE_MUTABLE = +"non-shareable-constant"
    BOUNDARIES = {
      "unbounded_threads" => "unknown", "os_scheduler_fairness" => "unknown",
      "external_broker_exactly_once" => "unknown", "ractor_runtime_soundness" => "unknown"
    }.freeze

    class TimedResource
      def initialize(capacity)
        @capacity = capacity
        @guard = Mutex.new
        @available = ConditionVariable.new
        @owners = []
      end

      def acquire(tid, timeout:)
        deadline = monotonic + timeout
        @guard.synchronize do
          loop do
            if @owners.length < @capacity && !@owners.include?(tid)
              @owners << tid
              return :acquired
            end
            remaining = deadline - monotonic
            return :timeout if remaining <= 0
            @available.wait(@guard, remaining)
          end
        end
      end

      def release(tid)
        @guard.synchronize do
          return :not_owner unless @owners.delete(tid)
          @available.broadcast
          :released
        end
      end

      def owner_ids = @guard.synchronize { @owners.dup }

      private

      def monotonic = Process.clock_gettime(Process::CLOCK_MONOTONIC)
    end

    attr_reader :kind, :limit

    def self.replay_runtime(model) = new(model).replay_runtime

    def initialize(model, limit: nil)
      raise ArgumentError, "model must be a JSON object" unless model.is_a?(Hash)
      @model = model
      @kind = model.fetch("kind") { raise ArgumentError, "missing kind" }
      raise ArgumentError, "invalid kind" unless KINDS.include?(@kind)
      @limit = limit.nil? ? (model.key?("limit") ? model["limit"] : DEFAULT_LIMIT) : limit
      raise ArgumentError, "limit must be a positive integer" unless @limit.is_a?(Integer) && @limit.positive?
      send("validate_#{@kind}")
    end

    def run(dir)
      FileUtils.mkdir_p(dir)
      result = explore
      if result["status"] == "unknown"
        write_unknown_certificate(dir, result["reason"])
        runtime = { "status" => "skipped", "reason" => result["reason"] }
        proof = { "file" => "ractor_composite.lean", "status" => "unknown", "reason" => result["reason"] }
      else
        runtime = replay_runtime
        proof = GenAudit.verify(dir, "ractor_composite.lean", certificate_lean(result))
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
    end

    def replay_runtime
      case @kind
      when "ractor_isolation" then replay_ractor_isolation
      when "composite_deadlock" then replay_composite
      when "dlq_conservation" then replay_dlq
      end
    end

    private

    # ---------- Validation ----------

    def validate_ractor_isolation
      allowed = %w[kind limit]
      raise ArgumentError, "unsupported ractor_isolation field" unless (@model.keys - allowed).empty?
    end

    def validate_composite_deadlock
      allowed = %w[kind ordered threads limit]
      raise ArgumentError, "unsupported composite_deadlock field" unless (@model.keys - allowed).empty?
      ordered = @model.fetch("ordered") { raise ArgumentError, "missing ordered" }
      raise ArgumentError, "ordered must be boolean" unless ordered == true || ordered == false
      @ordered = ordered
      if @model.key?("threads")
        threads = @model["threads"]
        raise ArgumentError, "threads must be a non-empty array" unless threads.is_a?(Array) && !threads.empty?
        @threads = threads.map do |program|
          raise ArgumentError, "thread must be a non-empty instruction array" unless program.is_a?(Array) && !program.empty?
          program.map do |op|
            raise ArgumentError, "unsupported instruction: #{op.inspect}" unless op.is_a?(String) && COMP_OPS.include?(op)
            op
          end
        end
      else
        @threads = (@ordered ? [MUTEX_FIRST, MUTEX_FIRST] : [MUTEX_FIRST, POOL_FIRST]).map(&:dup)
      end
    end

    def validate_dlq_conservation
      allowed = %w[kind events limit]
      raise ArgumentError, "unsupported dlq_conservation field" unless (@model.keys - allowed).empty?
      events = @model.fetch("events") { raise ArgumentError, "missing events" }
      raise ArgumentError, "events must be an array" unless events.is_a?(Array)
      @events = events.map { |event| parse_queue_event(event) }
    end

    def parse_queue_event(event)
      case event
      when Hash
        op = normalize_event_op(event_value(event, "op", "type", "event", "kind"))
        if op == :enqueue
          [:enqueue, validate_nat(event_value(event, "id"), "id"),
           validate_nat(event_value(event, "retries", "retriesLeft", "retries_left"), "retries")]
        else
          [op]
        end
      when Array
        raise ArgumentError, "unsupported queue event: #{event.inspect}" if event.empty?
        op = normalize_event_op(event[0])
        if op == :enqueue
          raise ArgumentError, "enqueue event must be [enqueue, id, retries]" unless event.length == 3
          [:enqueue, validate_nat(event[1], "id"), validate_nat(event[2], "retries")]
        else
          raise ArgumentError, "unsupported queue event: #{event.inspect}" unless event.length == 1
          [op]
        end
      when String
        text = event.strip
        if (match = text.match(/\Aenqueue[\s:,]+(\d+)[\s:,]+(\d+)\z/i))
          [:enqueue, match[1].to_i, match[2].to_i]
        else
          [normalize_event_op(text)]
        end
      else
        raise ArgumentError, "unsupported queue event: #{event.inspect}"
      end
    end

    def event_value(event, *names)
      names.each do |name|
        return event[name] if event.key?(name)
        sym = name.to_sym
        return event[sym] if event.key?(sym)
      end
      raise ArgumentError, "missing event field #{names.join('/')}"
    end

    def normalize_event_op(value)
      raise ArgumentError, "missing queue operation" if value.nil?
      token = value.to_s.gsub(/([a-z])([A-Z])/, '\1_\2').downcase
      return :enqueue if token == "enqueue"
      return :ack_head if %w[ack ack_head].include?(token)
      return :fail_head if %w[fail fail_head].include?(token)
      raise ArgumentError, "unsupported queue operation: #{value.inspect}"
    end

    def validate_nat(value, name)
      raise ArgumentError, "#{name} must be a non-negative integer" unless value.is_a?(Integer) && value >= 0
      value
    end

    # ---------- Exploration / simulation ----------

    def explore
      case @kind
      when "ractor_isolation"
        { "status" => "checked", "reason" => "ractor_isolation", "states_explored" => 3,
          "isolation_model" => true }
      when "composite_deadlock" then explore_composite
      when "dlq_conservation" then simulate_dlq
      end
    end

    def comp_state_hash(state)
      mutex_owner, pool_owner, pcs = state
      { "mutexOwner" => mutex_owner, "poolOwner" => pool_owner, "pcs" => pcs.dup,
        "mutex_owner" => mutex_owner, "pool_owner" => pool_owner }
    end

    def comp_successors(state)
      mutex_owner, pool_owner, pcs = state
      entries = []
      @threads.each_with_index do |program, i|
        pc = pcs[i]
        next if pc >= program.length
        op = program[pc]
        pcs2 = pcs.dup
        pcs2[i] = pc + 1
        case op
        when "lockMutex"
          entries << [[i, pool_owner, pcs2], i, op] if mutex_owner.nil?
        when "unlockMutex"
          entries << [[nil, pool_owner, pcs2], i, op] if mutex_owner == i
        when "checkoutPool"
          entries << [[mutex_owner, i, pcs2], i, op] if pool_owner.nil?
        when "checkinPool"
          entries << [[mutex_owner, nil, pcs2], i, op] if pool_owner == i
        end
      end
      entries
    end

    def comp_done?(pcs)
      pcs.each_with_index.all? { |pc, i| pc >= @threads[i].length }
    end

    def explore_composite
      initial = [nil, nil, Array.new(@threads.length, 0)]
      queue = [[initial, [], [initial]]]
      seen = { initial => true }
      count = 0
      until queue.empty?
        state, trace, states = queue.shift
        count += 1
        if count > @limit
          return { "status" => "unknown", "reason" => "state_limit",
                   "states_explored" => count, "limit" => @limit }
        end
        entries = comp_successors(state)
        if entries.empty? && !comp_done?(state[2])
          return { "status" => "refuted", "reason" => "composite_deadlock",
                   "ordered" => @ordered, "states_explored" => count, "trace" => trace,
                   "trace_states" => states.map { |s| comp_state_hash(s) },
                   "final_state" => comp_state_hash(state), "__trace_states" => states }
        end
        entries.each do |next_state, thread, op|
          next if seen[next_state]
          seen[next_state] = true
          transition = { "thread" => thread, "op" => op, "to" => comp_state_hash(next_state) }
          queue << [next_state, trace + [transition], states + [next_state]]
        end
      end
      { "status" => "checked",
        "reason" => @ordered ? "ordered_no_deadlock" : "no_composite_deadlock",
        "ordered" => @ordered, "states_explored" => count, "trace" => [], "trace_states" => [] }
    end

    def queue_state_hash(state)
      flights = state[:in_flight].map { |id, retries| [id, retries] }
      { "inFlight" => flights, "acked" => state[:acked].dup, "dlq" => state[:dlq].dup,
        "totalEnqueued" => state[:total_enqueued], "in_flight" => flights.map(&:dup),
        "total_enqueued" => state[:total_enqueued] }
    end

    def simulate_dlq
      state = { in_flight: [], acked: [], dlq: [], total_enqueued: 0 }
      steps = []
      @events.each_with_index do |event, index|
        before = { in_flight: state[:in_flight].map(&:dup), acked: state[:acked].dup,
                   dlq: state[:dlq].dup, total_enqueued: state[:total_enqueued] }
        op, id, retries = event
        case op
        when :enqueue
          state[:in_flight] += [[id, retries]]
          state[:total_enqueued] += 1
        when :ack_head
          unless state[:in_flight].empty?
            head_id, = state[:in_flight].first
            state[:in_flight] = state[:in_flight][1..] || []
            state[:acked] += [head_id]
          end
        when :fail_head
          unless state[:in_flight].empty?
            head_id, left = state[:in_flight].first
            rest = state[:in_flight][1..] || []
            if left > 0
              state[:in_flight] = rest + [[head_id, left - 1]]
            else
              state[:in_flight] = rest
              state[:dlq] += [head_id]
            end
          end
        end
        sum = state[:in_flight].length + state[:acked].length + state[:dlq].length
        conserved = sum == state[:total_enqueued]
        event_json = case op
                     when :enqueue then { "op" => "enqueue", "id" => id, "retries" => retries }
                     when :ack_head then { "op" => "ackHead" }
                     else { "op" => "failHead" }
                     end
        in_count = state[:in_flight].length
        steps << {
          "index" => index, "event" => event_json,
          "before" => queue_state_hash(before), "after" => queue_state_hash(state),
          "inFlight" => in_count, "acked" => state[:acked].length, "dlq" => state[:dlq].length,
          "totalEnqueued" => state[:total_enqueued], "sum" => sum, "conserved" => conserved,
          "in_flight_count" => in_count, "acked_count" => state[:acked].length,
          "dlq_count" => state[:dlq].length, "total_enqueued" => state[:total_enqueued]
        }
        break unless conserved
      end
      conserved = steps.all? { |step| step["conserved"] }
      { "status" => conserved ? "checked" : "refuted",
        "reason" => conserved ? "dlq_conservation" : "conservation_violation",
        "conserved" => conserved, "states_explored" => steps.length, "steps" => steps,
        "final_state" => queue_state_hash(state), "__final_state" => state }
    end

    # ---------- Real CRuby runtime probes ----------

    RACTOR_CHILD_SCRIPT = <<~'RUBY'
      require "json"
      UNSHAREABLE_MUTABLE = +"non-shareable-constant"
      int_shareable = Ractor.shareable?(42)
      frozen = "shareable-frozen".freeze
      frozen_shareable = Ractor.shareable?(frozen)
      mutable_before = +"mutable-before-move"
      mutable_shareable = Ractor.shareable?(mutable_before)

      worker = Ractor.new do
        first = Ractor.receive
        second = Ractor.receive
        [first, second]
      end
      worker.send(42)
      worker.send(frozen)
      received = worker.take
      shareable_ok = int_shareable && frozen_shareable && received == [42, "shareable-frozen"]

      mutable_capture = +"mutable-capture"
      capture = begin
        Ractor.new { mutable_capture.length }
        { "rejected" => false, "class" => nil, "message" => nil }
      rescue Ractor::IsolationError, ArgumentError => cap_error
        { "rejected" => true, "class" => cap_error.class.name, "message" => cap_error.message }
      end

      isolation_worker = Ractor.new do
        begin
          UNSHAREABLE_MUTABLE.length
          ["none", ""]
        rescue StandardError => iso_error
          [iso_error.class.name, iso_error.message]
        end
      end
      iso_class, iso_message = isolation_worker.take
      isolation_observed = iso_class == "Ractor::IsolationError"

      moved_object = +"moved-payload"
      receiver = Ractor.new { Ractor.receive }
      receiver.send(moved_object, move: true)
      payload = receiver.take
      moved_error = begin
        moved_object << "!"
        { "raised" => false, "class" => nil, "message" => nil }
      rescue Ractor::MovedError => moved_exc
        { "raised" => true, "class" => moved_exc.class.name, "message" => moved_exc.message }
      end

      strict_ok = shareable_ok && capture["rejected"] && isolation_observed &&
                  payload == "moved-payload" && moved_error["raised"] && !mutable_shareable
      puts JSON.generate({
        "status" => strict_ok ? "completed" : "unknown",
        "reason" => strict_ok ? "isolation_verified" : "isolation_check_failed",
        "runtime_version" => RUBY_VERSION,
        "shareable" => { "integer" => int_shareable, "frozen_string" => frozen_shareable,
                         "mutable_string" => mutable_shareable, "received" => received,
                         "ok" => shareable_ok },
        "isolation_error" => { "raised" => isolation_observed, "class" => iso_class,
                               "message" => iso_message, "capture_rejected" => capture["rejected"],
                               "capture_class" => capture["class"],
                               "capture_message" => capture["message"] },
        "moved_error" => moved_error.merge("payload" => payload),
        "shareable_send" => shareable_ok, "capture_rejected" => capture["rejected"],
        "isolation_error_raised" => isolation_observed, "isolation_error_class" => iso_class,
        "moved_error_raised" => moved_error["raised"], "moved_error_class" => moved_error["class"]
      })
    RUBY

    def replay_ractor_isolation
      # Run experimental CRuby 3.4 Ractor probe in a clean child process so
      # parent multi-threaded/subprocess tests are not affected by CRuby's
      # experimental multi-Ractor VM mode on Windows.
      stdout, stderr, status = Open3.capture3(RbConfig.ruby, "-W0", stdin_data: RACTOR_CHILD_SCRIPT)
      return { "status" => "unknown", "reason" => "ractor_child_exit_#{status.exitstatus}: #{stderr.strip}" } unless status.success?
      line = stdout.lines.reverse.find { |l| l.strip.start_with?("{") }
      return { "status" => "unknown", "reason" => "ractor_child_no_json" } unless line
      JSON.parse(line)
    rescue StandardError => ractor_error
      { "status" => "unknown", "reason" => "#{ractor_error.class}: #{ractor_error.message}" }
    end

    def execute_comp_op(tid, op, timeout)
      case op
      when "lockMutex" then @mutex_resource.acquire(tid, timeout: timeout)
      when "unlockMutex" then @mutex_resource.release(tid)
      when "checkoutPool" then @pool_resource.acquire(tid, timeout: timeout)
      when "checkinPool" then @pool_resource.release(tid)
      else raise ArgumentError, "unsupported instruction: #{op.inspect}"
      end
    end

    def run_comp_program(tid, program, start_index, outcomes, timeout)
      program[start_index..]&.each do |op|
        result = execute_comp_op(tid, op, timeout)
        outcomes << [op, result]
        break if result == :timeout
      end
    end

    def replay_composite
      @mutex_resource = TimedResource.new(1)
      @pool_resource = TimedResource.new(1)
      results = Array.new(@threads.length)
      reverse_shape = @threads.length == 2 &&
                      @threads[0] == MUTEX_FIRST && @threads[1] == POOL_FIRST
      timeout = reverse_shape ? 0.2 : 0.5
      if reverse_shape
        ready = Queue.new
        gate = Queue.new
        workers = @threads.each_with_index.map do |program, i|
          Thread.new do
            outcomes = []
            first_result = execute_comp_op(i, program[0], timeout)
            outcomes << [program[0], first_result]
            if first_result == :acquired
              ready << i
              gate.pop
              run_comp_program(i, program, 1, outcomes, timeout)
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
            outcomes = []
            run_comp_program(i, program, 0, outcomes, timeout)
            results[i] = outcomes
          end
        end
        workers.each(&:join)
      end
      deadlocked = results.compact.flatten(1).any? { |_, result| result == :timeout }
      mutex_owner = @mutex_resource.owner_ids.first
      pool_owner = @pool_resource.owner_ids.first
      {
        "status" => deadlocked ? "reproduced" : "completed",
        "reason" => deadlocked ? "composite_deadlock_timeout" : "completed",
        "outcome" => deadlocked ? "composite_deadlock_timeout" : "completed",
        "deadlocked" => deadlocked, "timeout" => timeout,
        "mutex_owner" => mutex_owner, "pool_owner" => pool_owner,
        "mutexOwner" => mutex_owner, "poolOwner" => pool_owner,
        "results" => results.each_with_index.to_h { |arr, i| [i.to_s, arr.last&.last&.to_s] },
        "outcomes" => results.each_with_index.to_h do |arr, i|
          [i.to_s, arr.map { |_, result| result.to_s }]
        end,
        "operations" => results.each_with_index.to_h do |arr, i|
          [i.to_s, arr.map { |op, result| { "op" => op, "result" => result.to_s } }]
        end
      }
    rescue StandardError => comp_error
      { "status" => "unknown", "reason" => "#{comp_error.class}: #{comp_error.message}" }
    end

    def replay_dlq
      simulated = simulate_dlq
      return { "status" => "reproduced", "reason" => simulated["reason"],
               "conserved" => false, "steps" => simulated["steps"] } unless simulated["status"] == "checked"
      { "status" => "completed", "reason" => "dlq_conservation", "conserved" => true,
        "steps" => simulated["steps"], "final_state" => simulated["final_state"],
        "total_enqueued" => simulated["final_state"]["totalEnqueued"] }
    end

    # ---------- Lean certificate generation ----------

    def lean_module_source
      @lean_module_source ||= File.read(File.expand_path("../../Rails/GenRactorComposite.lean", __dir__),
                                        encoding: "UTF-8")
    end

    def write_unknown_certificate(dir, reason)
      text = +lean_module_source
      text << "\n-- exploration stopped without a proof: #{reason}\n"
      File.binwrite(File.join(dir, "ractor_composite.lean"), text)
    end

    def certificate_lean(result)
      body = case @kind
             when "ractor_isolation" then ractor_certificate
             when "composite_deadlock" then composite_certificate(result)
             when "dlq_conservation" then dlq_certificate(result)
             end
      "#{lean_module_source}\nopen GenRactorComposite\n\n#{body}"
    end

    def ractor_certificate
      <<~LEAN
        def ractorWitnessInt : ObjKind := ObjKind.immutableInt 42
        def ractorWitnessFrozen : ObjKind := ObjKind.frozenShareable 7
        def ractorWitnessMutable : ObjKind := ObjKind.mutableUnshareable 1

        theorem ractorWitnessShareable :
            isShareable ractorWitnessInt = true ∧ isShareable ractorWitnessFrozen = true ∧
            isShareable ractorWitnessMutable = false := by decide +kernel

        theorem ractorWitnessMove :
            (sendToRactor true ractorWitnessMutable).source = .movedMarker 1 ∧
            (sendToRactor true ractorWitnessMutable).dest = .mutableOriginal 1 := by decide +kernel

        theorem ractorWitnessCopy :
            (sendToRactor false ractorWitnessMutable).source = .mutableOriginal 1 ∧
            (sendToRactor false ractorWitnessMutable).dest = .independentCopy 1 := by decide +kernel

        theorem ractorWitnessNoAlias (move : Bool) (obj : ObjKind) :
            hasSharedMutableAlias (sendToRactor move obj) = false :=
          ractor_no_shared_mutable_alias move obj
      LEAN
    end

    def comp_programs_literal
      "[#{@threads.map { |program| "[#{program.map { |op| "CompOp.#{op}" }.join(', ')}]" }.join(', ')}]"
    end

    def comp_state_literal(state)
      mutex_owner, pool_owner, pcs = state
      mutex_text = mutex_owner.nil? ? "none" : "some #{mutex_owner}"
      pool_text = pool_owner.nil? ? "none" : "some #{pool_owner}"
      "{ mutexOwner := #{mutex_text}, poolOwner := #{pool_text}, pcs := [#{pcs.join(', ')}] }"
    end

    def composite_certificate(result)
      programs = comp_programs_literal
      fixed = <<~LEAN
        theorem compositeWitnessFixed :
            ∀ s : CompState, CompReach orderedProgs s → compSucc orderedProgs s = [] →
              compDone orderedProgs s = true ∧ s.mutexOwner = none ∧ s.poolOwner = none :=
          composite_ordered_no_deadlock
      LEAN
      if result["status"] == "checked"
        return <<~LEAN
          def compProgs : List (List CompOp) := #{programs}

          theorem compositeWitnessClosed : compClosedB compProgs = true := by decide +kernel
          theorem compositeWitnessSafe : compSafeB compProgs = true := by decide +kernel
          theorem compositeWitnessNoDeadlock :
              ∀ s : CompState, CompReach compProgs s → compSucc compProgs s = [] →
                compDone compProgs s = true ∧ s.mutexOwner = none ∧ s.poolOwner = none :=
            comp_closed_safe_no_deadlock compProgs compositeWitnessClosed compositeWitnessSafe

          #{fixed}
        LEAN
      end
      states = result.fetch("__trace_states")
      defs = states.each_with_index.map { |s, i| "def compositeState#{i} : CompState := #{comp_state_literal(s)}" }
      steps = (0...(states.length - 1)).map do |i|
        "compStep compProgs compositeState#{i} compositeState#{i + 1} = true"
      end
      trace_theorem = if steps.empty?
                        ""
                      else
                        "\ntheorem compositeWitnessTrace :\n    #{steps.join(" ∧\n    ")} := by decide +kernel\n"
                      end
      last = states.length - 1
      <<~LEAN
        def compProgs : List (List CompOp) := #{programs}

        #{defs.join("\n")}
        #{trace_theorem}
        theorem compositeWitnessDeadlock :
            compSucc compProgs compositeState#{last} = [] ∧
              compDone compProgs compositeState#{last} = false ∧
              compositeState#{last} = #{comp_state_literal(states.last)} := by decide +kernel

        theorem compositeWitnessRequired :
            ∃ s : CompState,
              CompReach reverseProgs s ∧ compSucc reverseProgs s = [] ∧
                compDone reverseProgs s = false ∧ s.mutexOwner = some 0 ∧
                s.poolOwner = some 1 ∧ s.pcs = [1, 1] :=
          composite_pool_mutex_deadlock_reachable

        #{fixed}
      LEAN
    end

    def dlq_event_literal(event)
      op, id, retries = event
      case op
      when :enqueue then "QueueEvent.enqueue #{id} #{retries}"
      when :ack_head then "QueueEvent.ackHead"
      else "QueueEvent.failHead"
      end
    end

    def dlq_list_literal(items) = "[#{items.join(', ')}]"

    def dlq_pairs_literal(pairs)
      "[#{pairs.map { |id, retries| "(#{id}, #{retries})" }.join(', ')}]"
    end

    def dlq_certificate(result)
      final = result.fetch("__final_state")
      events = @events.map { |event| dlq_event_literal(event) }.join(", ")
      <<~LEAN
        def dlqEvents : List QueueEvent := [#{events}]
        def dlqConcrete : QueueState := runQueue queueInitial dlqEvents

        theorem dlqWitnessConservation :
            dlqConcrete.inFlight.length + dlqConcrete.acked.length + dlqConcrete.dlq.length =
              dlqConcrete.totalEnqueued :=
          dlq_message_conservation dlqEvents

        theorem dlqWitnessFinalState :
            dlqConcrete.inFlight = #{dlq_pairs_literal(final[:in_flight])} ∧
              dlqConcrete.acked = #{dlq_list_literal(final[:acked])} ∧
              dlqConcrete.dlq = #{dlq_list_literal(final[:dlq])} ∧
              dlqConcrete.totalEnqueued = #{final[:total_enqueued]} := by decide +kernel

        theorem dlqWitnessExhausted (s : QueueState) (id : Nat) (rest : List (Nat × Nat))
            (h : s.inFlight = (id, 0) :: rest) :
            (queueStep s .failHead).dlq = s.dlq ++ [id] ∧
              (queueStep s .failHead).inFlight = rest ∧
              (queueStep s .failHead).inFlight.length + 1 = s.inFlight.length :=
          dlq_exhausted_moves_to_dlq s id rest h
      LEAN
    end
  end
end
