# frozen_string_literal: true

require "json"
require "timeout"
require "thread"
require_relative "common"

module RailsFormal
  module Ml50Ir
    # Bounded Concurrency IR for issue #100.
    #
    # The IR is a static set of threads over shared variables, registers, and
    # named exclusive locks. It enumerates interleavings up to explicit bounds
    # and separates safety (property violations, races, deadlocks) from
    # liveness (all threads terminating under a fair scheduler). It is not a
    # model of the Ruby VM, a CPU, or any DBMS lock manager.
    module Concurrency
      class ProgramError < ArgumentError; end

      class Expression
        def self.evaluate(expr, regs, vars)
          case expr
          when Integer, String, true, false, nil
            expr
          when Hash
            if expr.key?("literal")
              expr.fetch("literal")
            elsif expr.key?("reg")
              name = expr.fetch("reg").to_s
              raise ProgramError, "unbound register #{name}" unless regs.key?(name)
              regs.fetch(name)
            elsif expr.key?("var")
              name = expr.fetch("var").to_s
              raise ProgramError, "unbound shared variable #{name}" unless vars.key?(name)
              vars.fetch(name)
            elsif expr.key?("add")
              left, right = expr.fetch("add")
              a = evaluate(left, regs, vars)
              b = evaluate(right, regs, vars)
              unless a.is_a?(Integer) && b.is_a?(Integer)
                raise Unsupported.new("concurrency.expression.add", "only integer addition is modeled")
              end
              a + b
            elsif expr.key?("eq")
              left, right = expr.fetch("eq")
              evaluate(left, regs, vars) == evaluate(right, regs, vars)
            else
              raise Unsupported.new("concurrency.expression", "unknown expression keys #{expr.keys.sort.join(',')}")
            end
          else
            raise Unsupported.new("concurrency.expression", "unsupported expression #{expr.class}")
          end
        end
      end

      class Machine
        attr_reader :program, :max_states, :max_steps

        def initialize(program, max_states: 10_000, max_steps: 200)
          @program = Common.stringify_keys(program)
          @max_states = Integer(max_states)
          @max_steps = Integer(max_steps)
          validate!
        end

        def initial_state
          {
            "vars" => Common.deep_copy(program.fetch("variables", {})),
            "regs" => threads.keys.to_h { |thread| [thread, {}] },
            "pc" => threads.keys.to_h { |thread| [thread, 0] },
            "locks" => Common.deep_copy(program.fetch("locks", {})),
            "blocked" => {},
            "trace" => [],
            "steps" => 0,
            "deadlocked" => false
          }
        end

        def explore
          if threads.empty? || threads.values.all?(&:empty?)
            return {
              "status" => "empty_domain",
              "criterion" => "ML50-IR-15-CONCURRENCY",
              "classification" => "empty_domain",
              "reason" => "program has no threads or no operations",
              "memory_model" => memory_model,
              "profile" => profile,
              "empty_domain" => true
            }
          end
          unless memory_model == "sc"
            return {
              "status" => "unknown",
              "criterion" => "ML50-IR-15-CONCURRENCY",
              "classification" => "unknown",
              "reason" => "memory model #{memory_model.inspect} is not modeled; no ordering claim is made",
              "memory_model" => memory_model,
              "profile" => profile,
              "safety" => { "status" => "unknown", "counterexample" => nil, "race_candidates" => [], "deadlock" => nil },
              "liveness" => { "status" => "unknown", "assumption" => "not_claimed" },
              "empty_domain" => false
            }
          end

          start = initial_state
          queue = [[start, []]]
          seen = {}
          states = 0
          schedules = 0
          counterexample = nil
          deadlock = nil
          race_candidates = []
          bound_exhausted = false

          until queue.empty?
            state, schedule = queue.shift
            states += 1
            if states > max_states
              bound_exhausted = true
              break
            end

            race_candidates.concat(race_candidates_at(state, schedule))
            if complete?(state)
              schedules += 1
              violation = property_violation(state)
              if violation
                counterexample ||= { "schedule" => schedule, "trace" => state.fetch("trace"),
                                     "violation" => violation, "final_state" => snapshot(state) }
              end
              next
            end

            runnable = runnable_threads(state)
            if runnable.empty?
              deadlock ||= { "schedule" => schedule, "trace" => state.fetch("trace"),
                             "locks" => state.fetch("locks"), "blocked" => state.fetch("blocked"),
                             "reason" => "no runnable thread and not all threads terminated" }
              next
            end

            if state.fetch("steps") >= max_steps
              bound_exhausted = true
              next
            end

            runnable.each do |thread|
              next_state = step(state, thread)
              next unless next_state

              key = state_key(next_state)
              next if seen[key]

              seen[key] = true
              queue << [next_state, schedule + [thread]]
            end
          end

          {
            "status" => classify(counterexample, deadlock, bound_exhausted),
            "criterion" => "ML50-IR-15-CONCURRENCY",
            "program" => program.fetch("name", "unnamed"),
            "memory_model" => memory_model,
            "profile" => profile,
            "bounds" => { "max_states" => max_states, "max_steps" => max_steps,
                          "states_explored" => states, "complete_schedules" => schedules,
                          "states_truncated" => bound_exhausted },
            "safety" => {
              "status" => counterexample ? "failed" : (bound_exhausted ? "unknown" : "passed_bounded"),
              "counterexample" => counterexample,
              "race_candidates" => race_candidates.first(20),
              "deadlock" => deadlock,
              "note" => "Safety is bounded by the explicit state/step limits."
            },
            "liveness" => {
              "status" => deadlock ? "failed" : (bound_exhausted ? "unknown" : "passed_bounded"),
              "assumption" => "fair_scheduler",
              "note" => "All admitted programs are finite; fairness is recorded as an assumption, not proved for an arbitrary VM."
            },
            "classification" => classify(counterexample, deadlock, bound_exhausted),
            "empty_domain" => false
          }
        end

        def replay(schedule)
          state = initial_state
          schedule.each do |thread|
            raise ProgramError, "schedule references unknown thread #{thread.inspect}" unless threads.key?(thread)
            unless runnable_threads(state).include?(thread)
              raise ProgramError, "thread #{thread.inspect} is not runnable in the replay state"
            end

            state = step(state, thread)
          end
          {
            "status" => complete?(state) ? "replayed" : "partial",
            "final_state" => snapshot(state),
            "trace" => state.fetch("trace"),
            "property_violation" => property_violation(state),
            "deadlocked" => runnable_threads(state).empty? && !complete?(state)
          }
        end

        def property_violation(state)
          property = program["property"]
          return nil unless property

          case property.fetch("kind", "final_equals")
          when "final_equals"
            name = property.fetch("var")
            expected = property.fetch("value")
            observed = state.fetch("vars")[name]
            return nil if observed == expected

            { "kind" => "final_equals", "variable" => name, "expected" => expected, "observed" => observed }
          when "never"
            condition = property.fetch("condition")
            return nil unless Expression.evaluate(condition, {}, state.fetch("vars")) == true

            { "kind" => "never", "condition" => condition }
          else
            raise Unsupported.new("concurrency.property", "unknown property #{property['kind'].inspect}")
          end
        end

        def threads
          program.fetch("threads", {})
        end

        def memory_model
          program.fetch("memory_model", "sc")
        end

        def profile
          {
            "memory_model" => memory_model,
            "supported" => memory_model == "sc",
            "atomicity" => program.fetch("atomicity", "mutex_and_atomic_blocks"),
            "lock_semantics" => "exclusive named mutex; recursive acquisition is unsupported",
            "read_semantics" => "reads observe the last write in the explored interleaving",
            "ordering_assumption" => program.fetch("ordering", "no_reordering"),
            "scheduler" => "exhaustive finite interleaving up to the recorded bounds",
            "fairness" => "liveness assumes a fair scheduler",
            "not_evidence_for" => [
              "Ruby VM or CPU memory model",
              "other Ruby implementations",
              "C extensions or native threads",
              "DBMS lock managers"
            ]
          }
        end

        private

        def validate!
          raise ProgramError, "schema_version must be #{SCHEMA_VERSION}" unless program["schema_version"] == SCHEMA_VERSION
          raise ProgramError, "kind must be ml50_concurrency_program" unless program["kind"] == "ml50_concurrency_program"
          raise ProgramError, "threads must be an object" unless threads.is_a?(Hash)

          threads.each do |name, ops|
            raise ProgramError, "thread #{name} operations must be an array" unless ops.is_a?(Array)

            validate_ops!(ops, name)
          end
          raise ProgramError, "max_states must be positive" unless max_states.positive?
          raise ProgramError, "max_steps must be positive" unless max_steps.positive?
          unless %w[sc mri_gvl relaxed].include?(memory_model)
            raise Unsupported.new("concurrency.memory_model", "unknown memory model #{memory_model.inspect}")
          end
        end

        def validate_ops!(ops, thread)
          ops.each do |op|
            raise ProgramError, "operation must be an object" unless op.is_a?(Hash)

            case op["op"]
            when "read", "write"
              raise ProgramError, "#{op['op']} requires var" unless op["var"].is_a?(String)
              raise ProgramError, "read requires reg" if op["op"] == "read" && !op["reg"].is_a?(String)
              raise ProgramError, "write requires expr" if op["op"] == "write" && !op.key?("expr")
            when "local"
              raise ProgramError, "local requires reg" unless op["reg"].is_a?(String)
              raise ProgramError, "local requires expr" unless op.key?("expr")
            when "lock", "unlock"
              raise ProgramError, "#{op['op']} requires name" unless op["name"].is_a?(String)
            when "nop"
              next
            when "atomic"
              body = op["body"]
              raise ProgramError, "atomic requires a body array" unless body.is_a?(Array)

              validate_ops!(body, thread)
            else
              raise Unsupported.new("concurrency.op", "unknown operation #{op['op'].inspect} in thread #{thread}")
            end
          end
        end

        def runnable_threads(state)
          threads.keys.select do |thread|
            next false if complete_thread?(state, thread)

            op = current_op(state, thread)
            next false if op.nil?

            if op["op"] == "lock" && lock_owner(state, op.fetch("name"))
              state.fetch("blocked")[thread] = op.fetch("name")
              false
            else
              state.fetch("blocked").delete(thread)
              true
            end
          end
        end

        def complete_thread?(state, thread)
          state.fetch("pc").fetch(thread) >= threads.fetch(thread).length
        end

        def complete?(state)
          threads.keys.all? { |thread| complete_thread?(state, thread) }
        end

        def current_op(state, thread)
          threads.fetch(thread)[state.fetch("pc").fetch(thread)]
        end

        def lock_owner(state, name)
          state.fetch("locks")[name]
        end

        def step(state, thread)
          next_state = Common.deep_copy(state)
          op = current_op(next_state, thread)
          regs = next_state.fetch("regs").fetch(thread)
          label = nil

          case op.fetch("op")
          when "read"
            regs[op.fetch("reg")] = next_state.fetch("vars").fetch(op.fetch("var"))
            label = "#{thread}:read:#{op.fetch('var')}"
          when "write"
            next_state.fetch("vars")[op.fetch("var")] = Expression.evaluate(op.fetch("expr"), regs, next_state.fetch("vars"))
            label = "#{thread}:write:#{op.fetch('var')}=#{next_state.fetch('vars').fetch(op.fetch('var'))}"
          when "local"
            regs[op.fetch("reg")] = Expression.evaluate(op.fetch("expr"), regs, next_state.fetch("vars"))
            label = "#{thread}:local:#{op.fetch('reg')}"
          when "lock"
            name = op.fetch("name")
            owner = lock_owner(next_state, name)
            if owner
              next_state.fetch("blocked")[thread] = name if owner != thread
              return nil
            end
            next_state.fetch("locks")[name] = thread
            label = "#{thread}:lock:#{name}"
          when "unlock"
            name = op.fetch("name")
            return nil if lock_owner(next_state, name) != thread

            next_state.fetch("locks")[name] = nil
            label = "#{thread}:unlock:#{name}"
          when "nop"
            label = "#{thread}:nop"
          when "atomic"
            label = "#{thread}:atomic:begin"
            next_state.fetch("trace") << label
            op.fetch("body").each do |inner|
              return nil unless run_atomic_op(next_state, thread, inner)
            end
            label = "#{thread}:atomic:end"
          end

          next_state.fetch("pc")[thread] += 1
          next_state.fetch("trace") << label
          next_state["steps"] += 1
          next_state
        end

        def run_atomic_op(state, thread, op)
          regs = state.fetch("regs").fetch(thread)
          case op.fetch("op")
          when "read"
            regs[op.fetch("reg")] = state.fetch("vars").fetch(op.fetch("var"))
          when "write"
            state.fetch("vars")[op.fetch("var")] = Expression.evaluate(op.fetch("expr"), regs, state.fetch("vars"))
          when "local"
            regs[op.fetch("reg")] = Expression.evaluate(op.fetch("expr"), regs, state.fetch("vars"))
          else
            raise Unsupported.new("concurrency.atomic", "atomic body supports only read/write/local")
          end
          state.fetch("trace") << "#{thread}:atomic-op:#{op.fetch('op')}:#{op['var'] || op['reg']}"
          true
        end

        def race_candidates_at(state, schedule)
          accesses = runnable_threads(state).filter_map do |thread|
            op = current_op(state, thread)
            next unless op && %w[read write].include?(op["op"])

            { "thread" => thread, "var" => op.fetch("var"), "kind" => op["op"], "locks" => held_locks(state, thread) }
          end
          candidates = []
          accesses.combination(2) do |left, right|
            next unless left["var"] == right["var"]
            next unless left["kind"] == "write" || right["kind"] == "write"
            next unless (left["locks"] & right["locks"]).empty?

            candidates << {
              "schedule" => schedule,
              "threads" => [left["thread"], right["thread"]],
              "variable" => left["var"],
              "accesses" => [left["kind"], right["kind"]],
              "held_locks" => [left["locks"], right["locks"]],
              "classification" => "potential_conflict_without_common_lock"
            }
          end
          candidates
        end

        def held_locks(state, thread)
          state.fetch("locks").select { |_name, owner| owner == thread }.keys
        end

        def state_key(state)
          Common.canonical_json(
            "vars" => state.fetch("vars"),
            "regs" => state.fetch("regs"),
            "pc" => state.fetch("pc"),
            "locks" => state.fetch("locks"),
            "blocked" => state.fetch("blocked")
          )
        end

        def snapshot(state)
          {
            "vars" => state.fetch("vars"),
            "regs" => state.fetch("regs"),
            "pc" => state.fetch("pc"),
            "locks" => state.fetch("locks"),
            "blocked" => state.fetch("blocked"),
            "steps" => state.fetch("steps")
          }
        end

        def classify(counterexample, deadlock, bound_exhausted)
          return "empty_domain" if threads.empty? || threads.values.all?(&:empty?)
          return "property_violation" if counterexample
          return "deadlock" if deadlock
          return "unknown" if bound_exhausted

          "safe_bounded"
        end
      end

      # Real Ruby thread probe for the same lost-update schedule. MRI's GVL is
      # not a memory-model guarantee; this probe is evidence for this schedule
      # on this engine only, and returns `unknown` if the expected interleaving
      # is not observed.
      class RealProbe
        def self.run(iterations: 25, timeout: 5)
          return Common.status_report("empty_domain", "reason" => "iterations must be positive") unless iterations.to_i.positive?

          iterations = Integer(iterations)
          timeout = Float(timeout)
          observations = []
          mutex_observations = []
          traces = []
          begin
            timed = Common.within_timeout(timeout * iterations) do
              iterations.times do
                lost = lost_update_once
                safe = mutex_once
                observations << lost.fetch(:value)
                mutex_observations << safe.fetch(:value)
                traces << lost.fetch(:trace)
              end
              :completed
            end
            if timed.is_a?(Hash) && timed["status"] == "timeout"
              return timed.merge("engine" => RUBY_ENGINE, "iterations_completed" => observations.length)
            end
          rescue StandardError => error
            return Common.status_report("blocked_external", "reason" => "#{error.class}: #{error.message}",
                                        "engine" => RUBY_ENGINE)
          end
          lost_count = observations.count(1)
          mutex_count = mutex_observations.count(2)
          status = if lost_count == iterations && mutex_count == iterations
                     "passed"
                   elsif lost_count.zero? || mutex_count.zero?
                     "unknown"
                   else
                     "failed"
                   end
          {
            "status" => status,
            "criterion" => "ML50-IR-15-REAL-PROBE",
            "engine" => RUBY_ENGINE,
            "ruby_version" => RUBY_VERSION,
            "iterations" => iterations,
            "unsynchronized" => {
              "final_values" => observations,
              "lost_update_count" => lost_count,
              "expected_lost_update" => 1
            },
            "mutex" => {
              "final_values" => mutex_observations,
              "serialized_count" => mutex_count,
              "expected_final" => 2
            },
            "observed_traces" => traces.first(3),
            "interleaving_observed" => traces.all? { |trace| reads_before_writes?(trace) },
            "profile" => "mri_gvl_cooperative_threads",
            "not_evidence_for" => ["JRuby", "TruffleRuby", "relaxed hardware", "C extensions", "a general race detector"],
            "note" => "Queue barriers force both reads before either write; this demonstrates the specified schedule, not all schedules."
          }
        rescue Timeout::Error
          Common.status_report("timeout", "reason" => "real concurrency probe exceeded #{timeout * iterations}s",
                               "engine" => RUBY_ENGINE)
        end

        def self.lost_update_once
          first_gate = Queue.new
          second_gate = Queue.new
          x = 0
          trace = []
          trace_lock = Mutex.new
          first = Thread.new do
            a = x
            trace_lock.synchronize { trace << "t1:read:x=#{a}" }
            first_gate << true
            second_gate.pop
            x = a + 1
            trace_lock.synchronize { trace << "t1:write:x=#{x}" }
          end
          second = Thread.new do
            b = x
            trace_lock.synchronize { trace << "t2:read:x=#{b}" }
            second_gate << true
            first_gate.pop
            x = b + 1
            trace_lock.synchronize { trace << "t2:write:x=#{x}" }
          end
          first.join
          second.join
          { value: x, trace: trace }
        end

        def self.mutex_once
          mutex = Mutex.new
          x = 0
          threads = 2.times.map do
            Thread.new do
              mutex.synchronize { x += 1 }
            end
          end
          threads.each(&:join)
          { value: x }
        end

        def self.reads_before_writes?(trace)
          reads = trace.each_index.select { |index| trace[index].include?(":read:") }
          writes = trace.each_index.select { |index| trace[index].include?(":write:") }
          return false if reads.length != 2 || writes.length != 2

          reads.max < writes.min
        end
      end
    end
  end
end
