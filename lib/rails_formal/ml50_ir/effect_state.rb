# frozen_string_literal: true

require "json"
require "open3"
require "tmpdir"
require_relative "common"

module RailsFormal
  module Ml50Ir
    # Bounded Effect/State IR for issue #97.
    #
    # The IR records pure frame operations, ordered effects (database, HTTP,
    # clock, queue), transaction boundaries, exceptions, and bounded fuel. The
    # interpreter produces an ITF-compatible trace, and the property layer
    # checks ordering, frame preservation, rollback/partial-commit/unknown
    # classification, and trace refinement. It does not model a DBMS, an HTTP
    # client, a clock, or a job runner; those are handler responses supplied by
    # the caller and are reported as external boundaries.
    module EffectState
      class ProgramError < ArgumentError; end

      class Expression
        def self.evaluate(expr, vars)
          case expr
          when Integer, String, true, false, nil
            expr
          when Hash
            if expr.key?("literal")
              expr.fetch("literal")
            elsif expr.key?("var")
              name = expr.fetch("var").to_s
              raise ProgramError, "unbound variable #{name}" unless vars.key?(name)
              vars.fetch(name)
            elsif expr.key?("add")
              args = expr.fetch("add")
              raise ProgramError, "add expects two operands" unless args.is_a?(Array) && args.length == 2
              left = evaluate(args[0], vars)
              right = evaluate(args[1], vars)
              unless left.is_a?(Integer) && right.is_a?(Integer)
                raise Unsupported.new("expression.add", "only integer addition is modeled")
              end
              left + right
            elsif expr.key?("eq")
              args = expr.fetch("eq")
              raise ProgramError, "eq expects two operands" unless args.is_a?(Array) && args.length == 2
              evaluate(args[0], vars) == evaluate(args[1], vars)
            elsif expr.key?("not")
              !evaluate(expr.fetch("not"), vars)
            elsif expr.key?("and")
              expr.fetch("and").all? { |child| evaluate(child, vars) == true }
            else
              raise Unsupported.new("expression", "unknown expression keys #{expr.keys.sort.join(',')}")
            end
          else
            raise Unsupported.new("expression", "unsupported expression node #{expr.class}")
          end
        end
      end

      class Interpreter
        EFFECT_KINDS = %w[db_read db_write http_get clock_read enqueue_job].freeze
        EVENT_CLASS = {
          "db_read" => "read",
          "db_write" => "write",
          "http_get" => "external",
          "clock_read" => "external",
          "enqueue_job" => "external"
        }.freeze

        attr_reader :program, :max_steps

        def initialize(program, max_steps: 200, clock: 0)
          @program = Common.stringify_keys(program)
          @max_steps = Integer(max_steps)
          @clock = clock
          validate!
        end

        def run
          state = {
            "vars" => Common.deep_copy(program.fetch("variables", {})),
            "store" => Common.deep_copy(program.fetch("store", {})),
            "trace" => [],
            "events" => [],
            "tx_depth" => 0,
            "snapshot" => nil,
            "tx_writes" => 0,
            "committed_writes" => 0,
            "attempted_writes" => 0,
            "commit_unknown" => false,
            "partial" => false,
            "external_failures" => [],
            "frame_checks" => [],
            "steps" => 0,
            "status" => "running",
            "message" => nil,
            "value" => nil
          }
          begin
            execute_steps(program.fetch("steps"), state, caller_frame: false)
          rescue RaisedEffect => raised
            state["status"] = "raised"
            state["message"] = raised.message
          rescue BoundExceeded
            state["status"] = "out_of_fuel"
          end
          state["status"] = "returned" if state["status"] == "running"
          state["classification"] = classify(state)
          state["unsupported"] = unsupported_boundaries
          state
        end

        def check(abstract_trace: nil, expected_effects: nil)
          result = run
          checks = []
          checks << check_frame_preservation(result)
          checks << check_effect_order(result, expected_effects) if expected_effects
          checks << check_transaction_safety(result)
          checks << check_classification(result)
          checks << check_refinement(result, abstract_trace) if abstract_trace
          checks << check_bounded(result)
          bad = checks.reject { |row| row.fetch("status") == "passed" }
          status =
            if result.fetch("status") == "out_of_fuel"
              "unknown"
            elsif bad.empty?
              "passed"
            else
              "failed"
            end
          {
            "status" => status,
            "criterion" => "ML50-IR-12-EFFECT",
            "result" => result,
            "checks" => checks,
            "assumptions" => assumptions,
            "boundaries" => unsupported_boundaries
          }
        end

        private

        class RaisedEffect < StandardError; end

        def validate!
          raise ProgramError, "schema_version must be #{SCHEMA_VERSION}" unless program["schema_version"] == SCHEMA_VERSION
          raise ProgramError, "kind must be ml50_effect_state_program" unless program["kind"] == "ml50_effect_state_program"
          steps = program["steps"]
          raise ProgramError, "steps must be an array" unless steps.is_a?(Array)
          raise ProgramError, "max_steps must be positive" unless max_steps.positive?

          effects = program.fetch("effects", {})
          raise ProgramError, "effects must be an object" unless effects.is_a?(Hash)

          effects.each do |name, effect|
            unless effect.is_a?(Hash) && EFFECT_KINDS.include?(effect["kind"])
              raise Unsupported.new("effect.#{name}", "unknown effect kind #{effect.inspect}")
            end
            response = effect.fetch("response", {})
            raise ProgramError, "effect #{name} response must be an object" unless response.is_a?(Hash)
            if response["kind"] && !%w[success failure].include?(response["kind"])
              raise Unsupported.new("effect.#{name}.response", "unknown response kind #{response['kind']}")
            end
          end
          validate_steps!(steps)
        end

        def validate_steps!(steps)
          steps.each do |step|
            raise ProgramError, "step must be an object" unless step.is_a?(Hash)
            case step["op"]
            when "assign"
              raise ProgramError, "assign target is required" unless step["target"].is_a?(String)
            when "perform"
              raise ProgramError, "perform effect is required" unless step["effect"].is_a?(String)
              raise ProgramError, "unknown effect #{step['effect']}" unless effects.key?(step["effect"])
            when "transaction"
              validate_steps!(array!(step["steps"], "transaction.steps"))
            when "autocommit"
              validate_steps!(array!(step["steps"], "autocommit.steps"))
            when "pure_call"
              raise ProgramError, "pure_call name is required" unless step["name"].is_a?(String)
              validate_steps!(array!(step["body"], "pure_call.body"))
            when "raise"
              raise ProgramError, "raise message is required" unless step["message"].is_a?(String)
            when "assert"
              raise ProgramError, "assert expression is required" unless step.key?("expr")
            else
              raise Unsupported.new("step", "unknown step op #{step['op'].inspect}")
            end
          end
        end

        def array!(value, name)
          raise ProgramError, "#{name} must be an array" unless value.is_a?(Array)
          value
        end

        def effects
          program.fetch("effects", {})
        end

        def execute_steps(steps, state, caller_frame:)
          steps.each do |step|
            state["steps"] += 1
            raise BoundExceeded if state["steps"] > max_steps

            case step.fetch("op")
            when "assign"
              state.fetch("vars")[step.fetch("target")] = Expression.evaluate(step.fetch("expr"), state.fetch("vars"))
            when "perform"
              raise Unsupported.new("pure_call.effect", "a pure call may not perform an effect") if caller_frame

              perform_effect(step, state)
            when "transaction"
              raise Unsupported.new("pure_call.transaction", "a pure call may not open a transaction") if caller_frame

              run_transaction(step, state)
            when "autocommit"
              raise Unsupported.new("pure_call.autocommit", "a pure call may not use autocommit") if caller_frame

              execute_steps(step.fetch("steps"), state, caller_frame: caller_frame)
            when "pure_call"
              run_pure_call(step, state)
            when "raise"
              raise RaisedEffect, step.fetch("message")
            when "assert"
              next if Expression.evaluate(step.fetch("expr"), state.fetch("vars")) == true

              raise RaisedEffect, step.fetch("message", "assertion failed")
            end
          end
        end

        def run_pure_call(step, state)
          caller = state.fetch("vars")
          before = Common.deep_copy(caller)
          child = {}
          step.fetch("args", {}).each do |name, expr|
            child[name.to_s] = Expression.evaluate(expr, caller)
          end
          child_state = state.merge("vars" => child).dup
          execute_steps(step.fetch("body"), child_state, caller_frame: true)
          state["steps"] = child_state.fetch("steps")
          state["status"] = child_state.fetch("status")
          output = step["output"]
          caller[output.to_s] = child_state.fetch("vars")[output.to_s] if output
          after = Common.deep_copy(caller)
          changed = (before.keys | after.keys).select { |key| before[key] != after[key] }
          allowed = output ? [output.to_s] : []
          extra = changed - allowed
          state.fetch("frame_checks") << {
            "call" => step.fetch("name"),
            "changed" => changed.sort,
            "allowed" => allowed.sort,
            "caller_frame_preserved" => extra.empty?,
            "unexpected" => extra.sort
          }
        end

        def run_transaction(step, state)
          raise Unsupported.new("transaction", "nested transactions are not modeled") unless state["tx_depth"].zero?

          prior_committed = state.fetch("committed_writes")
          state["tx_depth"] = 1
          state["tx_writes"] = 0
          state["snapshot"] = Common.deep_copy(state.fetch("store"))
          state.fetch("events") << event("begin", "transaction.begin", state)
          begin
            execute_steps(step.fetch("steps"), state, caller_frame: false)
            if step["commit_failure"]
              state["commit_unknown"] = true
              failure = Common.stringify_keys(step.fetch("commit_failure"))
              state.fetch("events") << event("commit_attempt", "transaction.commit.attempt", state,
                                             "external_failure" => failure.fetch("message", "commit acknowledgement lost"))
              state.fetch("external_failures") << failure
              raise RaisedEffect, failure.fetch("message", "commit acknowledgement lost")
            end
            state.fetch("events") << event("commit", "transaction.commit", state)
            state["committed_writes"] += state.fetch("tx_writes")
            state["tx_writes"] = 0
          rescue RaisedEffect
            unless state.fetch("commit_unknown")
              state.fetch("store").replace(Common.deep_copy(state["snapshot"])) if state["snapshot"]
              state.fetch("events") << event("rollback", "transaction.rollback", state, "reason" => "body_failure")
              state["partial"] = true if step["classify_partial"] && prior_committed.positive?
            end
            state["tx_writes"] = 0
            state["tx_depth"] = 0
            state["snapshot"] = nil
            raise
          ensure
            state["tx_depth"] = 0
            state["tx_writes"] = 0
            state["snapshot"] = nil
          end
        end

        def perform_effect(step, state)
          effect_name = step.fetch("effect")
          effect = effects.fetch(effect_name)
          kind = effect.fetch("kind")
          target = effect.fetch("target", effect_name)
          response = Common.stringify_keys(effect.fetch("response", { "kind" => "success", "value" => nil }))
          async = effect["async"] == true
          label = label_for(kind, target)
          state.fetch("events") << event(EVENT_CLASS.fetch(kind), label, state,
                                        "effect" => effect_name,
                                        "async" => async,
                                        "response" => response.fetch("kind", "success"))
          state["attempted_writes"] += 1 if kind == "db_write"
          if response.fetch("kind", "success") == "failure"
            state.fetch("external_failures") << {
              "effect" => effect_name,
              "kind" => kind,
              "message" => response.fetch("message", "external failure"),
              "async" => async
            }
            raise RaisedEffect, response.fetch("message", "external failure")
          end

          if kind == "db_write"
            state["tx_writes"] += 1 if state["tx_depth"].to_i.positive?
            apply_store_delta(state, effect)
          elsif effect["store_delta"]
            apply_store_delta(state, effect)
          end
          value = if kind == "clock_read"
                    response.key?("value") ? response["value"] : @clock
                  else
                    response["value"]
                  end
          state["vars"][step["bind"].to_s] = value if step["bind"]
          state["vars"]["__last_effect__"] = value
          state["vars"]["__async_boundary__"] = true if async
          if effect["unsupported_after_async"]
            raise Unsupported.new("async.#{effect_name}", "continuation after an async enqueue is outside the modeled boundary")
          end
        end

        def apply_store_delta(state, effect)
          delta = effect["store_delta"]
          return unless delta

          unless delta.is_a?(Hash)
            raise Unsupported.new("store_delta", "store_delta must be an object")
          end
          delta.each do |key, value|
            if value.is_a?(Integer) && state.fetch("store")[key].is_a?(Integer)
              state.fetch("store")[key] += value
            else
              state.fetch("store")[key] = Common.deep_copy(value)
            end
            state["committed_writes"] += 1 if state["tx_depth"].zero?
          end
        end

        def event(kind, label, state, extra = {})
          {
            "kind" => kind,
            "label" => label,
            "tx_depth" => state.fetch("tx_depth"),
            "store" => Common.deep_copy(state.fetch("store"))
          }.merge(Common.stringify_keys(extra))
        end

        def label_for(kind, target)
          case kind
          when "db_read" then "db.read:#{target}"
          when "db_write" then "db.execute:#{target}"
          when "http_get" then "http.get:#{target}"
          when "clock_read" then "clock.read"
          when "enqueue_job" then "job.enqueue:#{target}"
          else "effect:#{kind}:#{target}"
          end
        end

        def classify(state)
          if state["commit_unknown"]
            "unknown"
          elsif state.fetch("partial")
            "partially_committed"
          elsif state.fetch("events").any? { |row| row["kind"] == "rollback" }
            "rolled_back"
          elsif state.fetch("status") == "raised" && state.fetch("committed_writes").positive?
            "partially_committed"
          else
            "committed"
          end
        end

        def unsupported_boundaries
          program.fetch("boundaries", []) + [
            "Handler responses for database/HTTP/clock/queue are caller-supplied; no DBMS, HTTP client, wall clock, or job runner is modeled.",
            "Async enqueue records only the enqueue event; continuation execution is outside the modeled boundary.",
            "Transaction commit acknowledgements are abstract success/failure/lost-ack outcomes, not DBMS internals."
          ]
        end

        def assumptions
          {
            "bounded_safety" => {
              "max_steps" => max_steps,
              "claim" => "All executed prefixes up to max_steps are checked."
            },
            "liveness_fairness" => {
              "status" => "not_claimed",
              "note" => "No liveness or scheduler fairness property is claimed by this IR."
            },
            "memory" => "single logical thread; database/HTTP/clock/queue interactions are handler callbacks"
          }
        end

        def check_frame_preservation(result)
          bad = result.fetch("frame_checks").reject { |row| row.fetch("caller_frame_preserved") }
          {
            "name" => "pure_call_frame_preservation",
            "status" => bad.empty? ? "passed" : "failed",
            "violations" => bad
          }
        end

        def check_effect_order(result, expected)
          labels = result.fetch("events").select { |row| !row["kind"].to_s.start_with?("commit_attempt") }.map { |row| row["label"] }
          differences = expected.each_with_index.filter_map do |label, index|
            next if labels[index] == label

            { "index" => index, "expected" => label, "observed" => labels[index] }
          end
          if labels.length != expected.length
            differences << { "index" => [labels.length, expected.length].min, "expected_length" => expected.length,
                             "observed_length" => labels.length }
          end
          {
            "name" => "effect_order",
            "status" => differences.empty? ? "passed" : "failed",
            "expected" => expected,
            "observed" => labels,
            "differences" => differences
          }
        end

        def check_transaction_safety(result)
          violations = result.fetch("events").each_with_index.filter_map do |row, index|
            next unless row["kind"] == "write"
            next if row["tx_depth"].to_i.positive?

            { "index" => index, "label" => row["label"], "reason" => "write outside transaction" }
          end
          {
            "name" => "transaction_safety",
            "status" => violations.empty? ? "passed" : "failed",
            "violations" => violations
          }
        end

        def check_classification(result)
          classification = result.fetch("classification")
          valid = %w[committed rolled_back partially_committed unknown].include?(classification)
          detail =
            case classification
            when "unknown"
              "commit acknowledgement was lost; the transaction is not reported committed"
            when "partially_committed"
              "an autocommit prefix was published before a failure"
            when "rolled_back"
              "the transaction body failed and the snapshot was restored"
            else
              "the transaction committed"
            end
          {
            "name" => "failure_classification",
            "status" => valid ? "passed" : "failed",
            "classification" => classification,
            "detail" => detail
          }
        end

        def check_refinement(result, abstract_trace)
          concrete = result.fetch("events").map { |row| row["label"] }
          if concrete == abstract_trace
            { "name" => "trace_refinement", "status" => "passed", "abstract" => abstract_trace, "concrete" => concrete }
          else
            index = (0...[concrete.length, abstract_trace.length].max).find do |position|
              concrete[position] != abstract_trace[position]
            end
            {
              "name" => "trace_refinement",
              "status" => "failed",
              "abstract" => abstract_trace,
              "concrete" => concrete,
              "first_mismatch" => {
                "index" => index,
                "expected" => abstract_trace[index],
                "observed" => concrete[index]
              }
            }
          end
        end

        def check_bounded(result)
          if result.fetch("status") == "out_of_fuel"
            {
              "name" => "bounded_execution",
              "status" => "unknown",
              "reason" => "step bound #{max_steps} exhausted; not a passing run"
            }
          else
            {
              "name" => "bounded_execution",
              "status" => "passed",
              "steps" => result.fetch("steps"),
              "max_steps" => max_steps
            }
          end
        end
      end

      # Convert an interpreter result to an ITF document. The `trace` variable
      # holds the sequence of effect labels; `lastAction` is the Quint-style
      # action label for the transition that produced the state.
      module TraceExport
        module_function

        def to_itf(result, source:)
          states = [{
            "trace" => [],
            "store" => {},
            "status" => "init",
            "phase" => "init"
          }]
          result.fetch("events").each_with_index do |event, index|
            states << {
              "trace" => result.fetch("events").first(index + 1).map { |row| row["label"] },
              "store" => event.fetch("store"),
              "status" => result.fetch("status"),
              "phase" => event.fetch("kind"),
              "lastAction" => event.fetch("label"),
              "step" => index + 1
            }
          end
          states << {
            "trace" => result.fetch("events").map { |row| row["label"] },
            "store" => result.fetch("store"),
            "status" => result.fetch("status"),
            "phase" => "final",
            "lastAction" => "done",
            "classification" => result.fetch("classification")
          }
          Common.itf_document(
            source: source,
            vars: %w[trace store status phase lastAction step classification],
            states: states,
            metadata: {
              "producer" => "rails_formal_ml50_effect_state",
              "claim" => "structural ITF only; not evidence of a Quint verification run"
            }
          )
        end
      end

      # Replay an ITF action sequence against an Effect/State program. This is
      # the bridge used for a Quint counterexample: the abstract action labels
      # are mapped through the model fixture to IR effect names, and the
      # resulting concrete trace is compared with the ITF trace.
      class ItfReplay
        attr_reader :document, :program

        def initialize(document, program, action_map: nil)
          @document = Common.validate_itf!(Common.stringify_keys(document))
          @program = Common.stringify_keys(program)
          @action_map = Common.stringify_keys(action_map || inferred_action_map)
          @effects = @program.fetch("effects", {})
        end

        def replay
          actions = Common.itf_actions(document)
          steps = actions.filter_map do |action|
            effect = @action_map[action]
            if effect.nil?
              if action.to_s.start_with?("done", "init", "stutter")
                next
              end
              return Common.status_report("unsupported", "reason" => "no IR effect mapping for ITF action #{action.inspect}",
                                          "action" => action)
            end
            { "op" => "perform", "effect" => effect }
          end
          program_with_steps = Common.deep_copy(program)
          program_with_steps["steps"] = steps
          interpreter = Interpreter.new(program_with_steps, max_steps: [steps.length + 5, 20].max)
          result = interpreter.run
          expected = actions.reject { |action| action.to_s.start_with?("done", "init", "stutter") }
          observed = result.fetch("events").map { |row| row["label"] }
          mapped_expected_labels = expected.filter_map do |action|
            effect_name = @action_map[action]
            next unless effect_name

            effect = @effects.fetch(effect_name, {})
            kind = effect["kind"]
            target = effect["target"] || effect_name
            case kind
            when "db_read" then "db.read:#{target}"
            when "db_write" then "db.execute:#{target}"
            when "http_get" then "http.get:#{target}"
            when "clock_read" then "clock.read"
            when "enqueue_job" then "job.enqueue:#{target}"
            else "effect:#{kind}:#{target}"
            end
          end
          document_trace = document.fetch("states").reverse.find { |state| state["trace"].is_a?(Array) }
          expected_labels = document_trace ? document_trace.fetch("trace") : mapped_expected_labels
          status = observed == expected_labels ? "passed" : "failed"
          {
            "status" => status,
            "criterion" => "ML50-IR-12-REPLAY",
            "actions" => actions,
            "expected_labels" => expected_labels,
            "mapped_action_labels" => mapped_expected_labels,
            "observed_labels" => observed,
            "result_status" => result.fetch("status"),
            "classification" => result.fetch("classification"),
            "result_status_after_replay" => status,
            "note" => "The ITF action mapping is explicit; unknown actions fail closed, and a recorded ITF trace is compared with the replayed concrete trace."
          }
        end

        private

        def inferred_action_map
          map = {}
          @program.fetch("effects", {}).each do |name, effect|
            kind = effect["kind"]
            target = effect["target"] || name
            map[label_for(kind, target)] = name
            map[name] = name
          end
          map
        end

        def label_for(kind, target)
          case kind
          when "db_read" then "db.read:#{target}"
          when "db_write" then "db.execute:#{target}"
          when "http_get" then "http.get:#{target}"
          when "clock_read" then "clock.read"
          when "enqueue_job" then "job.enqueue:#{target}"
          else "effect:#{kind}:#{target}"
          end
        end
      end

      # Optional Quint integration. Absence of the binary is `blocked_external`,
      # never a pass.
      class QuintRunner
        attr_reader :binary

        def initialize(binary: ENV["QUINT_BIN"] || "quint")
          @binary = binary
        end

        def available?
          out, _err, status = Open3.capture3(binary, "--version")
          status.success? && out.match?(/\d+\.\d+/)
        rescue StandardError
          false
        end

        def version
          return nil unless available?

          out, = Open3.capture3(binary, "--version")
          out.strip
        end

        def status(model_path: nil, max_steps: 8, timeout: 120)
          unless available?
            return Common.status_report("blocked_external",
                                        "reason" => "quint executable not found at #{binary.inspect}",
                                        "tool" => "quint")
          end
          unless model_path && File.file?(model_path)
            return Common.status_report("blocked_external", "reason" => "Quint model is missing", "tool" => "quint")
          end
          typecheck = Common.within_timeout(timeout) { run_capture("typecheck", model_path) }
          return typecheck if typecheck.is_a?(Hash) && typecheck["status"] == "timeout"

          verify = Common.within_timeout(timeout) do
            out, err, process = Open3.capture3(binary, "verify", model_path, "--max-steps=#{Integer(max_steps)}")
            output = "#{out}\n#{err}"
            {
              "status" => process.success? ? "passed" : "failed",
              "exit" => process.exitstatus,
              "output" => output.gsub(/\s+/, " ").strip[0, 1500]
            }
          end
          {
            "status" => verify.fetch("status") == "passed" && typecheck.fetch("status") == "passed" ? "passed" : "failed",
            "tool" => "quint",
            "version" => version,
            "model" => model_path,
            "model_sha256" => Common.file_sha256(model_path),
            "typecheck" => typecheck,
            "verify" => verify,
            "note" => "A real Quint invocation is required; this status is not inferred from fixtures."
          }
        end

        private

        def run_capture(*args)
          out, err, process = Open3.capture3(binary, *args)
          {
            "status" => process.success? ? "passed" : "failed",
            "exit" => process.exitstatus,
            "output" => "#{out}\n#{err}".gsub(/\s+/, " ").strip[0, 1500]
          }
        rescue StandardError => error
          { "status" => "failed", "reason" => error.message }
        end
      end
    end
  end
end
