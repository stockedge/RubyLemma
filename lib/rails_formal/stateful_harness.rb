# frozen_string_literal: true

require "digest"
require "json"
require "timeout"

module RailsFormal
  # Stateful property/model-based testing over a common operation contract.
  # The adapter is the implementation under test; the model is an independently
  # written abstraction. A trace is only `agree` when every deterministic step's
  # projected state and result status match. Shrinking re-executes every
  # candidate sequence, requires the same failure signature on the final replay,
  # and carries an explicit well-founded measure, visited set, and budget.
  module StatefulHarness
    class InvalidSequence < ArgumentError; end
    class InvalidAdapter < ArgumentError; end
    class InvalidOperationContract < ArgumentError; end

    Step = Struct.new(:index, :action, :implementation, :model, :status, :detail,
                      :implementation_status, :model_status, :implementation_result,
                      :model_result, :enabled, keyword_init: true)

    RESULT_STATUSES = %w[ok rejected error].freeze
    SHRINK_BUDGET = 500
    IDENTITY_PROJECTION = ->(state) { state }

    module_function

    # Accepts a plain actions array, `{"actions": [...]}`, `{"trace":{"actions":[...]}}`,
    # or an ITF-style trace whose states carry an `action` object.
    def load_sequence(path)
      document = JSON.parse(File.read(path, encoding: "utf-8"))
      sequence = if document.is_a?(Array)
        document
      elsif document.is_a?(Hash) && document["trace"].is_a?(Hash) && document.dig("trace", "actions").is_a?(Array)
        document.dig("trace", "actions")
      elsif document.is_a?(Hash) && document["actions"].is_a?(Array)
        document["actions"]
      elsif document.is_a?(Hash) && document["states"].is_a?(Array)
        document["states"].filter_map { |state| state["action"] if state.is_a?(Hash) && state["action"].is_a?(Hash) }
      end
      raise InvalidSequence, "sequence file has no actions array" unless sequence.is_a?(Array) && !sequence.empty?
      sequence.each_with_index do |action, index|
        raise InvalidSequence, "action #{index} must be an object" unless action.is_a?(Hash)
        raise InvalidSequence, "action #{index} needs a type" unless action["type"].is_a?(String) && !action["type"].empty?
      end
      sequence
    end

    # Adapters and models implement `reset` and `apply(action)`.
    # `apply` may return a plain state (treated as `{"status":"ok","state":...}`)
    # or a result envelope:
    #   {"status" => "ok"|"rejected"|"error", "state" => ..., "result" => ...}
    # `status: rejected` is a normal operation outcome, not an error.
    def run(sequence, adapter:, model:, projection: nil, operations: nil, seed: nil, enforce_domain: false,
            implementation_sha256: nil, model_sha256: nil, require_live_rails_replay: false)
      validate_component!(adapter, "adapter")
      validate_component!(model, "model")
      raise InvalidSequence, "sequence must be a nonempty array" unless sequence.is_a?(Array) && !sequence.empty?
      validate_operations!(operations) if operations
      validate_runtime_provenance_contract!(adapter, require_live_rails_replay)

      projection ||= IDENTITY_PROJECTION
      reset = reset_components(adapter, model)
      unless reset.fetch("status") == "ok"
        return report_base({ "status" => "error", "steps" => [], "reset" => reset, "error" => reset["error"],
                             "initial_state" => nil, "model_initial_state" => nil,
                             "operation_contract_sha256" => contract_digest(operations),
                             "projection_sha256" => projection_sha256(projection),
                             "allowed_results" => operations ? operations.transform_values { |definition| Array(definition["allowed_results"] || RESULT_STATUSES) } : nil,
                             "enabledness" => [],
                             "runtime_replay" => runtime_replay_evidence(adapter, require_live_rails_replay) },
                           seed: seed, implementation_sha256: implementation_sha256, model_sha256: model_sha256,
                           implementation: adapter, model: model)
      end

      if enforce_domain && operations && !valid_trace?(sequence, operations, reset["model_state"])
        return { "status" => "invalid_domain", "reset" => reset, "failure_signature" => nil }
      end
      steps = []
      remaining = []
      previous_state = reset["adapter_state"]
      sequence.each_with_index do |action, index|
        implementation_result = invoke(adapter, action)
        if implementation_result.fetch("status") == "error"
          steps << build_step(index, action, implementation_result, nil, "error", "adapter", operations, projection, previous_state)
          remaining = sequence[(index + 1)..] || []
          break
        end

        model_result = invoke(model, action)
        if model_result.fetch("status") == "error"
          steps << build_step(index, action, implementation_result, model_result, "error", "model", operations, projection, previous_state)
          remaining = sequence[(index + 1)..] || []
          break
        end

        steps << build_step(index, action, implementation_result, model_result, nil, nil, operations, projection, previous_state)
        previous_state = deep_copy(implementation_result["state"])
      end

      status = overall_status(steps)
      report_base({
        "status" => status,
        "steps" => steps.map { |step| serialize_step(step) },
        "step_count" => steps.length,
        "remaining_actions" => remaining,
        "abnormal_termination" => steps.any? { |step| step.status == "error" } || !remaining.empty?,
        "nondeterministic_steps" => steps.select { |step| step.status == "nondeterministic" }.map(&:index),
        "rejected_steps" => steps.select { |step| step.implementation_status == "rejected" }.map(&:index),
        "failure_signature" => failure_signature(steps),
        "reset" => reset,
        "initial_state" => reset["adapter_state"],
        "model_initial_state" => reset["model_state"],
        "operation_contract_sha256" => contract_digest(operations),
        "projection_sha256" => projection_sha256(projection),
        "allowed_results" => operations ? operations.transform_values { |definition| Array(definition["allowed_results"] || RESULT_STATUSES) } : nil,
        "enabledness" => steps.map { |step| { "index" => step.index, "type" => step.action["type"], "enabled" => step.enabled } },
        "runtime_replay" => runtime_replay_evidence(adapter, require_live_rails_replay)
      }, seed: seed, implementation_sha256: implementation_sha256, model_sha256: model_sha256,
         implementation: adapter, model: model)
    end

    def validate_component!(component, name)
      %i[reset apply].each do |method|
        raise InvalidAdapter, "#{name} must respond to #{method}" unless component.respond_to?(method)
      end
    end

    def validate_runtime_provenance_contract!(adapter, required)
      return unless required

      unless adapter.respond_to?(:runtime_provenance)
        raise InvalidAdapter, "live Rails replay requires adapter.runtime_provenance"
      end
    end

    def runtime_replay_evidence(adapter, required)
      return nil unless required || adapter.respond_to?(:runtime_provenance)

      raw = adapter.respond_to?(:runtime_provenance) ? adapter.runtime_provenance : nil
      if required
        valid = raw.is_a?(Hash) && raw["live_rails"] == true && raw["provenance"] == "live_rails_sqlite"
        raise InvalidAdapter, "live Rails replay requires runtime_provenance with live_rails=true and provenance=live_rails_sqlite" unless valid
      end
      {
        "required" => !!required,
        "verified" => !required || (raw.is_a?(Hash) && raw["live_rails"] == true && raw["provenance"] == "live_rails_sqlite"),
        "provenance" => sanitize(raw)
      }
    rescue InvalidAdapter
      raise
    rescue StandardError => error
      raise InvalidAdapter, "runtime provenance failed: #{error.class}: #{error.message}" if required

      { "required" => false, "verified" => false, "provenance" => nil, "error" => "#{error.class}: #{error.message}" }
    end

    def validate_operations!(operations)
      raise InvalidOperationContract, "operations must be a nonempty object" unless operations.is_a?(Hash) && !operations.empty?

      operations.each do |name, definition|
        raise InvalidOperationContract, "operation #{name} must be an object" unless definition.is_a?(Hash)
        if definition.key?("to_action") || definition.key?("from_action")
          unless %w[to_action from_action].all? { |key| definition[key].respond_to?(:call) }
            raise InvalidOperationContract, "operation #{name} requires both action conversions"
          end
        end
        if definition.key?("enabled") && !definition["enabled"].respond_to?(:call)
          raise InvalidOperationContract, "operation #{name} enabled must be callable"
        end
        if definition.key?("transition") && !definition["transition"].respond_to?(:call)
          raise InvalidOperationContract, "operation #{name} transition must be callable"
        end
        if definition.key?("nondeterministic") && ![true, false].include?(definition["nondeterministic"])
          raise InvalidOperationContract, "operation #{name} nondeterministic must be boolean"
        end
        if definition.key?("result_fields")
          fields = definition["result_fields"]
          unless fields.is_a?(Array) && !fields.empty? && fields.uniq == fields &&
                 fields.all? { |field| field.is_a?(String) && !field.strip.empty? }
            raise InvalidOperationContract, "operation #{name} needs distinct nonempty result field names"
          end
        end
        if definition.key?("allowed_results")
          allowed = definition["allowed_results"]
          unless allowed.is_a?(Array) && !allowed.empty? && allowed.all? { |status| RESULT_STATUSES.include?(status) }
            raise InvalidOperationContract, "operation #{name} allowed_results must list ok/rejected/error"
          end
        end
        arguments = definition.fetch("arguments", {})
        raise InvalidOperationContract, "operation #{name} arguments must be an object" unless arguments.is_a?(Hash)
        arguments.each do |argument_name, argument|
          raise InvalidOperationContract, "operation #{name} argument #{argument_name} must be an object" unless argument.is_a?(Hash)
          type = argument["type"]
          unless %w[integer bool enum].include?(type)
            raise InvalidOperationContract, "operation #{name} argument #{argument_name} has unknown type #{type.inspect}"
          end
          if type == "integer"
            minimum = argument.fetch("min", 0)
            maximum = argument.fetch("max", 0)
            unless minimum.is_a?(Integer) && maximum.is_a?(Integer) && minimum <= maximum
              raise InvalidOperationContract, "operation #{name} argument #{argument_name} needs integer min <= max"
            end
          end
          next unless type == "enum"
          unless argument["values"].is_a?(Array) && !argument["values"].empty?
            raise InvalidOperationContract, "operation #{name} argument #{argument_name} enum needs values"
          end
        end
      end
    end

    def reset_components(adapter, model)
      adapter.reset
      model.reset
      {
        "status" => "ok",
        "adapter" => "reset",
        "model" => "reset",
        "adapter_state" => sanitize(component_state(adapter)),
        "model_state" => sanitize(component_state(model))
      }
    rescue StandardError => error
      { "status" => "error", "error" => "#{error.class}: #{error.message}", "error_class" => error.class.name }
    end

    def component_state(component)
      component.respond_to?(:state) ? component.state : nil
    end

    def invoke(component, action)
      raw = component.apply(deep_copy(action))
      normalize_result(raw)
    rescue StandardError => error
      frames = Array(error.backtrace_locations).take_while do |frame|
        frame.path != __FILE__ || frame.base_label != "invoke"
      end
      sites = frames.map { |frame| [frame.path, frame.lineno, frame.label] }
      { "status" => "error", "error" => "#{error.class}: #{error.message}", "error_class" => error.class.name,
        "error_origin" => sites.empty? ? nil : Digest::SHA256.hexdigest(JSON.generate(sites)) }
    end

    def normalize_result(raw)
      if raw.is_a?(Hash) && RESULT_STATUSES.include?(raw["status"]) && (raw.key?("state") || raw.key?("result"))
        {
          "status" => raw["status"],
          "state" => raw["state"],
          "result" => raw["result"],
          "explicit_result" => raw.key?("result"),
          "nondeterministic" => raw["nondeterministic"] == true
        }
      else
        { "status" => "ok", "state" => raw, "result" => raw, "nondeterministic" => false }
      end
    end

    def deep_copy(value)
      Marshal.load(Marshal.dump(value))
    rescue TypeError
      JSON.parse(JSON.generate(value))
    end

    def operation_for(action, operations)
      operations && operations[action["type"]]
    end

    def results_agree?(implementation, model, fields)
      left = implementation["result"]
      right = model["result"]
      if fields
        return false unless implementation["explicit_result"] && model["explicit_result"] &&
                            left.is_a?(Hash) && right.is_a?(Hash)

        return fields.all? { |key| left.key?(key) && right.key?(key) && left[key].eql?(right[key]) }
      end
      # Bare state responses are already compared through the state projection.
      return true unless implementation["explicit_result"] || model["explicit_result"]

      implementation["explicit_result"] && model["explicit_result"] && left.eql?(right)
    end

    def build_step(index, action, implementation_result, model_result, forced_status, stage, operations, projection, previous_state = nil)
      definition = operation_for(action, operations)
      nondeterministic = action["nondeterministic"] == true || definition&.fetch("nondeterministic", false)
      enabled = enabled_for(action, implementation_result, definition, previous_state)
      if forced_status
        return Step.new(index: index, action: action, implementation: deep_copy(implementation_result["state"]),
                        model: model_result && deep_copy(model_result["state"]), status: forced_status,
                        implementation_status: implementation_result["status"],
                        model_status: model_result && model_result["status"],
                        implementation_result: deep_copy(implementation_result["result"]),
                        model_result: model_result && deep_copy(model_result["result"]),
                        enabled: enabled,
                        detail: { "stage" => stage, "error" => (implementation_result["error"] || model_result&.fetch("error")),
                                  "error_class" => (implementation_result["error_class"] || model_result&.fetch("error_class")),
                                  "error_origin" => (implementation_result["error_origin"] || model_result&.fetch("error_origin")) })
      end

      left = deep_copy(implementation_result["state"])
      right = deep_copy(model_result["state"])
      left_projection = projection.call(left)
      right_projection = projection.call(right)
      allowed = definition&.fetch("allowed_results", RESULT_STATUSES) || RESULT_STATUSES
      statuses_agree = implementation_result["status"] == model_result["status"] && allowed.include?(implementation_result["status"])
      states_agree = left_projection.eql?(right_projection)
      results_agree = results_agree?(implementation_result, model_result, definition&.[]("result_fields"))
      agrees = statuses_agree && states_agree && results_agree
      if nondeterministic && !agrees
        status = "nondeterministic"
      else
        status = agrees ? "agree" : "disagree"
      end
      detail = if status == "disagree" || status == "nondeterministic"
        # Paths are part of the stable failure identity: a shrink candidate may
        # not swap one invalid state/result field for another while keeping only
        # the coarse disagree category.
        { "implementation" => sanitize(left_projection), "model" => sanitize(right_projection),
          "states_agree" => states_agree, "results_agree" => !!results_agree, "statuses_agree" => statuses_agree,
          "implementation_status" => implementation_result["status"], "model_status" => model_result["status"],
          "state_difference_paths" => difference_paths(left_projection, right_projection),
          "result_difference_paths" => result_difference_paths(implementation_result, model_result, definition) }
      end
      Step.new(index: index, action: action, implementation: left, model: right, status: status, detail: detail,
               implementation_status: implementation_result["status"], model_status: model_result["status"],
               implementation_result: deep_copy(implementation_result["result"]),
               model_result: deep_copy(model_result["result"]),
               enabled: enabled)
    end

    def result_difference_paths(implementation_result, model_result, definition)
      fields = definition&.[]("result_fields")
      left = implementation_result["result"]
      right = model_result["result"]
      if fields
        return fields.sort.filter_map do |field|
          path = "/#{field.to_s.gsub('~', '~0').gsub('/', '~1')}"
          path unless left.is_a?(Hash) && right.is_a?(Hash) &&
                      left.key?(field) && right.key?(field) && left[field].eql?(right[field])
        end
      end
      return [] unless implementation_result["explicit_result"] || model_result["explicit_result"]

      difference_paths(left, right)
    end

    # Canonical JSON-pointer-like field paths where two values differ. Keeping
    # these paths in the stable signature prevents shrinking from replacing one
    # violated property/state with an unrelated one.
    def difference_paths(left, right, prefix = "", memo = [])
      if left.is_a?(Hash) && right.is_a?(Hash)
        left_keys = left.keys.to_h { |key| [key.to_s, key] }
        right_keys = right.keys.to_h { |key| [key.to_s, key] }
        (left_keys.keys | right_keys.keys).sort.each do |key|
          path = "#{prefix}/#{key.gsub('~', '~0').gsub('/', '~1')}"
          if left_keys.key?(key) && right_keys.key?(key)
            difference_paths(left[left_keys.fetch(key)], right[right_keys.fetch(key)], path, memo)
          else
            memo << path
          end
        end
      elsif left.is_a?(Array) && right.is_a?(Array)
        [left.length, right.length].max.times do |index|
          path = "#{prefix}/#{index}"
          if index < left.length && index < right.length
            difference_paths(left[index], right[index], path, memo)
          else
            memo << path
          end
        end
      elsif !left.eql?(right)
        memo << (prefix.empty? ? "$" : prefix)
      end
      memo
    end

    def enabled_for(action, implementation_result, definition, previous_state = nil)
      return nil unless definition&.key?("enabled")

      state = previous_state.nil? ? implementation_result["state"] : previous_state
      action = generator_action(action, definition)
      definition.fetch("enabled").arity == 1 ? definition.fetch("enabled").call(state) : definition.fetch("enabled").call(state, action)
    rescue StandardError
      false
    end

    def overall_status(steps)
      return "error" if steps.any? { |step| step.status == "error" }
      return "disagree" if steps.any? { |step| step.status == "disagree" }
      return "nondeterministic" if steps.any? { |step| step.status == "nondeterministic" }

      "agree"
    end

    def report_base(fields, seed:, implementation_sha256:, model_sha256:, implementation:, model:)
      {
        "schema_version" => 2,
        "kind" => "rails_formal_stateful_run",
        "seed" => seed,
        "implementation_sha256" => implementation_sha256 || component_sha256(implementation),
        "model_sha256" => model_sha256 || component_sha256(model),
        "limitations" => [
          "Agreement holds for the supplied finite sequence only.",
          "The model and adapter are separate programs; neither is proved equivalent to the other.",
          "A step error is not a disagreement; it is an incomplete or failing execution.",
          "Nondeterministic operations are reported separately and do not produce an agreement claim."
        ]
      }.merge(fields)
    end

    def serialize_step(step)
      {
        "index" => step.index,
        "action" => step.action,
        "status" => step.status,
        "implementation" => sanitize(step.implementation),
        "model" => sanitize(step.model),
        "implementation_status" => step.implementation_status,
        "model_status" => step.model_status,
        "implementation_result" => sanitize(step.implementation_result),
        "model_result" => sanitize(step.model_result),
        "enabled" => step.enabled,
        "detail" => step.detail
      }
    end

    def sanitize(value)
      JSON.parse(JSON.generate(value))
    rescue JSON::GeneratorError, TypeError
      value.class.name
    end

    def failure_signature(steps)
      first = steps.find { |step| %w[disagree error nondeterministic].include?(step.status) }
      return nil unless first

      signature = {
        "index" => first.index,
        "status" => first.status,
        "action_type" => first.action["type"],
        "implementation_status" => first.implementation_status,
        "model_status" => first.model_status
      }
      signature["error_class"] = first.detail["error_class"] if first.detail && first.detail["error_class"]
      signature["detail"] = first.detail if first.detail
      if first.status == "disagree" || first.status == "nondeterministic"
        signature["differences"] = %w[states_agree results_agree statuses_agree].select { |key| first.detail[key] == false }
        signature["state_difference_paths"] = first.detail["state_difference_paths"] if first.detail&.key?("state_difference_paths")
        signature["result_difference_paths"] = first.detail["result_difference_paths"] if first.detail&.key?("result_difference_paths")
      end
      signature
    end

    # Signature used for shrinking: it must not depend on the action index,
    # otherwise removing a prefix of the trace would never be accepted.
    def replay_observations(report)
      sanitize(report.slice("initial_state", "model_initial_state", "steps", "remaining_actions"))
    end

    def repeated_run_status(sequence, report, repeat)
      return "non_reproducible" unless report.eql?(repeat)
      return report.fetch("status") unless report.fetch("status") == "agree"
      return "incomplete" unless report.dig("reset", "status") == "ok" && !report["timed_out"] &&
                                 !sequence.empty? && report["remaining_actions"] == [] &&
                                 report.fetch("steps").map { |step| step.fetch("action") }.eql?(sequence) &&
                                 report.fetch("steps").all? { |step| step["status"] == "agree" }

      "agree"
    end

    def stable_signature(step_or_report)
      signature = if step_or_report.is_a?(Step)
        failure_signature([step_or_report])
      else
        step_or_report["failure_signature"]
      end
      return nil unless signature.is_a?(Hash)

      if signature["status"] == "error"
        return nil unless signature.dig("detail", "error_origin")

        return signature.except("index")
      end
      signature.except("index", "detail")
    end

    # Stateful PBT sequence generation from the same operation contract.
    # Each operation definition may provide `arguments` (name => generator hash
    # with type/min/max/values), `enabled` (callable over projected state), and
    # `transition` (callable over state and arguments). Generation stops early
    # when no enabled operation exists and records why.
    def generate_sequence(operations:, seed:, length:, initial_state: {})
      validate_operations!(operations)
      raise InvalidOperationContract, "length must be a nonnegative integer" unless length.is_a?(Integer) && length >= 0

      random = Random.new(seed)
      state = deep_copy(initial_state)
      actions = []
      length.times do
        chosen = nil
        operations.to_a.shuffle(random: random).each do |name, definition|
          8.times do
            arguments = generate_arguments(definition.fetch("arguments", {}), random)
            action = { "type" => name }.merge(arguments.transform_keys(&:to_s))
            enabled = if definition.key?("enabled")
              definition.fetch("enabled").arity == 1 ? definition.fetch("enabled").call(state) : definition.fetch("enabled").call(state, action)
            else
              true
            end
            if enabled == true
              chosen = [definition, action]
              break
            end
          end
          break if chosen
        end
        chosen, exhausted = exhaustive_choice(operations, state) unless chosen
        if chosen.nil?
          return { "seed" => seed, "actions" => actions, "state" => sanitize(state),
                   "stopped" => exhausted ? "no_enabled_operation" : "sampling_limit", "limit" => length,
                   "operation_contract_sha256" => operations_sha256(operations) }
        end
        actions << chosen[1]
        definition = chosen[0]
        state = definition.fetch("transition").call(state, chosen[1]) if definition.key?("transition")
      end
      { "seed" => seed, "actions" => actions, "state" => sanitize(state), "stopped" => "length_limit",
        "limit" => length, "operation_contract_sha256" => operations_sha256(operations) }
    end

    def exhaustive_choice(operations, state, limit: 4096)
      exhausted = true
      operations.each do |name, definition|
        arguments = definition.fetch("arguments", {})
        domains = arguments.values.map do |arg|
          case arg.fetch("type")
          when "integer" then (arg.fetch("min", 0)..arg.fetch("max", 0))
          when "bool" then [false, true]
          when "enum" then arg.fetch("values")
          end
        end
        size = domains.reduce(1) { |n, domain| n * domain.size }
        if size > limit
          exhausted = false
          next
        end
        limit -= size
        names = arguments.keys.map(&:to_s)
        [nil].product(*domains.map(&:to_a)) do |_, *values|
          action = { "type" => name }.merge(names.zip(values).to_h)
          guard = definition["enabled"]
          next if guard && (guard.arity == 1 ? guard.call(state) : guard.call(state, action)) != true

          return [[definition, action], false]
        end
      end
      [nil, exhausted]
    end

    def generate_arguments(arguments, random)
      arguments.to_h do |name, argument|
        type = argument.fetch("type")
        value = case type
        when "integer" then random.rand(argument.fetch("min", 0)..argument.fetch("max", 0))
        when "bool" then random.rand(2).zero?
        when "enum" then argument.fetch("values").sample(random: random)
        else raise InvalidOperationContract, "unknown operation argument type #{type}"
        end
        [name.to_sym, value]
      end
    end

    def generator_action(action, definition)
      return action unless definition.key?("from_action")

      assertions = action.slice(*definition.fetch("integer_expectations", []))
      return nil unless assertions.values.all?(Integer)

      input = action.except(*assertions.keys)
      decoded = definition.fetch("from_action").call(deep_copy(input))
      return nil unless decoded.is_a?(Hash) && decoded["type"] == action["type"]
      return nil unless definition.fetch("to_action").call(deep_copy(decoded)).eql?(input)

      decoded
    rescue KeyError, TypeError, ArgumentError
      nil
    end

    # Rebuild the generator state from scratch when a prefix or argument changes.
    def valid_trace?(sequence, operations, initial_state)
      state = deep_copy(initial_state || {})
      sequence.all? do |raw|
        next false unless valid_action_value?(raw, operations)

        definition = operations.fetch(raw.fetch("type"))
        action = generator_action(raw, definition)
        if (enabled = definition["enabled"])
          allowed = enabled.arity == 1 ? enabled.call(state) : enabled.call(state, action)
          next false unless allowed == true
        end
        state = definition["transition"].call(state, action) if definition.key?("transition")
        true
      end
    rescue KeyError, TypeError, ArgumentError
      false
    end

    def valid_action_value?(action, operations)
      return true unless operations
      return false unless action.is_a?(Hash) && action["type"].is_a?(String)

      definition = operation_for(action, operations)
      return false unless definition

      action = generator_action(action, definition)
      return false unless action

      arguments = definition.fetch("arguments", {})
      return false unless action.keys.all?(String) && action.keys.sort == (["type"] + arguments.keys.map(&:to_s)).sort

      action.all? do |key, value|
        next true if key == "type"

        argument = arguments[key] || arguments[key.to_sym]
        next false unless argument

        case argument.fetch("type")
        when "integer"
          value.is_a?(Integer) && value.between?(argument.fetch("min", 0), argument.fetch("max", 0))
        when "bool"
          value == true || value == false
        when "enum"
          argument.fetch("values").any? { |member| member.eql?(value) }
        else
          false
        end
      end
    end

    def canonical_json_value(value)
      case value
      when Hash
        value.keys.map(&:to_s).sort.each_with_object({}) do |key, memo|
          original = value.key?(key) ? key : value.keys.find { |candidate| candidate.to_s == key }
          memo[key] = canonical_json_value(value[original])
        end
      when Array
        value.map { |entry| canonical_json_value(entry) }
      else
        value
      end
    end

    def callable_sha256(callable)
      return nil unless callable

      location = callable.respond_to?(:source_location) ? callable.source_location : nil
      iseq = if defined?(RubyVM::InstructionSequence) && callable.respond_to?(:to_proc)
        RubyVM::InstructionSequence.of(callable.to_proc)
      end
      Digest::SHA256.hexdigest([location, iseq&.to_a].inspect)
    rescue StandardError
      "unknown"
    end


    def contract_digest(operations)
      operations ? operations_sha256(operations) : Digest::SHA256.hexdigest("no-operation-contract")
    end

    def operations_sha256(operations)
      material = operations.to_h do |name, definition|
        [name.to_s, {
          "arguments" => canonical_json_value(definition.fetch("arguments", {})),
          "enabled" => callable_sha256(definition["enabled"]),
          "transition" => callable_sha256(definition["transition"]),
          "to_action" => callable_sha256(definition["to_action"]),
          "from_action" => callable_sha256(definition["from_action"]),
          "integer_expectations" => definition.fetch("integer_expectations", []),
          "result_fields" => definition["result_fields"],
          "nondeterministic" => definition["nondeterministic"] == true,
          "allowed_results" => Array(definition["allowed_results"] || RESULT_STATUSES)
        }]
      end
      Digest::SHA256.hexdigest(JSON.generate(material.sort.to_h))
    end

    def projection_sha256(projection)
      projection ? callable_sha256(projection) : Digest::SHA256.hexdigest("identity")
    end

    def integer_measure(value)
      value >= 0 ? 2 * value : -2 * value - 1
    end

    def action_measure(action, operations)
      definition = operation_for(action, operations)
      return 0 unless definition

      action = generator_action(action, definition)
      return 0 unless action

      definition.fetch("arguments", {}).sum do |name, argument|
        value = action.key?(name.to_s) ? action[name.to_s] : action[name.to_sym]
        case argument.fetch("type")
        when "integer"
          value.is_a?(Integer) ? integer_measure(value) : 0
        when "bool"
          value == true ? 1 : 0
        when "enum"
          index = Array(argument["values"]).index(value)
          index || 0
        else
          0
        end
      end
    end

    def sequence_measure(sequence, operations)
      [sequence.length, sequence.sum { |action| action_measure(action, operations) }]
    end

    def measure_less?(left, right)
      (left <=> right) == -1
    end

    def sequence_key(sequence)
      JSON.generate(sequence)
    end

    def replay_sequence(sequence, adapter:, model:, projection:, operations:, seed:,
                        implementation_sha256:, model_sha256:, timeout_seconds:,
                        require_live_rails_replay: false)
      if timeout_seconds
        Timeout.timeout(timeout_seconds) do
          run(sequence, adapter: adapter, model: model, projection: projection, operations: operations, enforce_domain: true,
              seed: seed, implementation_sha256: implementation_sha256, model_sha256: model_sha256,
              require_live_rails_replay: require_live_rails_replay)
        end
      else
        run(sequence, adapter: adapter, model: model, projection: projection, operations: operations, enforce_domain: true,
            seed: seed, implementation_sha256: implementation_sha256, model_sha256: model_sha256,
            require_live_rails_replay: require_live_rails_replay)
      end
    rescue Timeout::Error => error
      {
        "status" => "timeout", "timed_out" => true,
        "error" => "#{error.class}: replay exceeded #{timeout_seconds} seconds",
        "failure_signature" => nil,
        "reset" => { "status" => "timeout" },
        "operation_contract_sha256" => contract_digest(operations),
        "projection_sha256" => projection_sha256(projection)
      }
    end

    def shrink_exploration_report(budget:, executed:, visited_inputs:, original_length:, requested_phases:,
                                  timeout_seconds:, termination:, exhausted:, additional_unexplored: [])
      missing_phases = %i[actions values] - requested_phases
      unexplored = [
        "action sequences longer than the supplied #{original_length} action(s)",
        "action sequences or input values outside the operation contract domain",
        "candidate sequences and value reductions not proposed by the deterministic shrinking order",
        "all traces other than the supplied trace and evaluated candidates; no exhaustive state-space search was run"
      ]
      unexplored << "unrequested shrink phase(s): #{missing_phases.join(', ')}" unless missing_phases.empty?
      unexplored << "candidate executions after the budget of #{budget} was exhausted" unless exhausted
      unexplored << "candidate replays exceeding timeout_seconds=#{timeout_seconds}" if timeout_seconds
      unexplored.concat(Array(additional_unexplored))
      {
        "search_bounds" => {
          "candidate_executions" => budget,
          "max_sequence_length" => original_length,
          "phases" => requested_phases.map(&:to_s),
          "timeout_seconds" => timeout_seconds
        },
        "executed_candidates" => executed,
        "visited_inputs" => visited_inputs,
        "termination" => termination,
        "exhausted_within_defined_search" => exhausted,
        "unexplored" => unexplored,
        "claims" => {
          "local_search_only" => true,
          "exhaustive_state_space" => false,
          "proof_of_all_states" => false
        }
      }
    end

    def shrink_incomplete(sequence, original, original_signature, final_signature, reason, budget, kwargs,
                          runtime_replay: nil, phases: %i[actions values])
      {
        "schema_version" => 2,
        "kind" => "rails_formal_stateful_shrink",
        "status" => "incomplete",
        "reproduced" => false,
        "reason" => reason,
        "original_step_count" => sequence.length,
        "retained_step_count" => sequence.length,
        "sequence" => sequence,
        "original_sequence" => sequence,
        "failure_signature" => original_signature,
        "original_failure_signature" => original_signature,
        "final_failure_signature" => final_signature,
        "seed" => kwargs[:seed],
        "implementation_sha256" => original["implementation_sha256"] || kwargs[:implementation_sha256],
        "model_sha256" => original["model_sha256"] || kwargs[:model_sha256],
        "operation_contract_sha256" => original["operation_contract_sha256"] ||
          (kwargs[:operations] ? operations_sha256(kwargs[:operations]) : nil),
        "projection_sha256" => original["projection_sha256"] || projection_sha256(kwargs[:projection]),
        "attempts" => [],
        "value_attempts" => [],
        "accepted_length_reductions" => 0,
        "values_reduced" => 0,
        "budget" => { "candidate_executions" => budget, "executed" => 0, "exhausted" => false },
        "stop_reason" => reason,
        "measure" => { "scheme" => "lexicographic [length, sum(argument measures)]",
                       "initial" => sequence_measure(sequence, kwargs[:operations]),
                       "final" => sequence_measure(sequence, kwargs[:operations]),
                       "trace" => [], "strictly_decreasing" => true },
        "phases" => {
          "order" => phases.map(&:to_s),
          "actions" => phase_report_entry(phases.include?(:actions), "incomplete", [], 0, [sequence_measure(sequence, kwargs[:operations])]),
          "values" => phase_report_entry(phases.include?(:values), "incomplete", [], 0, [sequence_measure(sequence, kwargs[:operations])])
        },
        "runtime_replay" => runtime_replay,
        "exploration" => shrink_exploration_report(
          budget: budget, executed: 0, visited_inputs: 0, original_length: sequence.length,
          requested_phases: phases, timeout_seconds: kwargs[:timeout_seconds], termination: reason,
          exhausted: false, additional_unexplored: ["shrink did not run: #{reason}"]
        ),
        "visited_inputs" => 0,
        "minimality" => "not_claimed_incomplete",
        "replay" => original,
        "original" => original,
        "limitations" => [
          "The original run did not produce a stable, reproducible failure signature.",
          "No regression artifact may be derived from this diagnostic report."
        ]
      }
    end

    def phase_report_entry(selected, status, attempts, accepted, trace)
      {
        "status" => selected ? status : "not_requested",
        "executed" => selected ? attempts.length : 0,
        "accepted_reductions" => selected ? accepted : 0,
        "attempts" => selected ? attempts : [],
        "measure" => {
          "initial" => trace.first,
          "final" => trace.last,
          "trace" => trace,
          "strictly_decreasing" => trace.each_cons(2).all? { |left, right| measure_less?(right, left) }
        }
      }
    end

    def value_reduction_candidates(action, key, value, operations)
      if value.is_a?(Integer)
        candidates = [0, value / 2]
        candidates << value - 1 if value.positive?
        candidates << value + 1 if value.negative?
        return candidates.uniq.reject { |candidate| candidate == value }
      end

      definition = operation_for(action, operations)
      return [] unless definition

      arguments = definition.fetch("arguments", {})
      argument = arguments[key] || arguments[key.to_sym]
      return [] unless argument

      case argument.fetch("type")
      when "bool"
        value == true ? [false] : []
      when "enum"
        index = Array(argument["values"]).index(value)
        index ? Array(argument["values"]).each_with_index.filter_map { |member, i| member if i < index } : []
      else
        []
      end
    end

    # Delta-debug the action sequence (phase :actions) and input values (phase
    # :values) as separate, composable phases. Each phase only performs its own
    # edit axis; both share the same failure signature, domain, well-founded
    # measure, visited set, budget, and mandatory final replay gate. When both
    # phases are requested they alternate to a fixed point. A candidate is
    # adopted only after an unvisited smaller input replays with the same stable
    # signature. The final replay is mandatory: if the failure disappears,
    # changes, times out, or reset fails, the result is non_reproducible/incomplete,
    # never reduced.
    def shrink(sequence, adapter:, model:, projection: nil, operations: nil, seed: nil,
               implementation_sha256: nil, model_sha256: nil, budget: SHRINK_BUDGET,
               timeout_seconds: nil, phases: %i[actions values],
               require_live_rails_replay: false)
      validate_component!(adapter, "adapter")
      validate_component!(model, "model")
      raise InvalidSequence, "sequence must be a nonempty array" unless sequence.is_a?(Array) && !sequence.empty?
      validate_operations!(operations) if operations
      raise InvalidSequence, "budget must be a positive integer" unless budget.is_a?(Integer) && budget.positive?
      requested_phases = Array(phases).map(&:to_sym)
      unless !requested_phases.empty? && requested_phases.uniq == requested_phases &&
             (requested_phases - %i[actions values]).empty?
        raise InvalidSequence, "phases must be a nonempty unique subset of actions and values"
      end
      validate_runtime_provenance_contract!(adapter, require_live_rails_replay)
      projection ||= IDENTITY_PROJECTION

      kwargs = {
        adapter: adapter, model: model, projection: projection, operations: operations, seed: seed,
        implementation_sha256: implementation_sha256, model_sha256: model_sha256,
        timeout_seconds: timeout_seconds, require_live_rails_replay: require_live_rails_replay
      }
      original = replay_sequence(sequence, **kwargs)
      raise InvalidSequence, "sequence violates the operation contract" if original["status"] == "invalid_domain"
      original_signature = stable_signature(original)
      runtime_replay = runtime_replay_evidence(adapter, require_live_rails_replay)
      incomplete = lambda do |reason, final_signature = nil, sig = original_signature|
        shrink_incomplete(sequence, original, sig, final_signature, reason, budget, kwargs,
                          runtime_replay: runtime_replay, phases: requested_phases)
      end
      unless original.dig("reset", "status") == "ok"
        return incomplete.call("reset_failed")
      end
      raise InvalidSequence, "cannot shrink a passing sequence" if original.fetch("status") == "agree"
      if original["timed_out"]
        return incomplete.call("timeout_original")
      end
      if original.fetch("status") == "nondeterministic"
        return incomplete.call("nondeterministic_original", original_signature, original_signature)
      end
      if original_signature.nil?
        return incomplete.call("no_stable_failure_signature", nil, nil)
      end

      signature = original_signature
      accepted_observations = replay_observations(original)
      original_sequence = deep_copy(sequence)
      current = deep_copy(sequence)
      current_measure = sequence_measure(current, operations)
      initial_measure = current_measure
      measure_trace = [initial_measure]
      phase_measure_traces = { actions: [], values: [] }
      record_phase_measure = lambda do |phase|
        trace = phase_measure_traces.fetch(phase)
        trace << current_measure.dup if trace.empty? || trace.last != current_measure
      end
      visited = { sequence_key(current) => true }
      attempts = []
      value_attempts = []
      accepted_length = 0
      values_reduced = 0
      executed = 0
      budget_exhausted = false

      run_action_phase = lambda do
        changed_any = false
        granularity = 2
        loop do
          break if budget_exhausted

          chunk = (current.length.to_f / granularity).ceil
          reduced = false
          (0...current.length).step(chunk) do |start|
            candidate = current.each_with_index.filter_map do |action, index|
              action unless (start...[start + chunk, current.length].min).include?(index)
            end
            next if candidate.empty?

            candidate_measure = sequence_measure(candidate, operations)
            next unless measure_less?(candidate_measure, current_measure)

            key = sequence_key(candidate)
            next if visited[key]
            if executed >= budget
              budget_exhausted = true
              break
            end

            result = replay_sequence(candidate, **kwargs)
            executed += 1
            visited[key] = true
            attempts << { "phase" => "actions", "length" => candidate.length, "status" => result.fetch("status"),
                          "signature" => stable_signature(result), "measure" => candidate_measure }
            next unless stable_signature(result) == signature

            current = candidate
            accepted_observations = replay_observations(result)
            current_measure = candidate_measure
            measure_trace << current_measure
            record_phase_measure.call(:actions)
            accepted_length += 1
            changed_any = true
            granularity = [granularity - 1, 2].max
            reduced = true
            break
          end
          break if budget_exhausted
          next if reduced
          break if granularity >= current.length

          granularity = [granularity * 2, current.length].min
        end
        changed_any
      end

      run_value_phase = lambda do
        changed_any = false
        pass_changed = true
        while pass_changed && !budget_exhausted
          pass_changed = false
          index = 0
          while index < current.length && !budget_exhausted
            action = current[index]
            accepted_here = false
            action.each do |key, value|
              next if key == "type"

              value_reduction_candidates(action, key, value, operations).each do |candidate|
                next if candidate == value

                proposed = deep_copy(action).merge(key => candidate)
                next unless valid_action_value?(proposed, operations)

                candidate_sequence = deep_copy(current)
                candidate_sequence[index] = proposed
                candidate_measure = sequence_measure(candidate_sequence, operations)
                next unless measure_less?(candidate_measure, current_measure)

                key_value = sequence_key(candidate_sequence)
                next if visited[key_value]
                if executed >= budget
                  budget_exhausted = true
                  break
                end

                result = replay_sequence(candidate_sequence, **kwargs)
                executed += 1
                visited[key_value] = true
                value_attempts << { "phase" => "values", "index" => index, "key" => key, "value" => candidate,
                                    "status" => result.fetch("status"),
                                    "signature" => stable_signature(result), "measure" => candidate_measure }
                next unless stable_signature(result) == signature

                current = candidate_sequence
                accepted_observations = replay_observations(result)
                current_measure = candidate_measure
                measure_trace << current_measure
                record_phase_measure.call(:values)
                values_reduced += 1
                changed_any = true
                pass_changed = true
                accepted_here = true
                break
              end
              break if accepted_here || budget_exhausted
            end
            break if accepted_here || budget_exhausted
            index += 1
          end
        end
        changed_any
      end

      # A smaller argument can make an earlier prefix redundant. Alternate the
      # two phases to a fixed point, keeping one visited set and budget.
      loop do
        progress = false
        if requested_phases.include?(:actions)
          record_phase_measure.call(:actions)
          progress = run_action_phase.call || progress
          break if budget_exhausted
        end
        if requested_phases.include?(:values)
          record_phase_measure.call(:values)
          progress = run_value_phase.call || progress
          break if budget_exhausted
        end
        break unless progress
      end
      stop_reason = budget_exhausted ? "candidate_budget_exhausted" : "local_minimum"

      final = replay_sequence(current, **kwargs)
      final_signature = stable_signature(final)
      final["failure_signature"] = final_signature
      reset_ok = final.dig("reset", "status") == "ok"
      replay_matches = accepted_observations.eql?(replay_observations(final))
      reproduced = !final["timed_out"] && reset_ok && final_signature == signature && replay_matches
      status = if !reproduced
        "non_reproducible"
      elsif budget_exhausted
        "incomplete"
      else
        "reduced"
      end
      reason = if !reproduced
        if final["timed_out"]
          "timeout_on_final_replay"
        elsif !reset_ok
          "reset_failed_on_final_replay"
        elsif final_signature == signature && !replay_matches
          "final_replay_observation_mismatch"
        else
          "final_replay_signature_mismatch"
        end
      elsif budget_exhausted
        "shrink_budget_exhausted"
      else
        "local_minimum_reproduced"
      end
      phase_status = ->(phase, changed) { budget_exhausted ? "incomplete" : (changed ? "reduced" : "unchanged") }
      phase_reports = {
        "order" => requested_phases.map(&:to_s),
        "actions" => phase_report_entry(
          requested_phases.include?(:actions),
          phase_status.call(:actions, accepted_length.positive?),
          attempts, accepted_length,
          phase_measure_traces[:actions].empty? ? [initial_measure] : phase_measure_traces[:actions]
        ),
        "values" => phase_report_entry(
          requested_phases.include?(:values),
          phase_status.call(:values, values_reduced.positive?),
          value_attempts, values_reduced,
          phase_measure_traces[:values].empty? ? [initial_measure] : phase_measure_traces[:values]
        )
      }
      {
        "schema_version" => 2,
        "kind" => "rails_formal_stateful_shrink",
        "status" => status,
        "reproduced" => reproduced,
        "reason" => reason,
        "original_step_count" => original_sequence.length,
        "retained_step_count" => current.length,
        "sequence" => current,
        "original_sequence" => original_sequence,
        "failure_signature" => original_signature,
        "accepted_observations" => accepted_observations,
        "original_failure_signature" => original_signature,
        "final_failure_signature" => final_signature,
        "seed" => seed,
        "implementation_sha256" => final["implementation_sha256"],
        "model_sha256" => final["model_sha256"],
        "operation_contract_sha256" => final["operation_contract_sha256"],
        "projection_sha256" => final["projection_sha256"],
        "attempts" => attempts,
        "value_attempts" => value_attempts,
        "accepted_length_reductions" => accepted_length,
        "values_reduced" => values_reduced,
        "phases" => phase_reports,
        "runtime_replay" => runtime_replay,
        "budget" => { "candidate_executions" => budget, "executed" => executed, "exhausted" => budget_exhausted },
        "stop_reason" => stop_reason,
        "exploration" => shrink_exploration_report(
          budget: budget, executed: executed, visited_inputs: visited.length,
          original_length: original_sequence.length, requested_phases: requested_phases,
          timeout_seconds: timeout_seconds, termination: stop_reason, exhausted: !budget_exhausted,
          additional_unexplored: (reproduced ? [] : ["reduced trace was not accepted because final replay did not reproduce the original failure"])
        ),
        "measure" => {
          "scheme" => "lexicographic [length, sum(argument measures)]",
          "initial" => initial_measure,
          "final" => current_measure,
          "trace" => measure_trace,
          "strictly_decreasing" => measure_trace.each_cons(2).all? { |left, right| measure_less?(right, left) }
        },
        "visited_inputs" => visited.length,
        "minimality" => if status == "reduced"
          "1-minimal under contiguous deletion, value reduction within domain, measure order, and budget"
        elsif status == "incomplete"
          "budget exhausted; not known 1-minimal"
        else
          "not claimed; final replay did not reproduce the original signature"
        end,
        "replay" => final,
        "original" => original,
        "limitations" => [
          "The retained trace reproduces one observed failure; it is not a proof over all traces.",
          "The final replay must match the original failure signature for the result to be reduced.",
          "Action sequence and input value reductions are separate phases and only claim 1-minimality relative to those phases.",
          "Budget exhaustion is reported as incomplete, not as a global minimum."
        ]
      }
    end

    # Separate entry points for callers that want to minimize only one axis.
    def shrink_actions(sequence, **kwargs)
      shrink(sequence, **kwargs, phases: %i[actions])
    end

    def shrink_action_sequence(sequence, **kwargs)
      shrink_actions(sequence, **kwargs)
    end

    def shrink_values(sequence, **kwargs)
      shrink(sequence, **kwargs, phases: %i[values])
    end

    def shrink_input_values(sequence, **kwargs)
      shrink_values(sequence, **kwargs)
    end

    # A JSON regression asset: shrunk trace + original/final signature + seed +
    # implementation/model/contract/projection hashes + sequence digest. The
    # artifact is only produced from a reduced report whose final replay
    # reproduces the original failure signature.
    def valid_reduction?(record)
      measure = record["measure"]
      budget = record["budget"]
      sequence = record["sequence"]
      return false unless measure.is_a?(Hash) && budget.is_a?(Hash) && sequence.is_a?(Array) &&
                          !sequence.empty? && sequence.all? { |action| action.is_a?(Hash) && action["type"].is_a?(String) }
      return false unless record["stop_reason"] == "local_minimum" && budget["exhausted"] == false &&
                          budget["candidate_executions"].is_a?(Integer) && budget["candidate_executions"].positive? &&
                          budget["executed"].is_a?(Integer) && budget["executed"].between?(0, budget["candidate_executions"])

      trace = measure["trace"]
      return false unless measure["strictly_decreasing"] == true && trace.is_a?(Array) && !trace.empty? &&
                          trace.length <= budget["executed"] + 1 &&
                          trace.all? { |pair| pair.is_a?(Array) && pair.size == 2 && pair.all? { |v| v.is_a?(Integer) && v >= 0 } }

      measure["initial"].eql?(trace.first) && measure["final"].eql?(trace.last) &&
        trace.last.first == sequence.length && trace.each_cons(2).all? { |left, right| measure_less?(right, left) }
    end

    def regression_artifact(report)
      raise InvalidSequence, "regression asset requires a shrunk report" unless report.is_a?(Hash) && report["sequence"].is_a?(Array)
      unless report["status"] == "reduced" && report["reproduced"] == true
        raise InvalidSequence, "regression asset requires status=reduced and reproduced=true"
      end
      unless valid_reduction?(report) && report["original_sequence"].is_a?(Array) &&
             report["original_sequence"].length == report.dig("measure", "initial", 0)
        raise InvalidSequence, "regression asset requires a strictly decreasing shrink measure"
      end

      signature = report.fetch("failure_signature")
      final_signature = report["final_failure_signature"]
      unless signature.is_a?(Hash) && report["original_failure_signature"].eql?(signature) && final_signature.eql?(signature) &&
             report["original"].is_a?(Hash) && stable_signature(report["original"]).eql?(signature)
        raise InvalidSequence, "regression asset requires matching original and final failure signatures"
      end
      replay = report.fetch("replay")
      unless replay.dig("reset", "status") == "ok" && !replay["timed_out"] &&
             report["accepted_observations"].eql?(replay_observations(replay)) &&
             replay["seed"].eql?(report["seed"]) && report["seed"].is_a?(Integer) &&
             sanitize(replay.fetch("steps").map { |step| step.fetch("action") } + replay.fetch("remaining_actions")).eql?(sanitize(report["sequence"]))
        raise InvalidSequence, "regression asset requires identical accepted and replayed observations"
      end
      unless stable_signature(replay) == signature
        raise InvalidSequence, "regression asset replay does not reproduce the recorded signature"
      end
      %w[seed implementation_sha256 model_sha256 operation_contract_sha256 projection_sha256].each do |key|
        bound = report[key].eql?(replay[key]) && report[key].eql?(report["original"][key])
        bound &&= report[key].is_a?(String) && report[key].match?(/\A[0-9a-f]{64}\z/) unless key == "seed"
        raise InvalidSequence, "regression asset requires #{key}" unless bound
      end

      artifact = {
        "schema_version" => 2,
        "kind" => "rails_formal_stateful_regression",
        "sequence" => report.fetch("sequence"),
        "sequence_sha256" => Digest::SHA256.hexdigest(JSON.generate(report.fetch("sequence"))),
        "failure_signature" => signature,
        "original_failure_signature" => report.fetch("original_failure_signature"),
        "final_failure_signature" => final_signature,
        "expected_status" => replay.fetch("status"),
        "seed" => report.fetch("seed"),
        "implementation_sha256" => report.fetch("implementation_sha256"),
        "model_sha256" => report.fetch("model_sha256"),
        "operation_contract_sha256" => report.fetch("operation_contract_sha256"),
        "projection_sha256" => report.fetch("projection_sha256"),
        "reset" => { "required" => true, "status" => "ok" },
        "budget" => report["budget"],
        "stop_reason" => report["stop_reason"],
        "measure" => report["measure"],
        "replay" => replay,
        "limitations" => [
          "The asset reproduces one observed failure; it is not a proof over all traces.",
          "All hashes and the sequence digest are required so changed inputs or implementations invalidate the replay.",
          "The final replay must reproduce the original failure signature; a changed signature is rejected."
        ]
      }
      artifact["artifact_sha256"] = Digest::SHA256.hexdigest(JSON.generate(artifact))
      artifact
    end

    def write_regression_artifact(report, path)
      asset = regression_artifact(report)
      File.write(path, JSON.pretty_generate(asset) + "\n")
      path
    end

    # A diagnostic asset for an unreproduced or incomplete shrink. It is a
    # different kind so callers cannot mistake it for a valid regression.
    def diagnostic_artifact(report)
      raise InvalidSequence, "diagnostic asset requires a shrink report" unless report.is_a?(Hash) && report["sequence"].is_a?(Array)

      {
        "schema_version" => 1,
        "kind" => "rails_formal_stateful_diagnostic",
        "status" => report["status"] || "unknown",
        "reproduced" => false,
        "reason" => report["reason"],
        "sequence" => report.fetch("sequence"),
        "sequence_sha256" => Digest::SHA256.hexdigest(JSON.generate(report.fetch("sequence"))),
        "failure_signature" => report["failure_signature"],
        "original_failure_signature" => report["original_failure_signature"],
        "final_failure_signature" => report["final_failure_signature"],
        "seed" => report["seed"],
        "implementation_sha256" => report["implementation_sha256"],
        "model_sha256" => report["model_sha256"],
        "operation_contract_sha256" => report["operation_contract_sha256"],
        "projection_sha256" => report["projection_sha256"],
        "budget" => report["budget"],
        "stop_reason" => report["stop_reason"],
        "replay" => report["replay"],
        "limitations" => [
          "This is diagnostic evidence, not a valid regression counterexample.",
          "The final replay did not reproduce the original failure signature or the run was incomplete."
        ]
      }
    end

    def write_diagnostic_artifact(report, path)
      asset = diagnostic_artifact(report)
      File.write(path, JSON.pretty_generate(asset) + "\n")
      path
    end

    # Replay and validate a saved artifact. Modified sequences, changed hashes,
    # reset failures, timeouts, and signature changes are rejected.
    def verify_regression_artifact(artifact, adapter:, model:, projection: nil, operations: nil,
                                   implementation_sha256: nil, model_sha256: nil, timeout_seconds: nil,
                                   require_live_rails_replay: false)
      raise InvalidSequence, "artifact must be an object" unless artifact.is_a?(Hash)
      unless artifact["kind"] == "rails_formal_stateful_regression" && artifact["sequence"].is_a?(Array)
        raise InvalidSequence, "artifact is not a stateful regression"
      end
      projection ||= IDENTITY_PROJECTION

      expected_signature = artifact["failure_signature"]
      raise InvalidSequence, "artifact has no failure signature" if expected_signature.nil?
      sequence_digest = Digest::SHA256.hexdigest(JSON.generate(artifact.fetch("sequence")))
      mismatches = []
      mismatches << "sequence_sha256" unless artifact["sequence_sha256"] == sequence_digest
      digest = Digest::SHA256.hexdigest(JSON.generate(artifact.except("artifact_sha256")))
      mismatches << "artifact_sha256" unless artifact["artifact_sha256"] == digest
      replay = artifact["replay"].is_a?(Hash) ? artifact["replay"] : {}
      mismatches << "schema_version" unless artifact["schema_version"].eql?(2)
      mismatches << "seed" unless artifact["seed"].is_a?(Integer) && artifact["seed"].eql?(replay["seed"])
      mismatches << "reduction" unless valid_reduction?(artifact) &&
        artifact.dig("measure", "final").eql?(sequence_measure(artifact["sequence"], operations))
      mismatches << "reset" unless artifact["reset"] == { "required" => true, "status" => "ok" } &&
                                  replay["reset"].is_a?(Hash) && replay["reset"]["status"] == "ok" && !replay["timed_out"]
      mismatches << "expected_status" unless artifact["expected_status"] && artifact["expected_status"] == replay["status"]
      %w[original_failure_signature final_failure_signature].each do |key|
        mismatches << key unless artifact[key] == expected_signature
      end
      mismatches << "failure_signature" unless stable_signature(replay) == expected_signature
      checks = {
        "implementation_sha256" => implementation_sha256 || component_sha256(adapter),
        "model_sha256" => model_sha256 || component_sha256(model),
        "operation_contract_sha256" => contract_digest(operations),
        "projection_sha256" => projection_sha256(projection)
      }
      if operations.nil? && artifact["operation_contract_sha256"] != Digest::SHA256.hexdigest("no-operation-contract")
        mismatches << "operation_contract_sha256_unverified"
      end
      checks.each do |key, current|
        mismatches << key unless current.is_a?(String) && current.match?(/\A[0-9a-f]{64}\z/) &&
                                 artifact[key] == current && replay[key] == current
      end
      unless mismatches.empty?
        return { "status" => "hash_mismatch", "matched" => false, "mismatches" => mismatches.uniq,
                 "expected_signature" => expected_signature, "sequence_sha256" => sequence_digest }
      end

      report = replay_sequence(
        artifact.fetch("sequence"), adapter: adapter, model: model, projection: projection,
        operations: operations, seed: artifact["seed"], implementation_sha256: artifact["implementation_sha256"],
        model_sha256: artifact["model_sha256"], timeout_seconds: timeout_seconds,
        require_live_rails_replay: require_live_rails_replay
      )
      actual_signature = stable_signature(report)
      if report["timed_out"]
        return { "status" => "timeout", "matched" => false, "expected_signature" => expected_signature,
                 "actual_signature" => actual_signature, "report" => report }
      end
      unless report.dig("reset", "status") == "ok"
        return { "status" => "reset_failed", "matched" => false, "expected_signature" => expected_signature,
                 "actual_signature" => actual_signature, "report" => report }
      end
      matched = actual_signature == expected_signature && report.fetch("status") != "agree" &&
                replay_observations(report).eql?(replay_observations(replay))
      status_matches = artifact["expected_status"].nil? || report["status"] == artifact["expected_status"]
      matched &&= status_matches
      {
        "status" => matched ? "reproduced" : "non_reproducible",
        "matched" => matched,
        "expected_signature" => expected_signature,
        "actual_signature" => actual_signature,
        "expected_status" => artifact["expected_status"],
        "actual_status" => report["status"],
        "status_matched" => status_matches,
        "sequence_sha256" => sequence_digest,
        "report" => report
      }
    end

    def component_sha256(component)
      method = component.method(:apply)
      iseq = defined?(RubyVM::InstructionSequence) ? RubyVM::InstructionSequence.of(method) : nil
      material = if iseq
        iseq.to_a.inspect
      else
        location = method.source_location
        location ? "#{location[0]}:#{location[1]}" : component.class.name
      end
      Digest::SHA256.hexdigest(material)
    rescue StandardError
      "unknown"
    end
  end
end
