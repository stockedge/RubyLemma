# frozen_string_literal: true

require "set"
require_relative "policy_expression"

module RailsFormal
  # #27 (27.R1-R5) Typed value representation (strictly distinguishing missing
  # vs nil/false/0/empty), canonical transition semantics, and independent
  # observation-replay oracle.
  module TransitionVerifier
    PE = PolicyExpression
    ENABLED_VALUES = %w[enabled disabled unknown].freeze
    OUTCOME_VALUES = %w[success business_rejection exception not_executed].freeze

    module_function

    def typed_value(present:, value: nil)
      return { "present" => false, "type" => "missing" } unless present

      type =
        if value.nil?
          "null"
        elsif value == true || value == false
          "bool"
        elsif value.is_a?(Integer)
          "int"
        elsif value.is_a?(String)
          "str"
        elsif value.is_a?(Set)
          if value.empty?
            "Set[empty]"
          elsif value.all? { |v| v.is_a?(Integer) }
            "Set[int]"
          elsif value.all? { |v| v.is_a?(String) }
            "Set[str]"
          elsif value.all? { |v| v == true || v == false }
            "Set[bool]"
          else
            "Set[unknown]"
          end
        else
          "unknown"
        end
      { "present" => true, "type" => type, "value" => value }
    end

    def typed_snapshot(snapshot, all_keys)
      all_keys.to_h do |key|
        if snapshot.key?(key)
          [key, typed_value(present: true, value: snapshot[key])]
        else
          [key, typed_value(present: false)]
        end
      end
    end

    def infer_outcome(observation)
      explicit = observation["outcome"]
      return explicit.to_s if OUTCOME_VALUES.include?(explicit.to_s)
      return "exception" if observation["exception"]
      return "business_rejection" if observation["rejection_reason"] && !observation["rejection_reason"].to_s.strip.empty?
      return "business_rejection" if %w[denied rejected forbidden].include?(observation["result"].to_s)
      return "not_executed" if observation["result"].nil? && observation["exception"].nil? && observation["enabledness"] == "disabled"

      "success"
    end

    def infer_enabledness(observation, outcome)
      explicit = observation["enabledness"]
      return explicit.to_s if ENABLED_VALUES.include?(explicit.to_s)

      case outcome
      when "success" then "enabled"
      when "business_rejection" then "disabled"
      else "unknown"
      end
    end

    def canonical_semantics_spec
      {
        "schema_version" => 1,
        "kind" => "canonical_transition_semantics",
        "guard_semantics" => "operation is enabled iff guard evaluates to true over complete typed pre-state; missing variables yield unknown, never false",
        "update_semantics" => "deterministic updates apply only when all observations have both before/after keys present; missing keys yield unknown_partial_observation",
        "frame_semantics" => "key is a frame iff present in both before and after across all observations with equal value (missing != nil)",
        "outcome_separation" => "selected_operation, enabledness (enabled/disabled/unknown), outcome (success/business_rejection/exception/not_executed), and rejection_reason are tracked independently",
        "inclusion_direction" => "synthesized_guard(s) => test_guard(s) over complete boolean pre-states; non-vacuity requires exists s. synthesized_guard(s)"
      }
    end

    # 27.R2: Diagnose snapshot type conflicts and contradictory observations.
    def diagnose_observations(observations, all_keys)
      diagnostics = []
      types_by_key = Hash.new { |h, k| h[k] = Set.new }
      observations.each do |obs|
        %w[typed_snapshot_before typed_snapshot_after].each do |field|
          obs.fetch(field).each do |key, entry|
            next unless entry["present"]
            next if %w[null Set[empty]].include?(entry["type"])

            types_by_key[key] << entry["type"]
          end
        end
      end
      types_by_key.each do |key, types|
        if types.size > 1
          diagnostics << { "kind" => "type_conflict", "variable" => key, "types" => types.to_a.sort,
                           "reason" => "variable #{key} observed with conflicting types: #{types.to_a.sort.join(', ')}" }
        end
      end

      # Detect contradictory enabledness for the same operation in the exact same complete pre-state
      by_op_and_pre = Hash.new { |h, k| h[k] = Set.new }
      observations.each do |obs|
        pre = obs.fetch("snapshot_before")
        next unless all_keys.all? { |k| pre.key?(k) }

        op = obs.fetch("operation")
        en = obs.fetch("enabledness")
        by_op_and_pre[[op, pre]] << en if %w[enabled disabled].include?(en)
        Array(obs["enabled_operations"]).each { |eop| by_op_and_pre[[eop.to_s, pre]] << "enabled" }
        Array(obs["disabled_operations"]).each { |dop| by_op_and_pre[[dop.to_s, pre]] << "disabled" }
      end
      by_op_and_pre.each do |(op, pre), statuses|
        if statuses.include?("enabled") && statuses.include?("disabled")
          diagnostics << { "kind" => "contradictory_enabledness", "operation" => op, "pre_state" => pre,
                           "reason" => "operation #{op} is both enabled and disabled in identical pre-state #{pre.inspect}" }
        end
      end

      diagnostics
    end

    # 27.R3: Independent oracle replaying observations against synthesized model.
    def verify_observation_replay(model, ir)
      operations = model.fetch("operations")
      mismatches = []
      unknowns = []
      checked = 0

      ir.fetch("observations").each do |obs|
        op = obs.fetch("operation")
        definition = operations[op]
        unless definition
          unknowns << { "id" => obs["id"], "operation" => op, "reason" => "operation not in model" }
          next
        end
        guard = definition.fetch("guard")
        if guard.fetch("status") != "synthesized"
          unknowns << { "id" => obs["id"], "operation" => op, "reason" => "guard not synthesized (#{guard['status']})" }
          next
        end

        before = obs.fetch("snapshot_before")
        eval_res = evaluate_guard(guard.fetch("expression"), before)
        if eval_res["status"] != "evaluated"
          unknowns << { "id" => obs["id"], "operation" => op, "reason" => eval_res["reason"] }
          next
        end

        checked += 1
        expected_enabled = obs.fetch("enabledness")
        if expected_enabled == "enabled" && eval_res["value"] != true
          mismatches << { "id" => obs["id"], "operation" => op, "reason" => "enabled observation rejected by synthesized guard" }
        elsif expected_enabled == "disabled" && eval_res["value"] != false
          mismatches << { "id" => obs["id"], "operation" => op, "reason" => "disabled observation accepted by synthesized guard" }
        end
      end

      status =
        if !mismatches.empty?
          "inconsistent"
        elsif !unknowns.empty?
          "unknown"
        else
          "consistent"
        end
      { "status" => status, "checked" => checked, "mismatches" => mismatches, "unknowns" => unknowns }
    end

    def evaluate_guard(expression, before)
      node = PE.parse(expression)
      needed = PE.variables(node)
      missing = needed.reject { |var| before.key?(var) }
      unless missing.empty?
        return { "status" => "missing_variable", "missing_variables" => missing,
                 "reason" => "cannot evaluate guard: missing pre-state variable(s) #{missing.join(', ')}" }
      end
      nulls = needed.select { |var| before[var].nil? }
      unless nulls.empty?
        return { "status" => "unsupported_null", "null_variables" => nulls,
                 "reason" => "cannot evaluate boolean/quint guard on nil variable(s) #{nulls.join(', ')}" }
      end

      literals = before.slice(*needed).transform_values do |value|
        if value.is_a?(Set)
          "Set(#{value.map { |el| PE.to_quint(PE::Literal.new(el)) }.join(', ')})"
        else
          PE.to_quint(PE::Literal.new(value))
        end
      end
      val = PE.evaluate_row(node, literals)
      { "status" => "evaluated", "value" => val }
    rescue PE::EvaluationError, ArgumentError => e
      { "status" => "guard_evaluation_error", "reason" => "#{e.class}: #{e.message}" }
    end
  end
end
