# frozen_string_literal: true

require "digest"
require "json"

module RailsFormal
  module ContainFalseFalseyRules
    module_function

    WITNESSES = [[false, false], [false, nil], [nil, false]].freeze

    def falsey_matcher?(member)
      member.is_a?(Hash) && member["type"] == "matcher" && member.dig("constraint", "name") == "be_falsey"
    end

    def false_literal?(member)
      member == false
    end

    def falsey_value?(item)
      item == false || item.nil?
    end

    def constraint(name, polarity, expected_value)
      return unless polarity == "to" && %w[contain_exactly match_array].include?(name)
      return unless expected_value.is_a?(Array) && expected_value.size == 2

      literals = expected_value.count { |member| false_literal?(member) }
      matchers = expected_value.count { |member| falsey_matcher?(member) }
      return unless literals == 1 && matchers == 1

      "contain_false_falsey"
    end

    def serialized_completely?(observed)
      observed.is_a?(Array) && observed.all? { |item| item.nil? || item == false || item.is_a?(Integer) }
    end

    def unresolved?(observed)
      observed.is_a?(Array) && observed.any? do |item|
        item.is_a?(Hash) && (item.key?("unsupported_type") || item.key?("exception"))
      end
    end

    def accepts?(observed)
      serialized_completely?(observed) && observed.size == 2 &&
        observed.all? { |item| falsey_value?(item) } && observed.any? { |item| item == false }
    end

    def witnesses(row)
      observed = row["observed"]
      first = accepts?(observed) ? observed : WITNESSES.first
      [first] + WITNESSES.reject { |witness| witness == first }
    end

    def synthesize(rows, domain, target)
      result = { "schema_version" => 1, "kind" => "rails_formal_spec_candidate_set",
                 "domain" => domain, "target" => target, "training_examples_checked" => [],
                 "candidates" => [], "normative_approved" => false, "search_scope" => "recorded_inputs_only" }
      return result.merge("status" => "missing_example") if rows.empty?

      arity = Array(rows.first["input"]).size
      valid = arity.positive? && rows.all? do |row|
        input = row["input"]
        input.is_a?(Array) && input.size == arity && input.all?(Integer) &&
          row["parity"] == "contain_false_falsey" && serialized_completely?(row["observed"]) &&
          row["polarity"] == "to" && accepts?(row["observed"])
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      constraints = rows.group_by { |row| row["input"] }.map do |input, group|
        observed = group.map { |row| row["observed"] }.uniq
        return result.merge("status" => "contradictory_expectations", "contradiction_subset" => group) if observed.size > 1
        return result.merge("status" => "unsupported_input") unless accepts?(observed.first)

        { "input" => input, "parity" => "contain_false_falsey", "observed" => observed.first }
      end
      witness_rows = constraints.map { |row| witnesses(row).uniq }
      output_sets = witness_rows.all? { |row| row.size > 1 } ? witness_rows.transpose : [witness_rows.map(&:first)]
      candidates = output_sets.map do |outputs|
        id = Digest::SHA256.hexdigest(JSON.generate([target, domain, constraints, outputs]))
        { "candidate_id" => id, "outputs" => outputs, "evidence_ids" => rows.map { |row| row["evidence_id"] },
          "normative_approved" => false }
      end
      result.merge("status" => "candidates_generated", "constraints" => constraints, "candidates" => candidates,
                   "surviving_candidate_ids" => candidates.map { |c| c["candidate_id"] })
    end

    def applicable?(artifact, input)
      input.is_a?(Array) && artifact.fetch("constraints").any? { |row| row["input"] == input }
    end

    def evaluators(artifact)
      return [] unless artifact && artifact["status"] == "candidates_generated"

      inputs = artifact.fetch("constraints").map { |row| row["input"] }
      artifact.fetch("candidates").map do |candidate|
        table = inputs.zip(candidate.fetch("outputs")).to_h
        { "id" => candidate["candidate_id"], "evidence_ids" => candidate["evidence_ids"], "eval" => ->(input) { table.fetch(input) } }
      end
    end

    def distinguish(artifact)
      a, b = evaluators(artifact)
      return { "status" => "no_candidates_to_distinguish" } unless b

      row = artifact.fetch("constraints").find { |item| witnesses(item).uniq.size > 1 }
      return { "status" => "no_candidates_to_distinguish" } unless row

      input = row.fetch("input")
      { "status" => "distinguishing_input_found", "distinguishing_input" => input,
        "candidate_a_id" => a["id"], "candidate_b_id" => b["id"],
        "output_a" => a["eval"].call(input), "output_b" => b["eval"].call(input) }
    end

    def replay_inputs(_artifact, _random, _trials)
      []
    end

    def holds?(_constraint_row, observed)
      accepts?(observed)
    end

    def lean_member(value)
      return "falseyNil" if value.nil?
      return "falseyFalse" if value == false

      "(int #{value})"
    end

    def lean_list(values)
      "[#{values.map { |value| lean_member(value) }.join(', ')}]"
    end

    def lean_source(artifact)
      constraints = artifact.fetch("constraints")
      names = constraints.first.fetch("input").each_index.map { |i| "x#{i}" }
      params = names.map { |name| "(#{name} : Int)" }.join(" ")
      body = "false"
      constraints.reverse_each do |row|
        tests = names.zip(row["input"]).map { |name, value| "(#{name} == (#{value}))" }
        body = "if #{tests.join(' && ')} then containFalseFalsey y else #{body}"
      end
      lines = [
        "inductive LiteralOrFalsey where",
        "  | int : Int → LiteralOrFalsey",
        "  | falseyFalse : LiteralOrFalsey",
        "  | falseyNil : LiteralOrFalsey",
        "  deriving DecidableEq, Repr",
        "open LiteralOrFalsey",
        "def isFalsey : LiteralOrFalsey → Bool",
        "  | int _ => false",
        "  | falseyFalse => true",
        "  | falseyNil => true",
        "def isFalse : LiteralOrFalsey → Bool",
        "  | falseyFalse => true",
        "  | int _ => false",
        "  | falseyNil => false",
        "def containFalseFalsey : List LiteralOrFalsey → Bool",
        "  | [a, b] => (isFalse a && isFalsey b) || (isFalse b && isFalsey a)",
        "  | _ => false",
        "def accepts_output #{params} (y : List LiteralOrFalsey) : Bool := #{body}"
      ]
      constraints.each_with_index do |row, index|
        lines << "theorem constraint_#{index} : containFalseFalsey #{lean_list(row['observed'])} = true := by decide"
        lines << "theorem both_nil_#{index} : containFalseFalsey [falseyNil, falseyNil] = false := by decide"
        lines << "theorem zero_other_#{index} : containFalseFalsey [falseyFalse, int 0] = false := by decide"
        lines << "theorem extra_#{index} : containFalseFalsey [falseyFalse, falseyNil, falseyFalse] = false := by decide"
        lines << "theorem short_#{index} : containFalseFalsey [falseyFalse] = false := by decide"
        lines << "theorem reversed_nil_#{index} : containFalseFalsey [falseyNil, falseyFalse] = true := by decide"
        lines << "#print axioms constraint_#{index}"
      end
      artifact.fetch("candidates").each_with_index do |candidate, i|
        outputs = candidate.fetch("outputs")
        constraints.each_with_index do |_row, k|
          lines << "theorem contain_false_falsey_#{i}_#{k} : containFalseFalsey #{lean_list(outputs[k])} = true := by decide"
          lines << "#print axioms contain_false_falsey_#{i}_#{k}"
        end
      end
      if artifact["candidates"].size > 1
        found = distinguish(artifact)
        lines << "theorem candidates_differ : #{lean_list(found['output_a'])} ≠ #{lean_list(found['output_b'])} := by decide"
        lines << "#print axioms candidates_differ"
      end
      lines.join("\n") + "\n"
    end
  end
end
