# frozen_string_literal: true

require "digest"
require "json"
require_relative "contain_nil_falsey_rules"

module RailsFormal
  module ContainBeNilFalseyRules
    module_function

    WITNESSES = ContainNilFalseyRules::WITNESSES

    def nil_matcher?(member)
      member.is_a?(Hash) && member["type"] == "matcher" && member.dig("constraint", "name") == "be_nil"
    end

    def constraint(name, polarity, expected_value)
      return unless polarity == "to" && %w[contain_exactly match_array].include?(name)
      return unless expected_value.is_a?(Array) && expected_value.size == 2

      nils = expected_value.count { |member| nil_matcher?(member) }
      matchers = expected_value.count { |member| ContainNilFalseyRules.falsey_matcher?(member) }
      return unless nils == 1 && matchers == 1

      "contain_be_nil_falsey"
    end

    def serialized_completely?(observed)
      ContainNilFalseyRules.serialized_completely?(observed)
    end

    def unresolved?(observed)
      ContainNilFalseyRules.unresolved?(observed)
    end

    def accepts?(observed)
      ContainNilFalseyRules.accepts?(observed)
    end

    def witnesses(row)
      ContainNilFalseyRules.witnesses(row)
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
          row["parity"] == "contain_be_nil_falsey" && serialized_completely?(row["observed"]) &&
          row["polarity"] == "to" && accepts?(row["observed"])
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      constraints = rows.group_by { |row| row["input"] }.map do |input, group|
        observed = group.map { |row| row["observed"] }.uniq
        return result.merge("status" => "contradictory_expectations", "contradiction_subset" => group) if observed.size > 1
        return result.merge("status" => "unsupported_input") unless accepts?(observed.first)

        { "input" => input, "parity" => "contain_be_nil_falsey", "observed" => observed.first }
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
      ContainNilFalseyRules.applicable?(artifact, input)
    end

    def evaluators(artifact)
      ContainNilFalseyRules.evaluators(artifact)
    end

    def distinguish(artifact)
      ContainNilFalseyRules.distinguish(artifact)
    end

    def replay_inputs(_artifact, _random, _trials)
      []
    end

    def holds?(_constraint_row, observed)
      accepts?(observed)
    end

    def lean_list(values)
      ContainNilFalseyRules.lean_list(values)
    end

    def lean_source(artifact)
      constraints = artifact.fetch("constraints")
      names = constraints.first.fetch("input").each_index.map { |i| "x#{i}" }
      params = names.map { |name| "(#{name} : Int)" }.join(" ")
      body = "false"
      constraints.reverse_each do |row|
        tests = names.zip(row["input"]).map { |name, value| "(#{name} == (#{value}))" }
        body = "if #{tests.join(' && ')} then containBeNilFalsey y else #{body}"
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
        "def isNil : LiteralOrFalsey → Bool",
        "  | falseyNil => true",
        "  | int _ => false",
        "  | falseyFalse => false",
        "def containBeNilFalsey : List LiteralOrFalsey → Bool",
        "  | [a, b] => (isNil a && isFalsey b) || (isNil b && isFalsey a)",
        "  | _ => false",
        "def accepts_output #{params} (y : List LiteralOrFalsey) : Bool := #{body}"
      ]
      constraints.each_with_index do |row, index|
        lines << "theorem constraint_#{index} : containBeNilFalsey #{lean_list(row['observed'])} = true := by decide"
        lines << "theorem both_false_#{index} : containBeNilFalsey [falseyFalse, falseyFalse] = false := by decide"
        lines << "theorem zero_other_#{index} : containBeNilFalsey [falseyNil, int 0] = false := by decide"
        lines << "theorem extra_#{index} : containBeNilFalsey [falseyNil, falseyFalse, falseyNil] = false := by decide"
        lines << "theorem short_#{index} : containBeNilFalsey [falseyNil] = false := by decide"
        lines << "theorem reversed_false_#{index} : containBeNilFalsey [falseyFalse, falseyNil] = true := by decide"
        lines << "#print axioms constraint_#{index}"
      end
      artifact.fetch("candidates").each_with_index do |candidate, i|
        outputs = candidate.fetch("outputs")
        constraints.each_with_index do |_row, k|
          lines << "theorem contain_be_nil_falsey_#{i}_#{k} : containBeNilFalsey #{lean_list(outputs[k])} = true := by decide"
          lines << "#print axioms contain_be_nil_falsey_#{i}_#{k}"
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
