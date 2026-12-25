# frozen_string_literal: true

require "digest"
require "json"
require_relative "contain_true_nil_rules"
require_relative "contain_false_falsey_rules"

module RailsFormal
  module ContainTrueFalseyRules
    module_function

    WITNESSES = [[true, false], [false, true], [true, nil], [nil, true]].freeze

    def falsey_matcher?(member)
      ContainFalseFalseyRules.falsey_matcher?(member)
    end

    def true_literal?(member)
      ContainTrueNilRules.true_literal?(member)
    end

    def falsey_value?(item)
      item == false || item.nil?
    end

    def constraint(name, polarity, expected_value)
      return unless polarity == "to" && %w[contain_exactly match_array].include?(name)
      return unless expected_value.is_a?(Array) && expected_value.size == 2

      literals = expected_value.count { |member| true_literal?(member) }
      matchers = expected_value.count { |member| falsey_matcher?(member) }
      return unless literals == 1 && matchers == 1

      "contain_true_falsey"
    end

    def serialized_completely?(observed)
      ContainTrueNilRules.serialized_completely?(observed)
    end

    def unresolved?(observed)
      ContainTrueNilRules.unresolved?(observed)
    end

    def accepts?(observed)
      serialized_completely?(observed) && observed.size == 2 &&
        observed.count { |item| item == true } == 1 &&
        observed.count { |item| falsey_value?(item) } == 1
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
          row["parity"] == "contain_true_falsey" && serialized_completely?(row["observed"]) &&
          row["polarity"] == "to" && accepts?(row["observed"])
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      constraints = rows.group_by { |row| row["input"] }.map do |input, group|
        observed = group.map { |row| row["observed"] }.uniq
        return result.merge("status" => "contradictory_expectations", "contradiction_subset" => group) if observed.size > 1
        return result.merge("status" => "unsupported_input") unless accepts?(observed.first)

        { "input" => input, "parity" => "contain_true_falsey", "observed" => observed.first }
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

    def lean_list(values)
      ContainTrueNilRules.lean_list(values)
    end

    def lean_source(artifact)
      constraints = artifact.fetch("constraints")
      names = constraints.first.fetch("input").each_index.map { |i| "x#{i}" }
      params = names.map { |name| "(#{name} : Int)" }.join(" ")
      body = "false"
      constraints.reverse_each do |row|
        tests = names.zip(row["input"]).map { |name, value| "(#{name} == (#{value}))" }
        body = "if #{tests.join(' && ')} then containTrueFalsey y else #{body}"
      end
      lines = [
        "inductive LiteralOrTrueNil where",
        "  | int : Int → LiteralOrTrueNil",
        "  | tru : LiteralOrTrueNil",
        "  | fls : LiteralOrTrueNil",
        "  | nilv : LiteralOrTrueNil",
        "  deriving DecidableEq, Repr",
        "open LiteralOrTrueNil",
        "def isTrue : LiteralOrTrueNil → Bool",
        "  | tru => true",
        "  | int _ => false",
        "  | fls => false",
        "  | nilv => false",
        "def isFalsey : LiteralOrTrueNil → Bool",
        "  | fls => true",
        "  | nilv => true",
        "  | tru => false",
        "  | int _ => false",
        "def containTrueFalsey : List LiteralOrTrueNil → Bool",
        "  | [a, b] => (isTrue a && isFalsey b) || (isTrue b && isFalsey a)",
        "  | _ => false",
        "def accepts_output #{params} (y : List LiteralOrTrueNil) : Bool := #{body}"
      ]
      constraints.each_with_index do |row, index|
        lines << "theorem constraint_#{index} : containTrueFalsey #{lean_list(row['observed'])} = true := by decide"
        lines << "theorem both_true_#{index} : containTrueFalsey [tru, tru] = false := by decide"
        lines << "theorem both_false_#{index} : containTrueFalsey [fls, fls] = false := by decide"
        lines << "theorem both_nil_#{index} : containTrueFalsey [nilv, nilv] = false := by decide"
        lines << "theorem zero_other_#{index} : containTrueFalsey [tru, int 0] = false := by decide"
        lines << "theorem extra_#{index} : containTrueFalsey [tru, fls, int 1] = false := by decide"
        lines << "theorem short_#{index} : containTrueFalsey [tru] = false := by decide"
        lines << "theorem reversed_nil_#{index} : containTrueFalsey [nilv, tru] = true := by decide"
        lines << "#print axioms constraint_#{index}"
      end
      artifact.fetch("candidates").each_with_index do |candidate, i|
        outputs = candidate.fetch("outputs")
        constraints.each_with_index do |_row, k|
          lines << "theorem contain_true_falsey_#{i}_#{k} : containTrueFalsey #{lean_list(outputs[k])} = true := by decide"
          lines << "#print axioms contain_true_falsey_#{i}_#{k}"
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
