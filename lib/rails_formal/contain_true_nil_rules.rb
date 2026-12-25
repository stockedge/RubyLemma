# frozen_string_literal: true

require "digest"
require "json"
require_relative "contain_be_nil_falsey_rules"
require_relative "contain_false_falsey_rules"

module RailsFormal
  module ContainTrueNilRules
    module_function

    WITNESSES = [[true, nil], [nil, true]].freeze

    def nil_matcher?(member)
      ContainBeNilFalseyRules.nil_matcher?(member)
    end

    def true_literal?(member)
      member == true
    end

    def constraint(name, polarity, expected_value)
      return unless polarity == "to" && %w[contain_exactly match_array].include?(name)
      return unless expected_value.is_a?(Array) && expected_value.size == 2

      literals = expected_value.count { |member| true_literal?(member) }
      matchers = expected_value.count { |member| nil_matcher?(member) }
      return unless literals == 1 && matchers == 1

      "contain_true_nil"
    end

    def serialized_completely?(observed)
      observed.is_a?(Array) && observed.all? { |item| item.nil? || item == true || item == false || item.is_a?(Integer) }
    end

    def unresolved?(observed)
      ContainFalseFalseyRules.unresolved?(observed)
    end

    def accepts?(observed)
      serialized_completely?(observed) && observed.size == 2 &&
        observed.count { |item| item == true } == 1 &&
        observed.count(&:nil?) == 1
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
          row["parity"] == "contain_true_nil" && serialized_completely?(row["observed"]) &&
          row["polarity"] == "to" && accepts?(row["observed"])
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      constraints = rows.group_by { |row| row["input"] }.map do |input, group|
        observed = group.map { |row| row["observed"] }.uniq
        return result.merge("status" => "contradictory_expectations", "contradiction_subset" => group) if observed.size > 1
        return result.merge("status" => "unsupported_input") unless accepts?(observed.first)

        { "input" => input, "parity" => "contain_true_nil", "observed" => observed.first }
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
      return "nilv" if value.nil?
      return "fls" if value == false
      return "tru" if value == true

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
        body = "if #{tests.join(' && ')} then containTrueNil y else #{body}"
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
        "def isNil : LiteralOrTrueNil → Bool",
        "  | nilv => true",
        "  | int _ => false",
        "  | tru => false",
        "  | fls => false",
        "def containTrueNil : List LiteralOrTrueNil → Bool",
        "  | [a, b] => (isTrue a && isNil b) || (isNil a && isTrue b)",
        "  | _ => false",
        "def accepts_output #{params} (y : List LiteralOrTrueNil) : Bool := #{body}"
      ]
      constraints.each_with_index do |row, index|
        lines << "theorem constraint_#{index} : containTrueNil #{lean_list(row['observed'])} = true := by decide"
        lines << "theorem both_true_#{index} : containTrueNil [tru, tru] = false := by decide"
        lines << "theorem both_nil_#{index} : containTrueNil [nilv, nilv] = false := by decide"
        lines << "theorem false_other_#{index} : containTrueNil [tru, fls] = false := by decide"
        lines << "theorem extra_#{index} : containTrueNil [tru, nilv, int 1] = false := by decide"
        lines << "theorem short_#{index} : containTrueNil [tru] = false := by decide"
        lines << "theorem reversed_#{index} : containTrueNil [nilv, tru] = true := by decide"
        lines << "#print axioms constraint_#{index}"
      end
      artifact.fetch("candidates").each_with_index do |candidate, i|
        outputs = candidate.fetch("outputs")
        constraints.each_with_index do |_row, k|
          lines << "theorem contain_true_nil_#{i}_#{k} : containTrueNil #{lean_list(outputs[k])} = true := by decide"
          lines << "#print axioms contain_true_nil_#{i}_#{k}"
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
