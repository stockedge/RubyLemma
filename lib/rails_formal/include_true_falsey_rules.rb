# frozen_string_literal: true

require "digest"
require "json"
require_relative "include_true_false_rules"
require_relative "contain_false_falsey_rules"
require_relative "contain_true_falsey_rules"

module RailsFormal
  module IncludeTrueFalseyRules
    module_function

    WITNESSES = [[true, false], [false, true], [true, nil], [nil, true]].freeze

    def true_literal?(member)
      IncludeTrueFalseRules.true_literal?(member)
    end

    def falsey_matcher?(member)
      ContainFalseFalseyRules.falsey_matcher?(member)
    end

    def falsey_value?(item)
      ContainTrueFalseyRules.falsey_value?(item)
    end

    def constraint(name, polarity, expected_members)
      return unless polarity == "to" && name == "include"
      return unless expected_members.is_a?(Array) && expected_members.size == 2

      trues = expected_members.count { |member| true_literal?(member) }
      matchers = expected_members.count { |member| falsey_matcher?(member) }
      return unless trues == 1 && matchers == 1

      "true_falsey"
    end

    def serialized_completely?(observed)
      IncludeTrueFalseRules.serialized_completely?(observed)
    end

    def unresolved?(observed)
      IncludeTrueFalseRules.unresolved?(observed)
    end

    def accepts?(observed)
      serialized_completely?(observed) &&
        observed.any? { |item| item == true } &&
        observed.any? { |item| falsey_value?(item) }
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
          row["parity"] == "true_falsey" && row["polarity"] == "to" && accepts?(row["observed"])
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      constraints = rows.group_by { |row| row["input"] }.map do |input, group|
        observed = group.map { |row| row["observed"] }.uniq
        return result.merge("status" => "contradictory_expectations", "contradiction_subset" => group) if observed.size > 1
        return result.merge("status" => "unsupported_input") unless accepts?(observed.first)

        { "input" => input, "parity" => "true_falsey", "observed" => observed.first }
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
      IncludeTrueFalseRules.applicable?(artifact, input)
    end

    def evaluators(artifact)
      IncludeTrueFalseRules.evaluators(artifact)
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
      IncludeTrueFalseRules.lean_list(values)
    end

    def lean_source(artifact)
      constraints = artifact.fetch("constraints")
      names = constraints.first.fetch("input").each_index.map { |i| "x#{i}" }
      params = names.map { |name| "(#{name} : Int)" }.join(" ")
      body = "false"
      constraints.reverse_each do |row|
        tests = names.zip(row["input"]).map { |name, value| "(#{name} == (#{value}))" }
        body = "if #{tests.join(' && ')} then includeTrueFalsey y else #{body}"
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
        "def anyTrue : List LiteralOrTrueNil → Bool",
        "  | [] => false",
        "  | x :: xs => isTrue x || anyTrue xs",
        "def anyFalsey : List LiteralOrTrueNil → Bool",
        "  | [] => false",
        "  | x :: xs => isFalsey x || anyFalsey xs",
        "def includeTrueFalsey (xs : List LiteralOrTrueNil) : Bool := anyTrue xs && anyFalsey xs",
        "def accepts_output #{params} (y : List LiteralOrTrueNil) : Bool := #{body}"
      ]
      constraints.each_with_index do |row, index|
        lines << "theorem constraint_#{index} : includeTrueFalsey #{lean_list(row['observed'])} = true := by decide"
        lines << "theorem true_only_#{index} : includeTrueFalsey [tru] = false := by decide"
        lines << "theorem false_only_#{index} : includeTrueFalsey [fls] = false := by decide"
        lines << "theorem nil_only_#{index} : includeTrueFalsey [nilv] = false := by decide"
        lines << "theorem both_true_#{index} : includeTrueFalsey [tru, tru] = false := by decide"
        lines << "theorem false_nil_#{index} : includeTrueFalsey [fls, nilv] = false := by decide"
        lines << "theorem zero_other_#{index} : includeTrueFalsey [tru, int 0] = false := by decide"
        lines << "theorem empty_#{index} : includeTrueFalsey [] = false := by decide"
        lines << "theorem with_extra_#{index} : includeTrueFalsey [tru, fls, int 1] = true := by decide"
        lines << "theorem nil_pair_#{index} : includeTrueFalsey [tru, nilv] = true := by decide"
        lines << "theorem reversed_#{index} : includeTrueFalsey [fls, tru] = true := by decide"
        lines << "#print axioms constraint_#{index}"
      end
      artifact.fetch("candidates").each_with_index do |candidate, i|
        outputs = candidate.fetch("outputs")
        constraints.each_with_index do |_row, k|
          lines << "theorem include_true_falsey_#{i}_#{k} : includeTrueFalsey #{lean_list(outputs[k])} = true := by decide"
          lines << "#print axioms include_true_falsey_#{i}_#{k}"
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
