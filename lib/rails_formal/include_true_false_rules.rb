# frozen_string_literal: true

require "digest"
require "json"
require_relative "include_true_nil_rules"

module RailsFormal
  module IncludeTrueFalseRules
    module_function

    WITNESSES = [[true, false], [false, true]].freeze

    def true_literal?(member)
      IncludeTrueNilRules.true_literal?(member)
    end

    def false_literal?(member)
      member == false
    end

    def constraint(name, polarity, expected_members)
      return unless polarity == "to" && name == "include"
      return unless expected_members.is_a?(Array) && expected_members.size == 2

      trues = expected_members.count { |member| true_literal?(member) }
      falses = expected_members.count { |member| false_literal?(member) }
      return unless trues == 1 && falses == 1

      "true_false"
    end

    def combine_singleton_true_false_expectations(expectations)
      return expectations unless expectations.is_a?(Array) && expectations.any?
      return expectations unless expectations.all? do |exp|
        exp["include_literal_true"] == true || exp["include_literal_false"] == true
      end
      return expectations unless expectations.any? { |exp| exp["include_literal_true"] == true }
      return expectations unless expectations.any? { |exp| exp["include_literal_false"] == true }

      expectations.group_by { |exp| exp.dig("operation", "args") }.each do |input, group|
        return expectations unless input.is_a?(Array) && input.all?(Integer)
        observed = group.flat_map { |exp| Array(exp["runtime_evidence"]).map { |event| event["observed_value"] } }.uniq
        trues = group.select { |exp| exp["include_literal_true"] == true }
        falses = group.select { |exp| exp["include_literal_false"] == true }
        return expectations unless observed.size == 1 && trues.any? && falses.any?
        return expectations unless accepts?(observed.first)
      end

      expectations.map do |exp|
        rewritten = exp.merge("include_true_false" => "true_false")
        rewritten.delete("include_literal_true")
        rewritten.delete("include_literal_false")
        rewritten
      end
    end

    def combine_singleton_true_false_rows(rows)
      return rows unless rows.is_a?(Array) && rows.any?
      return rows unless rows.all? do |row|
        (row["include_literal_true"] == true && row["needle"] == true) ||
          (row["include_literal_false"] == true && row["needle"] == false)
      end
      return rows unless rows.any? { |row| row["include_literal_true"] == true && row["needle"] == true }
      return rows unless rows.any? { |row| row["include_literal_false"] == true && row["needle"] == false }

      rows.group_by { |row| row["input"] }.each do |_input, group|
        observed = group.map { |row| row["observed"] }.uniq
        trues = group.select { |row| row["include_literal_true"] == true && row["needle"] == true }
        falses = group.select { |row| row["include_literal_false"] == true && row["needle"] == false }
        return rows unless observed.size == 1 && trues.any? && falses.any?
        return rows unless accepts?(observed.first)
      end

      rows.map do |row|
        rewritten = row.merge("output" => "true_false", "parity" => "true_false",
                              "include_true_false" => true)
        rewritten.delete("include_literal_true")
        rewritten.delete("include_literal_false")
        rewritten.delete("needle")
        rewritten
      end
    end

    def serialized_completely?(observed)
      IncludeTrueNilRules.serialized_completely?(observed)
    end

    def unresolved?(observed)
      IncludeTrueNilRules.unresolved?(observed)
    end

    def accepts?(observed)
      serialized_completely?(observed) && observed.any? { |item| item == true } && observed.any? { |item| item == false }
    end

    def witnesses(row)
      observed = row["observed"]
      first = accepts?(observed) ? observed : WITNESSES.first
      second = WITNESSES.first
      second = WITNESSES.last if second == first
      [first, second]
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
          row["parity"] == "true_false" && row["polarity"] == "to" && accepts?(row["observed"])
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      constraints = rows.group_by { |row| row["input"] }.map do |input, group|
        observed = group.map { |row| row["observed"] }.uniq
        return result.merge("status" => "contradictory_expectations", "contradiction_subset" => group) if observed.size > 1
        return result.merge("status" => "unsupported_input") unless accepts?(observed.first)

        { "input" => input, "parity" => "true_false", "observed" => observed.first }
      end
      left, right = constraints.map { |row| witnesses(row) }.transpose
      candidates = [left, right].map do |outputs|
        id = Digest::SHA256.hexdigest(JSON.generate([target, domain, constraints, outputs]))
        { "candidate_id" => id, "outputs" => outputs, "evidence_ids" => rows.map { |row| row["evidence_id"] },
          "normative_approved" => false }
      end
      result.merge("status" => "candidates_generated", "constraints" => constraints, "candidates" => candidates,
                   "surviving_candidate_ids" => candidates.map { |c| c["candidate_id"] })
    end

    def applicable?(artifact, input)
      IncludeTrueNilRules.applicable?(artifact, input)
    end

    def evaluators(artifact)
      IncludeTrueNilRules.evaluators(artifact)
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
      IncludeTrueNilRules.lean_list(values)
    end

    def lean_source(artifact)
      constraints = artifact.fetch("constraints")
      names = constraints.first.fetch("input").each_index.map { |i| "x#{i}" }
      params = names.map { |name| "(#{name} : Int)" }.join(" ")
      body = "false"
      constraints.reverse_each do |row|
        tests = names.zip(row["input"]).map { |name, value| "(#{name} == (#{value}))" }
        body = "if #{tests.join(' && ')} then includeTrueFalse y else #{body}"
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
        "def isFalse : LiteralOrTrueNil → Bool",
        "  | fls => true",
        "  | int _ => false",
        "  | tru => false",
        "  | nilv => false",
        "def anyTrue : List LiteralOrTrueNil → Bool",
        "  | [] => false",
        "  | x :: xs => isTrue x || anyTrue xs",
        "def anyFalse : List LiteralOrTrueNil → Bool",
        "  | [] => false",
        "  | x :: xs => isFalse x || anyFalse xs",
        "def includeTrueFalse (xs : List LiteralOrTrueNil) : Bool := anyTrue xs && anyFalse xs",
        "def accepts_output #{params} (y : List LiteralOrTrueNil) : Bool := #{body}"
      ]
      constraints.each_with_index do |row, index|
        lines << "theorem constraint_#{index} : includeTrueFalse #{lean_list(row['observed'])} = true := by decide"
        lines << "theorem true_only_#{index} : includeTrueFalse [tru] = false := by decide"
        lines << "theorem false_only_#{index} : includeTrueFalse [fls] = false := by decide"
        lines << "theorem both_true_#{index} : includeTrueFalse [tru, tru] = false := by decide"
        lines << "theorem both_false_#{index} : includeTrueFalse [fls, fls] = false := by decide"
        lines << "theorem true_nil_#{index} : includeTrueFalse [tru, nilv] = false := by decide"
        lines << "theorem empty_#{index} : includeTrueFalse [] = false := by decide"
        lines << "theorem with_extra_#{index} : includeTrueFalse [tru, fls, int 1] = true := by decide"
        lines << "theorem reversed_#{index} : includeTrueFalse [fls, tru] = true := by decide"
        lines << "#print axioms constraint_#{index}"
      end
      artifact.fetch("candidates").each_with_index do |candidate, i|
        outputs = candidate.fetch("outputs")
        constraints.each_with_index do |_row, k|
          lines << "theorem include_true_false_#{i}_#{k} : includeTrueFalse #{lean_list(outputs[k])} = true := by decide"
          lines << "#print axioms include_true_false_#{i}_#{k}"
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
