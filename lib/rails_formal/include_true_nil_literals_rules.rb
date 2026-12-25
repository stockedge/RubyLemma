# frozen_string_literal: true

require "digest"
require "json"
require_relative "include_true_nil_rules"

module RailsFormal
  module IncludeTrueNilLiteralsRules
    module_function

    WITNESSES = IncludeTrueNilRules::WITNESSES

    def true_literal?(member)
      IncludeTrueNilRules.true_literal?(member)
    end

    def nil_literal?(member)
      member.nil?
    end

    def constraint(name, polarity, expected_members)
      return unless polarity == "to" && name == "include"
      return unless expected_members.is_a?(Array) && expected_members.size == 2

      trues = expected_members.count { |member| true_literal?(member) }
      nils = expected_members.count { |member| nil_literal?(member) }
      return unless trues == 1 && nils == 1

      "true_nil_literals"
    end

    def combine_singleton_true_nil_expectations(expectations)
      return expectations unless expectations.is_a?(Array) && expectations.any?
      return expectations unless expectations.all? do |exp|
        exp["include_nil_literal"] == true || exp["include_literal_true"] == true
      end
      return expectations unless expectations.any? { |exp| exp["include_nil_literal"] == true }
      return expectations unless expectations.any? { |exp| exp["include_literal_true"] == true }

      expectations.group_by { |exp| exp.dig("operation", "args") }.each do |input, group|
        return expectations unless input.is_a?(Array) && input.all?(Integer)
        observed = group.flat_map { |exp| Array(exp["runtime_evidence"]).map { |event| event["observed_value"] } }.uniq
        nils = group.select { |exp| exp["include_nil_literal"] == true }
        trues = group.select { |exp| exp["include_literal_true"] == true }
        return expectations unless observed.size == 1 && nils.any? && trues.any?
        return expectations unless accepts?(observed.first)
      end

      expectations.map do |exp|
        rewritten = exp.merge("include_true_nil_literals" => "true_nil_literals")
        rewritten.delete("include_nil_literal")
        rewritten.delete("include_literal_true")
        rewritten
      end
    end

    def combine_singleton_true_nil_rows(rows)
      return rows unless rows.is_a?(Array) && rows.any?
      return rows unless rows.all? do |row|
        (row["include_nil_literal"] == true && row["needle"].nil?) ||
          (row["include_literal_true"] == true && row["needle"] == true)
      end
      return rows unless rows.any? { |row| row["include_nil_literal"] == true && row["needle"].nil? }
      return rows unless rows.any? { |row| row["include_literal_true"] == true && row["needle"] == true }

      rows.group_by { |row| row["input"] }.each do |_input, group|
        observed = group.map { |row| row["observed"] }.uniq
        nils = group.select { |row| row["include_nil_literal"] == true && row["needle"].nil? }
        trues = group.select { |row| row["include_literal_true"] == true && row["needle"] == true }
        return rows unless observed.size == 1 && nils.any? && trues.any?
        return rows unless accepts?(observed.first)
      end

      rows.map do |row|
        rewritten = row.merge("output" => "true_nil_literals", "parity" => "true_nil_literals",
                              "include_true_nil_literals" => true)
        rewritten.delete("include_nil_literal")
        rewritten.delete("include_literal_true")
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
      IncludeTrueNilRules.accepts?(observed)
    end

    def witnesses(row)
      IncludeTrueNilRules.witnesses(row)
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
          row["parity"] == "true_nil_literals" && row["polarity"] == "to" && accepts?(row["observed"])
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      constraints = rows.group_by { |row| row["input"] }.map do |input, group|
        observed = group.map { |row| row["observed"] }.uniq
        return result.merge("status" => "contradictory_expectations", "contradiction_subset" => group) if observed.size > 1
        return result.merge("status" => "unsupported_input") unless accepts?(observed.first)

        { "input" => input, "parity" => "true_nil_literals", "observed" => observed.first }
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
      IncludeTrueNilRules.distinguish(artifact)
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
        body = "if #{tests.join(' && ')} then includeTrueNilLiterals y else #{body}"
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
        "def anyTrue : List LiteralOrTrueNil → Bool",
        "  | [] => false",
        "  | x :: xs => isTrue x || anyTrue xs",
        "def anyNil : List LiteralOrTrueNil → Bool",
        "  | [] => false",
        "  | x :: xs => isNil x || anyNil xs",
        "def includeTrueNilLiterals (xs : List LiteralOrTrueNil) : Bool := anyTrue xs && anyNil xs",
        "def accepts_output #{params} (y : List LiteralOrTrueNil) : Bool := #{body}"
      ]
      constraints.each_with_index do |row, index|
        lines << "theorem constraint_#{index} : includeTrueNilLiterals #{lean_list(row['observed'])} = true := by decide"
        lines << "theorem true_only_#{index} : includeTrueNilLiterals [tru] = false := by decide"
        lines << "theorem nil_only_#{index} : includeTrueNilLiterals [nilv] = false := by decide"
        lines << "theorem both_true_#{index} : includeTrueNilLiterals [tru, tru] = false := by decide"
        lines << "theorem both_nil_#{index} : includeTrueNilLiterals [nilv, nilv] = false := by decide"
        lines << "theorem empty_#{index} : includeTrueNilLiterals [] = false := by decide"
        lines << "theorem with_extra_#{index} : includeTrueNilLiterals [tru, nilv, int 1] = true := by decide"
        lines << "theorem reversed_#{index} : includeTrueNilLiterals [nilv, tru] = true := by decide"
        lines << "#print axioms constraint_#{index}"
      end
      artifact.fetch("candidates").each_with_index do |candidate, i|
        outputs = candidate.fetch("outputs")
        constraints.each_with_index do |_row, k|
          lines << "theorem include_true_nil_literals_#{i}_#{k} : includeTrueNilLiterals #{lean_list(outputs[k])} = true := by decide"
          lines << "#print axioms include_true_nil_literals_#{i}_#{k}"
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
