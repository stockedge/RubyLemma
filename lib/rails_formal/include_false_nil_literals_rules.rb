# frozen_string_literal: true

require "digest"
require "json"
require_relative "include_false_nil_rules"

module RailsFormal
  module IncludeFalseNilLiteralsRules
    module_function

    WITNESSES = IncludeFalseNilRules::WITNESSES

    def false_literal?(member)
      IncludeFalseNilRules.false_literal?(member)
    end

    def nil_literal?(member)
      member.nil?
    end

    def constraint(name, polarity, expected_members)
      return unless polarity == "to" && name == "include"
      return unless expected_members.is_a?(Array) && expected_members.size == 2

      falses = expected_members.count { |member| false_literal?(member) }
      nils = expected_members.count { |member| nil_literal?(member) }
      return unless falses == 1 && nils == 1

      "false_nil_literals"
    end

    def combine_singleton_false_nil_expectations(expectations)
      return expectations unless expectations.is_a?(Array) && expectations.any?
      return expectations unless expectations.all? do |exp|
        exp["include_nil_literal"] == true || exp["include_literal_false"] == true
      end
      return expectations unless expectations.any? { |exp| exp["include_nil_literal"] == true }
      return expectations unless expectations.any? { |exp| exp["include_literal_false"] == true }

      expectations.group_by { |exp| exp.dig("operation", "args") }.each do |input, group|
        return expectations unless input.is_a?(Array) && input.all?(Integer)
        observed = group.flat_map { |exp| Array(exp["runtime_evidence"]).map { |event| event["observed_value"] } }.uniq
        nils = group.select { |exp| exp["include_nil_literal"] == true }
        falses = group.select { |exp| exp["include_literal_false"] == true }
        return expectations unless observed.size == 1 && nils.any? && falses.any?
        return expectations unless accepts?(observed.first)
      end

      expectations.map do |exp|
        rewritten = exp.merge("include_false_nil_literals" => "false_nil_literals")
        rewritten.delete("include_nil_literal")
        rewritten.delete("include_literal_false")
        rewritten
      end
    end

    def combine_singleton_false_nil_rows(rows)
      return rows unless rows.is_a?(Array) && rows.any?
      return rows unless rows.all? do |row|
        (row["include_nil_literal"] == true && row["needle"].nil?) ||
          (row["include_literal_false"] == true && row["needle"] == false)
      end
      return rows unless rows.any? { |row| row["include_nil_literal"] == true && row["needle"].nil? }
      return rows unless rows.any? { |row| row["include_literal_false"] == true && row["needle"] == false }

      rows.group_by { |row| row["input"] }.each do |_input, group|
        observed = group.map { |row| row["observed"] }.uniq
        nils = group.select { |row| row["include_nil_literal"] == true && row["needle"].nil? }
        falses = group.select { |row| row["include_literal_false"] == true && row["needle"] == false }
        return rows unless observed.size == 1 && nils.any? && falses.any?
        return rows unless accepts?(observed.first)
      end

      rows.map do |row|
        rewritten = row.merge("output" => "false_nil_literals", "parity" => "false_nil_literals",
                              "include_false_nil_literals" => true)
        rewritten.delete("include_nil_literal")
        rewritten.delete("include_literal_false")
        rewritten.delete("needle")
        rewritten
      end
    end

    def serialized_completely?(observed)
      IncludeFalseNilRules.serialized_completely?(observed)
    end

    def unresolved?(observed)
      IncludeFalseNilRules.unresolved?(observed)
    end

    def accepts?(observed)
      IncludeFalseNilRules.accepts?(observed)
    end

    def witnesses(row)
      IncludeFalseNilRules.witnesses(row)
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
          row["parity"] == "false_nil_literals" && row["polarity"] == "to" && accepts?(row["observed"])
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      constraints = rows.group_by { |row| row["input"] }.map do |input, group|
        observed = group.map { |row| row["observed"] }.uniq
        return result.merge("status" => "contradictory_expectations", "contradiction_subset" => group) if observed.size > 1
        return result.merge("status" => "unsupported_input") unless accepts?(observed.first)

        { "input" => input, "parity" => "false_nil_literals", "observed" => observed.first }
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
      IncludeFalseNilRules.applicable?(artifact, input)
    end

    def evaluators(artifact)
      IncludeFalseNilRules.evaluators(artifact)
    end

    def distinguish(artifact)
      IncludeFalseNilRules.distinguish(artifact)
    end

    def replay_inputs(artifact, random, trials)
      IncludeFalseNilRules.replay_inputs(artifact, random, trials)
    end

    def holds?(constraint_row, observed)
      IncludeFalseNilRules.holds?(constraint_row, observed)
    end

    def lean_list(values)
      IncludeFalseNilRules.lean_list(values)
    end

    def lean_source(artifact)
      constraints = artifact.fetch("constraints")
      names = constraints.first.fetch("input").each_index.map { |i| "x#{i}" }
      params = names.map { |name| "(#{name} : Int)" }.join(" ")
      body = "false"
      constraints.reverse_each do |row|
        tests = names.zip(row["input"]).map { |name, value| "(#{name} == (#{value}))" }
        body = "if #{tests.join(' && ')} then includeFalseNilLiterals y else #{body}"
      end
      lines = [
        "inductive LiteralOrFalsey where",
        "  | int : Int → LiteralOrFalsey",
        "  | falseyFalse : LiteralOrFalsey",
        "  | falseyNil : LiteralOrFalsey",
        "  deriving DecidableEq, Repr",
        "open LiteralOrFalsey",
        "def isFalse : LiteralOrFalsey → Bool",
        "  | falseyFalse => true",
        "  | int _ => false",
        "  | falseyNil => false",
        "def isNil : LiteralOrFalsey → Bool",
        "  | falseyNil => true",
        "  | int _ => false",
        "  | falseyFalse => false",
        "def anyFalse : List LiteralOrFalsey → Bool",
        "  | [] => false",
        "  | x :: xs => isFalse x || anyFalse xs",
        "def anyNil : List LiteralOrFalsey → Bool",
        "  | [] => false",
        "  | x :: xs => isNil x || anyNil xs",
        "def includeFalseNilLiterals (xs : List LiteralOrFalsey) : Bool := anyFalse xs && anyNil xs",
        "def accepts_output #{params} (y : List LiteralOrFalsey) : Bool := #{body}"
      ]
      constraints.each_with_index do |row, index|
        lines << "theorem constraint_#{index} : includeFalseNilLiterals #{lean_list(row['observed'])} = true := by decide"
        lines << "theorem false_only_#{index} : includeFalseNilLiterals [falseyFalse] = false := by decide"
        lines << "theorem nil_only_#{index} : includeFalseNilLiterals [falseyNil] = false := by decide"
        lines << "theorem both_false_#{index} : includeFalseNilLiterals [falseyFalse, falseyFalse] = false := by decide"
        lines << "theorem both_nil_#{index} : includeFalseNilLiterals [falseyNil, falseyNil] = false := by decide"
        lines << "theorem empty_#{index} : includeFalseNilLiterals [] = false := by decide"
        lines << "theorem with_extra_#{index} : includeFalseNilLiterals [falseyFalse, falseyNil, int 1] = true := by decide"
        lines << "theorem reversed_#{index} : includeFalseNilLiterals [falseyNil, falseyFalse] = true := by decide"
        lines << "#print axioms constraint_#{index}"
      end
      artifact.fetch("candidates").each_with_index do |candidate, i|
        outputs = candidate.fetch("outputs")
        constraints.each_with_index do |_row, k|
          lines << "theorem include_false_nil_literals_#{i}_#{k} : includeFalseNilLiterals #{lean_list(outputs[k])} = true := by decide"
          lines << "#print axioms include_false_nil_literals_#{i}_#{k}"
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
