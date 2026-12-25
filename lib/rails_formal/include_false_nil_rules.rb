# frozen_string_literal: true

require "digest"
require "json"
require_relative "contain_false_falsey_rules"
require_relative "contain_be_nil_falsey_rules"

module RailsFormal
  module IncludeFalseNilRules
    module_function

    WITNESSES = [[false, nil], [nil, false]].freeze

    def nil_matcher?(member)
      ContainBeNilFalseyRules.nil_matcher?(member)
    end

    def false_literal?(member)
      ContainFalseFalseyRules.false_literal?(member)
    end

    def constraint(name, polarity, expected_members)
      return unless polarity == "to" && name == "include"
      return unless expected_members.is_a?(Array) && expected_members.size == 2

      literals = expected_members.count { |member| false_literal?(member) }
      matchers = expected_members.count { |member| nil_matcher?(member) }
      return unless literals == 1 && matchers == 1

      "false_nil"
    end

    def serialized_completely?(observed)
      ContainFalseFalseyRules.serialized_completely?(observed)
    end

    def unresolved?(observed)
      ContainFalseFalseyRules.unresolved?(observed)
    end

    def accepts?(observed)
      serialized_completely?(observed) && observed.any? { |item| item == false } && observed.any?(&:nil?)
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
          row["parity"] == "false_nil" && row["polarity"] == "to" && accepts?(row["observed"])
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      constraints = rows.group_by { |row| row["input"] }.map do |input, group|
        observed = group.map { |row| row["observed"] }.uniq
        return result.merge("status" => "contradictory_expectations", "contradiction_subset" => group) if observed.size > 1
        return result.merge("status" => "unsupported_input") unless accepts?(observed.first)

        { "input" => input, "parity" => "false_nil", "observed" => observed.first }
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
      ContainFalseFalseyRules.lean_list(values)
    end

    def lean_source(artifact)
      constraints = artifact.fetch("constraints")
      names = constraints.first.fetch("input").each_index.map { |i| "x#{i}" }
      params = names.map { |name| "(#{name} : Int)" }.join(" ")
      body = "false"
      constraints.reverse_each do |row|
        tests = names.zip(row["input"]).map { |name, value| "(#{name} == (#{value}))" }
        body = "if #{tests.join(' && ')} then includeFalseNil y else #{body}"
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
        "def includeFalseNil (xs : List LiteralOrFalsey) : Bool := anyFalse xs && anyNil xs",
        "def accepts_output #{params} (y : List LiteralOrFalsey) : Bool := #{body}"
      ]
      constraints.each_with_index do |row, index|
        lines << "theorem constraint_#{index} : includeFalseNil #{lean_list(row['observed'])} = true := by decide"
        lines << "theorem false_only_#{index} : includeFalseNil [falseyFalse] = false := by decide"
        lines << "theorem nil_only_#{index} : includeFalseNil [falseyNil] = false := by decide"
        lines << "theorem both_false_#{index} : includeFalseNil [falseyFalse, falseyFalse] = false := by decide"
        lines << "theorem both_nil_#{index} : includeFalseNil [falseyNil, falseyNil] = false := by decide"
        lines << "theorem empty_#{index} : includeFalseNil [] = false := by decide"
        lines << "theorem with_extra_#{index} : includeFalseNil [falseyFalse, falseyNil, int 1] = true := by decide"
        lines << "theorem reversed_#{index} : includeFalseNil [falseyNil, falseyFalse] = true := by decide"
        lines << "#print axioms constraint_#{index}"
      end
      artifact.fetch("candidates").each_with_index do |candidate, i|
        outputs = candidate.fetch("outputs")
        constraints.each_with_index do |_row, k|
          lines << "theorem include_false_nil_#{i}_#{k} : includeFalseNil #{lean_list(outputs[k])} = true := by decide"
          lines << "#print axioms include_false_nil_#{i}_#{k}"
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
