# frozen_string_literal: true

require "digest"
require "json"
require_relative "contain_nil_truthy_rules"

module RailsFormal
  module IncludeNilTruthyRules
    module_function

    WITNESSES = [[nil, 0], [0, nil]].freeze

    def truthy_matcher?(member)
      ContainNilTruthyRules.truthy_matcher?(member)
    end

    def nil_literal?(member)
      ContainNilTruthyRules.nil_literal?(member)
    end

    def training_member?(item)
      ContainNilTruthyRules.training_member?(item)
    end

    def runtime_truthy?(item)
      ContainNilTruthyRules.runtime_truthy?(item)
    end

    def constraint(name, polarity, expected_members)
      return unless polarity == "to" && name == "include"
      return unless expected_members.is_a?(Array) && expected_members.size == 2

      literals = expected_members.count { |member| nil_literal?(member) }
      matchers = expected_members.count { |member| truthy_matcher?(member) }
      return unless literals == 1 && matchers == 1

      "include_nil_truthy"
    end

    def serialized_completely?(observed)
      observed.is_a?(Array) && observed.all? { |item| training_member?(item) }
    end

    def unresolved?(observed)
      ContainNilTruthyRules.unresolved?(observed)
    end

    def accepts?(observed)
      serialized_completely?(observed) && holds_members?(observed)
    end

    def holds_members?(observed)
      observed.is_a?(Array) && observed.any?(&:nil?) && observed.any? { |item| runtime_truthy?(item) }
    end

    def holds?(_constraint_row, observed)
      return false if unresolved?(observed)

      holds_members?(observed)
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
          row["parity"] == "include_nil_truthy" && row["polarity"] == "to" && accepts?(row["observed"])
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      constraints = rows.group_by { |row| row["input"] }.map do |input, group|
        observed = group.map { |row| row["observed"] }.uniq
        return result.merge("status" => "contradictory_expectations", "contradiction_subset" => group) if observed.size > 1
        return result.merge("status" => "unsupported_input") unless accepts?(observed.first)

        { "input" => input, "parity" => "include_nil_truthy", "observed" => observed.first }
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

    def lean_list(values)
      ContainNilTruthyRules.lean_list(values)
    end

    def lean_source(artifact)
      constraints = artifact.fetch("constraints")
      names = constraints.first.fetch("input").each_index.map { |i| "x#{i}" }
      params = names.map { |name| "(#{name} : Int)" }.join(" ")
      body = "false"
      constraints.reverse_each do |row|
        tests = names.zip(row["input"]).map { |name, value| "(#{name} == (#{value}))" }
        body = "if #{tests.join(' && ')} then includeNilTruthy y else #{body}"
      end
      lines = [
        "inductive LiteralOrTruthy where",
        "  | int : Int → LiteralOrTruthy",
        "  | tru : LiteralOrTruthy",
        "  | fls : LiteralOrTruthy",
        "  | nilv : LiteralOrTruthy",
        "  deriving DecidableEq, Repr",
        "open LiteralOrTruthy",
        "def isNilMember : LiteralOrTruthy → Bool",
        "  | nilv => true",
        "  | int _ => false",
        "  | tru => false",
        "  | fls => false",
        "def isTruthyMember : LiteralOrTruthy → Bool",
        "  | int _ => true",
        "  | tru => true",
        "  | fls => false",
        "  | nilv => false",
        "def anyNil : List LiteralOrTruthy → Bool",
        "  | [] => false",
        "  | x :: xs => isNilMember x || anyNil xs",
        "def anyTruthy : List LiteralOrTruthy → Bool",
        "  | [] => false",
        "  | x :: xs => isTruthyMember x || anyTruthy xs",
        "def includeNilTruthy (xs : List LiteralOrTruthy) : Bool := anyNil xs && anyTruthy xs",
        "def accepts_output #{params} (y : List LiteralOrTruthy) : Bool := #{body}"
      ]
      constraints.each_with_index do |row, index|
        lines << "theorem constraint_#{index} : includeNilTruthy #{lean_list(row['observed'])} = true := by decide"
        lines << "theorem nil_only_#{index} : includeNilTruthy [nilv] = false := by decide"
        lines << "theorem both_nil_#{index} : includeNilTruthy [nilv, nilv] = false := by decide"
        lines << "theorem false_other_#{index} : includeNilTruthy [nilv, fls] = false := by decide"
        lines << "theorem missing_nil_#{index} : includeNilTruthy [int 1, tru] = false := by decide"
        lines << "theorem empty_#{index} : includeNilTruthy [] = false := by decide"
        lines << "theorem with_extra_#{index} : includeNilTruthy [nilv, int 1, int 0] = true := by decide"
        lines << "theorem reversed_#{index} : includeNilTruthy [int 1, nilv] = true := by decide"
        lines << "#print axioms constraint_#{index}"
      end
      artifact.fetch("candidates").each_with_index do |candidate, i|
        outputs = candidate.fetch("outputs")
        constraints.each_with_index do |_row, k|
          lines << "theorem include_nil_truthy_#{i}_#{k} : includeNilTruthy #{lean_list(outputs[k])} = true := by decide"
          lines << "#print axioms include_nil_truthy_#{i}_#{k}"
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
