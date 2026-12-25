# frozen_string_literal: true

require "digest"
require "json"

module RailsFormal
  module IncludePositiveNegativeZeroRules
    module_function

    def matcher_triple?(expected_members)
      return false unless expected_members.is_a?(Array) && expected_members.size == 3

      names = expected_members.map { |member| member.is_a?(Hash) ? member.dig("constraint", "name") : nil }
      expected_members.all? { |member| member.is_a?(Hash) && member["type"] == "matcher" } &&
        names.sort == %w[be_negative be_positive be_zero]
    end

    def constraint(name, polarity, expected_members)
      return unless polarity == "to" && name == "include"
      return unless matcher_triple?(expected_members)

      "positive_negative_zero"
    end

    def positive_member?(member)
      member.respond_to?(:positive?) && member.positive?
    end

    def negative_member?(member)
      member.respond_to?(:negative?) && member.negative?
    end

    def zero_member?(member)
      member.respond_to?(:zero?) && member.zero?
    end

    def serialized_completely?(value)
      case value
      when Integer, TrueClass, FalseClass, String, NilClass, Float then true
      when Array then value.all? { |member| serialized_completely?(member) }
      when Hash
        return false if value.key?("unsupported_type") || value.key?("exception")
        return value["name"].is_a?(String) if value["type"] == "symbol"
        return Array(value["entries"]).all? { |entry| serialized_completely?(entry["key"]) && serialized_completely?(entry["value"]) } if value["type"] == "hash"

        false
      else
        false
      end
    end

    def accepts?(observed)
      observed.is_a?(Array) && observed.any? { |member| positive_member?(member) } &&
        observed.any? { |member| negative_member?(member) } &&
        observed.any? { |member| zero_member?(member) }
    end

    def witnesses(row)
      observed = row["observed"]
      first = accepts?(observed) ? observed : [1, -1, 0]
      second = [1, -1, 0]
      second = [0, -1, 1] if second == first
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
          row["parity"] == "positive_negative_zero" && row["polarity"] == "to" && accepts?(row["observed"])
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      constraints = rows.group_by { |row| row["input"] }.map do |input, group|
        observed = group.map { |row| row["observed"] }.uniq
        return result.merge("status" => "contradictory_expectations", "contradiction_subset" => group) if observed.size > 1
        return result.merge("status" => "unsupported_input") unless accepts?(observed.first)

        { "input" => input, "parity" => "positive_negative_zero", "observed" => observed.first }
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

    def lean_member(member)
      return "(some (#{member}))" if member.is_a?(Integer) && member.negative?
      return "(some #{member})" if member.is_a?(Integer)
      return "(some 0)" if zero_member?(member)
      return "(some 1)" if positive_member?(member)
      return "(some (-1))" if negative_member?(member)

      "none"
    end

    def lean_list(values)
      "[#{Array(values).map { |member| lean_member(member) }.join(', ')}]"
    end

    def lean_source(artifact)
      constraints = artifact.fetch("constraints")
      names = constraints.first.fetch("input").each_index.map { |i| "x#{i}" }
      params = names.map { |name| "(#{name} : Int)" }.join(" ")
      body = "false"
      row_predicates = {}
      constraints.reverse_each do |row|
        tests = names.zip(row["input"]).map { |name, value| "(#{name} == (#{value}))" }
        row_predicates[row.fetch("input")] = "allPosNegZero y"
        body = "if #{tests.join(' && ')} then allPosNegZero y else #{body}"
      end
      lines = [
        "def posMember : Option Int → Bool",
        "  | none => false",
        "  | some x => decide (x > 0)",
        "def negMember : Option Int → Bool",
        "  | none => false",
        "  | some x => decide (x < 0)",
        "def zeroMember : Option Int → Bool",
        "  | none => false",
        "  | some x => decide (x = 0)",
        "def anyPos : List (Option Int) → Bool",
        "  | [] => false",
        "  | x :: xs => posMember x || anyPos xs",
        "def anyNeg : List (Option Int) → Bool",
        "  | [] => false",
        "  | x :: xs => negMember x || anyNeg xs",
        "def anyZero : List (Option Int) → Bool",
        "  | [] => false",
        "  | x :: xs => zeroMember x || anyZero xs",
        "def allPosNegZero (xs : List (Option Int)) : Bool := anyPos xs && anyNeg xs && anyZero xs",
        "def accepts_output #{params} (y : List (Option Int)) : Bool := #{body}"
      ]
      constraints.each_with_index do |row, index|
        row_args = names.zip(row.fetch("input")).map { |name, value| "(#{name} := (#{value}))" }.join(" ")
        row_predicate = row_predicates.fetch(row.fetch("input"))
        lines << "theorem accepts_output_row_#{index} (y : List (Option Int)) : accepts_output #{row_args} y = (#{row_predicate}) := by simp [accepts_output]"
        lines << "#print axioms accepts_output_row_#{index}"
        lines << "theorem constraint_#{index} : allPosNegZero #{lean_list(row['observed'])} = true := by decide"
        lines << "theorem pos_neg_only_#{index} : allPosNegZero [(some 1), (some (-1))] = false := by decide"
        lines << "theorem pos_zero_only_#{index} : allPosNegZero [(some 1), (some 0)] = false := by decide"
        lines << "theorem neg_zero_only_#{index} : allPosNegZero [(some (-1)), (some 0)] = false := by decide"
        lines << "theorem empty_#{index} : allPosNegZero [] = false := by decide"
        lines << "theorem reversed_#{index} : allPosNegZero [(some 0), (some (-1)), (some 1)] = true := by decide"
        lines << "#print axioms constraint_#{index}"
      end
      artifact.fetch("candidates").each_with_index do |candidate, i|
        outputs = candidate.fetch("outputs")
        constraints.each_with_index do |_row, k|
          lines << "theorem include_positive_negative_zero_#{i}_#{k} : allPosNegZero #{lean_list(outputs[k])} = true := by decide"
          lines << "#print axioms include_positive_negative_zero_#{i}_#{k}"
        end
      end
      if artifact["candidates"].size > 1
        found = distinguish(artifact)
        lines << "theorem candidates_differ : (#{lean_list(found['output_a'])} : List (Option Int)) ≠ #{lean_list(found['output_b'])} := by decide"
        lines << "#print axioms candidates_differ"
      end
      lines.join("\n") + "\n"
    end
  end
end
