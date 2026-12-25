# frozen_string_literal: true

require "digest"
require "json"
require_relative "include_rules"

module RailsFormal
  module ContainOddPositiveRules
    module_function

    def matcher_pair?(expected_value)
      return false unless expected_value.is_a?(Array) && expected_value.size == 2

      names = expected_value.map { |member| member.is_a?(Hash) ? member.dig("constraint", "name") : nil }
      expected_value.all? { |member| member.is_a?(Hash) && member["type"] == "matcher" } &&
        names.sort == %w[be_odd be_positive]
    end

    def constraint(name, polarity, expected_value)
      return unless polarity == "to" && %w[contain_exactly match_array].include?(name)
      return unless matcher_pair?(expected_value)

      "contain_odd_positive"
    end

    def accepts?(observed)
      return false unless IncludeRules.integer_array?(observed) && observed.size == 2

      first, second = observed
      (first.odd? && second.positive?) || (second.odd? && first.positive?)
    end

    def unresolved?(observed)
      observed.is_a?(Array) && observed.any? do |item|
        item.is_a?(Hash) && (item.key?("unsupported_type") || item.key?("exception"))
      end
    end

    def witnesses(row)
      observed = row["observed"]
      first = accepts?(observed) ? observed : [1, 2]
      second = [1, 2]
      second = [2, 1] if second == first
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
          row["parity"] == "contain_odd_positive" && IncludeRules.integer_array?(row["observed"]) &&
          row["polarity"] == "to" && accepts?(row["observed"])
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      constraints = rows.group_by { |row| row["input"] }.map do |input, group|
        observed = group.map { |row| row["observed"] }.uniq
        return result.merge("status" => "contradictory_expectations", "contradiction_subset" => group) if observed.size > 1
        return result.merge("status" => "unsupported_input") unless accepts?(observed.first)

        { "input" => input, "parity" => "contain_odd_positive", "observed" => observed.first }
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

    def lean_list(values)
      "[#{values.map { |value| value.negative? ? "(#{value})" : value }.join(', ')}]"
    end

    def lean_source(artifact)
      constraints = artifact.fetch("constraints")
      names = constraints.first.fetch("input").each_index.map { |i| "x#{i}" }
      params = names.map { |name| "(#{name} : Int)" }.join(" ")
      body = "false"
      constraints.reverse_each do |row|
        tests = names.zip(row["input"]).map { |name, value| "(#{name} == (#{value}))" }
        body = "if #{tests.join(' && ')} then containOddPositive y else #{body}"
      end
      lines = [
        "def oddInt (x : Int) : Bool := decide (x % 2 ≠ 0)",
        "def posInt (x : Int) : Bool := decide (x > 0)",
        "def firstInt : List Int → Int",
        "  | [] => 0",
        "  | a :: _ => a",
        "def secondInt : List Int → Int",
        "  | [] => 0",
        "  | _ :: rest => firstInt rest",
        "def containOddPositive (xs : List Int) : Bool :=",
        "  xs.length == 2 && ((oddInt (firstInt xs) && posInt (secondInt xs)) || (oddInt (secondInt xs) && posInt (firstInt xs)))",
        "def accepts_output #{params} (y : List Int) : Bool := #{body}"
      ]
      constraints.each_with_index do |row, index|
        lines << "theorem constraint_#{index} : containOddPositive #{lean_list(row['observed'])} = true := by decide"
        lines << "theorem unassigned_#{index} : containOddPositive [1, -2] = false := by decide"
        lines << "theorem two_evens_#{index} : containOddPositive [2, 2] = false := by decide"
        lines << "theorem extra_#{index} : containOddPositive [1, 2, 3] = false := by decide"
        lines << "theorem reversed_#{index} : containOddPositive [2, 1] = true := by decide"
        lines << "theorem negative_odd_#{index} : containOddPositive [-1, 2] = true := by decide"
        lines << "#print axioms constraint_#{index}"
      end
      artifact.fetch("candidates").each_with_index do |candidate, i|
        outputs = candidate.fetch("outputs")
        constraints.each_with_index do |_row, k|
          lines << "theorem contain_odd_positive_#{i}_#{k} : containOddPositive #{lean_list(outputs[k])} = true := by decide"
          lines << "#print axioms contain_odd_positive_#{i}_#{k}"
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
