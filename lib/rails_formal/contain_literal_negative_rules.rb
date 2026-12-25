# frozen_string_literal: true

require "digest"
require "json"
require_relative "include_rules"

module RailsFormal
  module ContainLiteralNegativeRules
    module_function

    def negative_matcher?(member)
      member.is_a?(Hash) && member["type"] == "matcher" && member.dig("constraint", "name") == "be_negative"
    end

    def literal_of(expected_value)
      return unless expected_value.is_a?(Array) && expected_value.size == 2

      literals = expected_value.select { |member| member.is_a?(Integer) }
      matchers = expected_value.select { |member| negative_matcher?(member) }
      return unless literals.size == 1 && matchers.size == 1

      literals.first
    end

    def constraint(name, polarity, expected_value)
      return unless polarity == "to" && %w[contain_exactly match_array].include?(name)
      return unless literal_of(expected_value)

      "contain_literal_negative"
    end

    def accepts?(observed, literal)
      return false unless literal.is_a?(Integer) && IncludeRules.integer_array?(observed) && observed.size == 2

      first, second = observed
      (first == literal && second.negative?) || (second == literal && first.negative?)
    end

    def unresolved?(observed)
      observed.is_a?(Array) && observed.any? do |item|
        item.is_a?(Hash) && (item.key?("unsupported_type") || item.key?("exception"))
      end
    end

    def companion(literal)
      literal == -2 ? -3 : -2
    end

    def witnesses(row)
      literal = row.fetch("literal")
      observed = row["observed"]
      alt = [literal, companion(literal)]
      alt = [companion(literal), literal] if alt == observed
      first = accepts?(observed, literal) ? observed : alt
      second = [[companion(literal), literal], [literal, companion(literal)], [literal, literal]].find do |candidate|
        candidate != first && accepts?(candidate, literal)
      end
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
          row["parity"] == "contain_literal_negative" && row["literal"].is_a?(Integer) &&
          IncludeRules.integer_array?(row["observed"]) && row["polarity"] == "to" &&
          accepts?(row["observed"], row["literal"])
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      constraints = rows.group_by { |row| row["input"] }.map do |input, group|
        observed = group.map { |row| row["observed"] }.uniq
        literals = group.map { |row| row["literal"] }.uniq
        return result.merge("status" => "contradictory_expectations", "contradiction_subset" => group) if observed.size > 1 || literals.size > 1
        return result.merge("status" => "unsupported_input") unless accepts?(observed.first, literals.first)

        { "input" => input, "parity" => "contain_literal_negative", "literal" => literals.first, "observed" => observed.first }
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

    def holds?(constraint_row, observed)
      accepts?(observed, constraint_row["literal"])
    end

    def lean_list(values)
      "[#{values.map { |value| lean_int(value) }.join(', ')}]"
    end

    def lean_int(value)
      value.negative? ? "(#{value})" : value.to_s
    end

    def lean_source(artifact)
      constraints = artifact.fetch("constraints")
      names = constraints.first.fetch("input").each_index.map { |i| "x#{i}" }
      params = names.map { |name| "(#{name} : Int)" }.join(" ")
      body = "false"
      constraints.reverse_each do |row|
        tests = names.zip(row["input"]).map { |name, value| "(#{name} == (#{value}))" }
        body = "if #{tests.join(' && ')} then containLiteralNegative #{lean_int(row['literal'])} y else #{body}"
      end
      lines = [
        "def negativeInt (x : Int) : Bool := decide (x < 0)",
        "def firstInt : List Int → Int",
        "  | [] => 0",
        "  | a :: _ => a",
        "def secondInt : List Int → Int",
        "  | [] => 0",
        "  | _ :: rest => firstInt rest",
        "def containLiteralNegative (lit : Int) (xs : List Int) : Bool :=",
        "  xs.length == 2 && ((firstInt xs == lit && negativeInt (secondInt xs)) || (secondInt xs == lit && negativeInt (firstInt xs)))",
        "def accepts_output #{params} (y : List Int) : Bool := #{body}"
      ]
      constraints.each_with_index do |row, index|
        lit = row.fetch("literal")
        lines << "theorem constraint_#{index} : containLiteralNegative #{lean_int(lit)} #{lean_list(row['observed'])} = true := by decide"
        lines << "theorem nonnegative_other_#{index} : containLiteralNegative #{lean_int(lit)} [#{lean_int(lit)}, 0] = false := by decide"
        lines << "theorem missing_literal_#{index} : containLiteralNegative #{lean_int(lit)} [#{lean_int(lit - 2)}, #{lean_int(lit - 3)}] = false := by decide"
        lines << "theorem extra_#{index} : containLiteralNegative #{lean_int(lit)} [#{lean_int(lit)}, #{lean_int(companion(lit))}, -2] = false := by decide"
        lines << "theorem reversed_#{index} : containLiteralNegative #{lean_int(lit)} [#{lean_int(companion(lit))}, #{lean_int(lit)}] = true := by decide"
        lines << "#print axioms constraint_#{index}"
      end
      artifact.fetch("candidates").each_with_index do |candidate, i|
        outputs = candidate.fetch("outputs")
        constraints.each_with_index do |row, k|
          lines << "theorem contain_literal_negative_#{i}_#{k} : containLiteralNegative #{lean_int(row['literal'])} #{lean_list(outputs[k])} = true := by decide"
          lines << "#print axioms contain_literal_negative_#{i}_#{k}"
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
