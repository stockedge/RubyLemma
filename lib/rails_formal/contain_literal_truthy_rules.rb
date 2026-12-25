# frozen_string_literal: true

require "digest"
require "json"

module RailsFormal
  module ContainLiteralTruthyRules
    module_function

    def truthy_matcher?(member)
      member.is_a?(Hash) && member["type"] == "matcher" && member.dig("constraint", "name") == "be_truthy"
    end

    def training_member?(item)
      item.nil? || item == false || item == true || item.is_a?(Integer) || item.is_a?(String)
    end

    def runtime_truthy?(item)
      !(item.nil? || item == false)
    end

    def literal_of(expected_value)
      return unless expected_value.is_a?(Array) && expected_value.size == 2

      literals = expected_value.select { |member| member.is_a?(Integer) }
      matchers = expected_value.select { |member| truthy_matcher?(member) }
      return unless literals.size == 1 && matchers.size == 1

      literals.first
    end

    def constraint(name, polarity, expected_value)
      return unless polarity == "to" && %w[contain_exactly match_array].include?(name)
      return unless literal_of(expected_value)

      "contain_literal_truthy"
    end

    def accepts?(observed, literal)
      return false unless literal.is_a?(Integer) && serialized_completely?(observed) && observed.size == 2

      first, second = observed
      (first.is_a?(Integer) && first == literal && runtime_truthy?(second)) ||
        (second.is_a?(Integer) && second == literal && runtime_truthy?(first))
    end

    def serialized_completely?(observed)
      observed.is_a?(Array) && observed.all? { |item| training_member?(item) }
    end

    def unresolved?(observed)
      observed.is_a?(Array) && observed.any? do |item|
        item.is_a?(Hash) && (item.key?("unsupported_type") || item.key?("exception"))
      end
    end

    def holds?(constraint_row, observed)
      return false if unresolved?(observed)
      return false unless constraint_row["literal"].is_a?(Integer) && observed.is_a?(Array) && observed.size == 2

      literal = constraint_row["literal"]
      first, second = observed
      (first.is_a?(Integer) && first == literal && runtime_truthy?(second)) ||
        (second.is_a?(Integer) && second == literal && runtime_truthy?(first))
    end

    def alternate_truthy(literal)
      literal == 0 ? 1 : 0
    end

    def witnesses(row)
      literal = row.fetch("literal")
      observed = row["observed"]
      other = alternate_truthy(literal)
      first = accepts?(observed, literal) ? observed : [literal, other]
      second = first.reverse
      second = [literal, other] if second == first
      second = [other, literal] if second == first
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
          row["parity"] == "contain_literal_truthy" && row["literal"].is_a?(Integer) &&
          serialized_completely?(row["observed"]) && row["polarity"] == "to" &&
          accepts?(row["observed"], row["literal"])
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      constraints = rows.group_by { |row| row["input"] }.map do |input, group|
        observed = group.map { |row| row["observed"] }.uniq
        literals = group.map { |row| row["literal"] }.uniq
        return result.merge("status" => "contradictory_expectations", "contradiction_subset" => group) if observed.size > 1 || literals.size > 1
        return result.merge("status" => "unsupported_input") unless accepts?(observed.first, literals.first)

        { "input" => input, "parity" => "contain_literal_truthy", "literal" => literals.first, "observed" => observed.first }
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

    def lean_int(value)
      value.negative? ? "(#{value})" : value.to_s
    end

    def lean_member(value)
      return "nilv" if value.nil?
      return "fls" if value == false
      return "tru" if value == true || value.is_a?(String)

      "(int #{lean_int(value)})"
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
        body = "if #{tests.join(' && ')} then containLiteralTruthy #{lean_int(row['literal'])} y else #{body}"
      end
      lines = [
        "inductive LiteralOrTruthy where",
        "  | int : Int → LiteralOrTruthy",
        "  | tru : LiteralOrTruthy",
        "  | fls : LiteralOrTruthy",
        "  | nilv : LiteralOrTruthy",
        "  deriving DecidableEq, Repr",
        "open LiteralOrTruthy",
        "def isTruthyMember : LiteralOrTruthy → Bool",
        "  | int _ => true",
        "  | tru => true",
        "  | fls => false",
        "  | nilv => false",
        "def isLitMember (expected : Int) : LiteralOrTruthy → Bool",
        "  | int n => n == expected",
        "  | tru => false",
        "  | fls => false",
        "  | nilv => false",
        "def firstMember : List LiteralOrTruthy → LiteralOrTruthy",
        "  | [] => nilv",
        "  | a :: _ => a",
        "def secondMember : List LiteralOrTruthy → LiteralOrTruthy",
        "  | [] => nilv",
        "  | _ :: rest => firstMember rest",
        "def containLiteralTruthy (expected : Int) (xs : List LiteralOrTruthy) : Bool :=",
        "  xs.length == 2 && ((isLitMember expected (firstMember xs) && isTruthyMember (secondMember xs)) || (isLitMember expected (secondMember xs) && isTruthyMember (firstMember xs)))",
        "def accepts_output #{params} (y : List LiteralOrTruthy) : Bool := #{body}"
      ]
      constraints.each_with_index do |row, index|
        lit = row.fetch("literal")
        lines << "theorem constraint_#{index} : containLiteralTruthy #{lean_int(lit)} #{lean_list(row['observed'])} = true := by decide"
        lines << "theorem false_other_#{index} : containLiteralTruthy #{lean_int(lit)} [#{lean_member(lit)}, fls] = false := by decide"
        lines << "theorem missing_literal_#{index} : containLiteralTruthy #{lean_int(lit)} [#{lean_member(lit + 1)}, tru] = false := by decide"
        lines << "theorem extra_#{index} : containLiteralTruthy #{lean_int(lit)} [#{lean_member(lit)}, tru, #{lean_member(0)}] = false := by decide"
        lines << "theorem reversed_#{index} : containLiteralTruthy #{lean_int(lit)} [tru, #{lean_member(lit)}] = true := by decide"
        lines << "theorem zero_other_#{index} : containLiteralTruthy #{lean_int(lit)} [#{lean_member(lit)}, #{lean_member(0)}] = true := by decide" unless lit == 0
        lines << "#print axioms constraint_#{index}"
      end
      artifact.fetch("candidates").each_with_index do |candidate, i|
        outputs = candidate.fetch("outputs")
        constraints.each_with_index do |row, k|
          lines << "theorem contain_literal_truthy_#{i}_#{k} : containLiteralTruthy #{lean_int(row['literal'])} #{lean_list(outputs[k])} = true := by decide"
          lines << "#print axioms contain_literal_truthy_#{i}_#{k}"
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
