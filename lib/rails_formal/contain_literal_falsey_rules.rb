# frozen_string_literal: true

require "digest"
require "json"

module RailsFormal
  module ContainLiteralFalseyRules
    module_function

    def falsey_matcher?(member)
      member.is_a?(Hash) && member["type"] == "matcher" && member.dig("constraint", "name") == "be_falsey"
    end

    def falsey_value?(item)
      item == false || item.nil?
    end

    def literal_of(expected_value)
      return unless expected_value.is_a?(Array) && expected_value.size == 2

      literals = expected_value.select { |member| member.is_a?(Integer) }
      matchers = expected_value.select { |member| falsey_matcher?(member) }
      return unless literals.size == 1 && matchers.size == 1

      literals.first
    end

    def constraint(name, polarity, expected_value)
      return unless polarity == "to" && %w[contain_exactly match_array].include?(name)
      return unless literal_of(expected_value)

      "contain_literal_falsey"
    end

    def accepts?(observed, literal)
      return false unless literal.is_a?(Integer) && serialized_completely?(observed) && observed.size == 2

      first, second = observed
      (first.is_a?(Integer) && first == literal && falsey_value?(second)) ||
        (second.is_a?(Integer) && second == literal && falsey_value?(first))
    end

    def serialized_completely?(observed)
      observed.is_a?(Array) && observed.all? { |item| item.nil? || item == false || item.is_a?(Integer) }
    end

    def unresolved?(observed)
      observed.is_a?(Array) && observed.any? do |item|
        item.is_a?(Hash) && (item.key?("unsupported_type") || item.key?("exception"))
      end
    end

    def witnesses(row)
      literal = row.fetch("literal")
      observed = row["observed"]
      first = accepts?(observed, literal) ? observed : [literal, false]
      second = first == [literal, false] ? [false, literal] : [literal, false]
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
          row["parity"] == "contain_literal_falsey" && row["literal"].is_a?(Integer) &&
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

        { "input" => input, "parity" => "contain_literal_falsey", "literal" => literals.first, "observed" => observed.first }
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

    def lean_int(value)
      value.negative? ? "(#{value})" : value.to_s
    end

    def lean_member(value)
      return "falseyNil" if value.nil?
      return "falseyFalse" if value == false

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
        body = "if #{tests.join(' && ')} then containLiteralFalsey #{lean_int(row['literal'])} y else #{body}"
      end
      lines = [
        "inductive LiteralOrFalsey where",
        "  | int : Int → LiteralOrFalsey",
        "  | falseyFalse : LiteralOrFalsey",
        "  | falseyNil : LiteralOrFalsey",
        "  deriving DecidableEq, Repr",
        "open LiteralOrFalsey",
        "def isFalsey : LiteralOrFalsey → Bool",
        "  | int _ => false",
        "  | falseyFalse => true",
        "  | falseyNil => true",
        "def isLit (lit : Int) : LiteralOrFalsey → Bool",
        "  | int n => n == lit",
        "  | falseyFalse => false",
        "  | falseyNil => false",
        "def firstMember : List LiteralOrFalsey → LiteralOrFalsey",
        "  | [] => falseyNil",
        "  | a :: _ => a",
        "def secondMember : List LiteralOrFalsey → LiteralOrFalsey",
        "  | [] => falseyNil",
        "  | _ :: rest => firstMember rest",
        "def containLiteralFalsey (lit : Int) (xs : List LiteralOrFalsey) : Bool :=",
        "  xs.length == 2 && ((isLit lit (firstMember xs) && isFalsey (secondMember xs)) || (isLit lit (secondMember xs) && isFalsey (firstMember xs)))",
        "def accepts_output #{params} (y : List LiteralOrFalsey) : Bool := #{body}"
      ]
      constraints.each_with_index do |row, index|
        lit = row.fetch("literal")
        lines << "theorem constraint_#{index} : containLiteralFalsey #{lean_int(lit)} #{lean_list(row['observed'])} = true := by decide"
        lines << "theorem zero_other_#{index} : containLiteralFalsey #{lean_int(lit)} [#{lean_member(lit)}, #{lean_member(0)}] = false := by decide"
        lines << "theorem missing_literal_#{index} : containLiteralFalsey #{lean_int(lit)} [#{lean_member(lit + 1)}, falseyFalse] = false := by decide"
        lines << "theorem extra_#{index} : containLiteralFalsey #{lean_int(lit)} [#{lean_member(lit)}, falseyFalse, falseyNil] = false := by decide"
        lines << "theorem reversed_#{index} : containLiteralFalsey #{lean_int(lit)} [falseyFalse, #{lean_member(lit)}] = true := by decide"
        lines << "theorem nil_other_#{index} : containLiteralFalsey #{lean_int(lit)} [#{lean_member(lit)}, falseyNil] = true := by decide"
        lines << "#print axioms constraint_#{index}"
      end
      artifact.fetch("candidates").each_with_index do |candidate, i|
        outputs = candidate.fetch("outputs")
        constraints.each_with_index do |row, k|
          lines << "theorem contain_literal_falsey_#{i}_#{k} : containLiteralFalsey #{lean_int(row['literal'])} #{lean_list(outputs[k])} = true := by decide"
          lines << "#print axioms contain_literal_falsey_#{i}_#{k}"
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
