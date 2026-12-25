# frozen_string_literal: true

require "digest"
require "json"
require_relative "contain_literal_nil_rules"

module RailsFormal
  module IncludeLiteralNilRules
    module_function

    def nil_matcher?(member)
      ContainLiteralNilRules.nil_matcher?(member)
    end

    def literal_of(expected_members)
      ContainLiteralNilRules.literal_of(expected_members)
    end

    def constraint(name, polarity, expected_members)
      return unless polarity == "to" && name == "include"
      return unless literal_of(expected_members)

      "include_literal_nil"
    end

    def serialized_completely?(observed)
      ContainLiteralNilRules.serialized_completely?(observed)
    end

    def unresolved?(observed)
      ContainLiteralNilRules.unresolved?(observed)
    end

    def holds_members?(observed, literal)
      literal.is_a?(Integer) && observed.is_a?(Array) && observed.include?(literal) && observed.any?(&:nil?)
    end

    def accepts?(observed, literal)
      serialized_completely?(observed) && holds_members?(observed, literal)
    end

    def holds?(constraint_row, observed)
      return false if unresolved?(observed)

      holds_members?(observed, constraint_row["literal"])
    end

    def witnesses(row)
      literal = row.fetch("literal")
      observed = row["observed"]
      first = accepts?(observed, literal) ? observed : [literal, nil]
      second = [literal, nil]
      second = [nil, literal] if second == first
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
          row["parity"] == "include_literal_nil" && row["literal"].is_a?(Integer) &&
          row["polarity"] == "to" && accepts?(row["observed"], row["literal"])
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      constraints = rows.group_by { |row| row["input"] }.map do |input, group|
        observed = group.map { |row| row["observed"] }.uniq
        literals = group.map { |row| row["literal"] }.uniq
        return result.merge("status" => "contradictory_expectations", "contradiction_subset" => group) if observed.size > 1 || literals.size > 1
        return result.merge("status" => "unsupported_input") unless accepts?(observed.first, literals.first)

        { "input" => input, "parity" => "include_literal_nil", "literal" => literals.first, "observed" => observed.first }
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

    def lean_int(value)
      ContainLiteralNilRules.lean_int(value)
    end

    def lean_opt(value)
      ContainLiteralNilRules.lean_opt(value)
    end

    def lean_list(values)
      ContainLiteralNilRules.lean_list(values)
    end

    def lean_source(artifact)
      constraints = artifact.fetch("constraints")
      names = constraints.first.fetch("input").each_index.map { |i| "x#{i}" }
      params = names.map { |name| "(#{name} : Int)" }.join(" ")
      body = "false"
      constraints.reverse_each do |row|
        tests = names.zip(row["input"]).map { |name, value| "(#{name} == (#{value}))" }
        body = "if #{tests.join(' && ')} then includeLiteralNil #{lean_int(row['literal'])} y else #{body}"
      end
      lines = [
        "def isNil : Option Int → Bool",
        "  | none => true",
        "  | some _ => false",
        "def anyLiteral (lit : Int) : List (Option Int) → Bool",
        "  | [] => false",
        "  | x :: xs => (x == some lit) || anyLiteral lit xs",
        "def anyNone : List (Option Int) → Bool",
        "  | [] => false",
        "  | x :: xs => isNil x || anyNone xs",
        "def includeLiteralNil (lit : Int) (xs : List (Option Int)) : Bool := anyLiteral lit xs && anyNone xs",
        "def accepts_output #{params} (y : List (Option Int)) : Bool := #{body}"
      ]
      constraints.each_with_index do |row, index|
        lit = row.fetch("literal")
        lines << "theorem constraint_#{index} : includeLiteralNil #{lean_int(lit)} #{lean_list(row['observed'])} = true := by decide"
        lines << "theorem literal_only_#{index} : includeLiteralNil #{lean_int(lit)} [#{lean_opt(lit)}] = false := by decide"
        lines << "theorem nil_only_#{index} : includeLiteralNil #{lean_int(lit)} [none] = false := by decide"
        lines << "theorem missing_literal_#{index} : includeLiteralNil #{lean_int(lit)} [#{lean_opt(lit + 1)}, none] = false := by decide"
        lines << "theorem empty_#{index} : includeLiteralNil #{lean_int(lit)} [] = false := by decide"
        lines << "theorem with_extra_#{index} : includeLiteralNil #{lean_int(lit)} [#{lean_opt(lit)}, none, #{lean_opt(0)}] = true := by decide"
        lines << "theorem reversed_#{index} : includeLiteralNil #{lean_int(lit)} [none, #{lean_opt(lit)}] = true := by decide"
        lines << "#print axioms constraint_#{index}"
      end
      artifact.fetch("candidates").each_with_index do |candidate, i|
        outputs = candidate.fetch("outputs")
        constraints.each_with_index do |row, k|
          lines << "theorem include_literal_nil_#{i}_#{k} : includeLiteralNil #{lean_int(row['literal'])} #{lean_list(outputs[k])} = true := by decide"
          lines << "#print axioms include_literal_nil_#{i}_#{k}"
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
