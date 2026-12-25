# frozen_string_literal: true

require "digest"
require "json"
require_relative "contain_true_nil_rules"
require_relative "contain_literal_falsey_rules"

module RailsFormal
  module IncludeLiteralTrueLiteralsRules
    module_function

    def true_literal?(member)
      member == true
    end

    def literal_of(expected_members)
      return unless expected_members.is_a?(Array) && expected_members.size == 2

      literals = expected_members.select { |member| member.is_a?(Integer) }
      trues = expected_members.count { |member| true_literal?(member) }
      return unless literals.size == 1 && trues == 1

      literals.first
    end

    def constraint(name, polarity, expected_members)
      return unless polarity == "to" && name == "include"
      return unless literal_of(expected_members)

      "include_literal_true_literals"
    end

    def combine_singleton_int_true_expectations(expectations)
      return expectations unless expectations.is_a?(Array) && expectations.any?
      return expectations unless expectations.all? do |exp|
        exp["include_singleton_integer"].is_a?(Integer) || exp["include_literal_true"] == true
      end
      return expectations unless expectations.any? { |exp| exp["include_singleton_integer"].is_a?(Integer) }
      return expectations unless expectations.any? { |exp| exp["include_literal_true"] == true }

      mixed_by_input = {}
      expectations.group_by { |exp| exp.dig("operation", "args") }.each do |input, group|
        return expectations unless input.is_a?(Array) && input.all?(Integer)
        observed = group.flat_map { |exp| Array(exp["runtime_evidence"]).map { |event| event["observed_value"] } }.uniq
        literals = group.select { |exp| exp["include_singleton_integer"].is_a?(Integer) }.map { |exp| exp["include_singleton_integer"] }.uniq
        trues = group.select { |exp| exp["include_literal_true"] == true }
        return expectations unless observed.size == 1 && literals.size == 1 && trues.any?
        return expectations unless accepts?(observed.first, literals.first)

        mixed_by_input[input] = literals.first
      end

      expectations.map do |exp|
        rewritten = exp.merge("include_literal_true_literals" => "include_literal_true_literals",
                              "contain_literal" => mixed_by_input.fetch(exp.dig("operation", "args")))
        rewritten.delete("include_singleton_integer")
        rewritten.delete("include_literal_true")
        rewritten
      end
    end

    def combine_singleton_int_true_rows(rows)
      return rows unless rows.is_a?(Array) && rows.any?
      return rows unless rows.all? do |row|
        row["include_singleton_integer"].is_a?(Integer) ||
          (row["include_literal_true"] == true && row["needle"] == true)
      end
      return rows unless rows.any? { |row| row["include_singleton_integer"].is_a?(Integer) }
      return rows unless rows.any? { |row| row["include_literal_true"] == true && row["needle"] == true }

      mixed_by_input = {}
      rows.group_by { |row| row["input"] }.each do |input, group|
        observed = group.map { |row| row["observed"] }.uniq
        literals = group.select { |row| row["include_singleton_integer"].is_a?(Integer) }.map { |row| row["include_singleton_integer"] }.uniq
        trues = group.select { |row| row["include_literal_true"] == true && row["needle"] == true }
        return rows unless observed.size == 1 && literals.size == 1 && trues.any?
        return rows unless accepts?(observed.first, literals.first)

        mixed_by_input[input] = literals.first
      end

      rows.map do |row|
        rewritten = row.merge("output" => "include_literal_true_literals",
                              "parity" => "include_literal_true_literals",
                              "literal" => mixed_by_input.fetch(row["input"]),
                              "include_literal_true_literals" => true)
        rewritten.delete("include_singleton_integer")
        rewritten.delete("include_literal_true")
        rewritten.delete("needle")
        rewritten
      end
    end

    def serialized_completely?(observed)
      observed.is_a?(Array) && observed.all? { |item| item == true || item.is_a?(Integer) }
    end

    def unresolved?(observed)
      ContainTrueNilRules.unresolved?(observed)
    end

    def holds_members?(observed, literal)
      literal.is_a?(Integer) && observed.is_a?(Array) && observed.include?(literal) && observed.include?(true)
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
      first = accepts?(observed, literal) ? observed : [literal, true]
      second = [literal, true]
      second = [true, literal] if second == first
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
          row["parity"] == "include_literal_true_literals" && row["literal"].is_a?(Integer) &&
          row["polarity"] == "to" && accepts?(row["observed"], row["literal"])
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      constraints = rows.group_by { |row| row["input"] }.map do |input, group|
        observed = group.map { |row| row["observed"] }.uniq
        literals = group.map { |row| row["literal"] }.uniq
        return result.merge("status" => "contradictory_expectations", "contradiction_subset" => group) if observed.size > 1 || literals.size > 1
        return result.merge("status" => "unsupported_input") unless accepts?(observed.first, literals.first)

        { "input" => input, "parity" => "include_literal_true_literals", "literal" => literals.first, "observed" => observed.first }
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
      ContainLiteralFalseyRules.lean_int(value)
    end

    def lean_member(value)
      ContainTrueNilRules.lean_member(value)
    end

    def lean_list(values)
      ContainTrueNilRules.lean_list(values)
    end

    def lean_source(artifact)
      constraints = artifact.fetch("constraints")
      names = constraints.first.fetch("input").each_index.map { |i| "x#{i}" }
      params = names.map { |name| "(#{name} : Int)" }.join(" ")
      body = "false"
      constraints.reverse_each do |row|
        tests = names.zip(row["input"]).map { |name, value| "(#{name} == (#{value}))" }
        body = "if #{tests.join(' && ')} then includeLiteralTrue #{lean_int(row['literal'])} y else #{body}"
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
        "def isLit (lit : Int) : LiteralOrTrueNil → Bool",
        "  | int n => n == lit",
        "  | tru => false",
        "  | fls => false",
        "  | nilv => false",
        "def anyLiteral (lit : Int) : List LiteralOrTrueNil → Bool",
        "  | [] => false",
        "  | x :: xs => isLit lit x || anyLiteral lit xs",
        "def anyTrue : List LiteralOrTrueNil → Bool",
        "  | [] => false",
        "  | x :: xs => isTrue x || anyTrue xs",
        "def includeLiteralTrue (lit : Int) (xs : List LiteralOrTrueNil) : Bool := anyLiteral lit xs && anyTrue xs",
        "def accepts_output #{params} (y : List LiteralOrTrueNil) : Bool := #{body}"
      ]
      constraints.each_with_index do |row, index|
        lit = row.fetch("literal")
        lines << "theorem constraint_#{index} : includeLiteralTrue #{lean_int(lit)} #{lean_list(row['observed'])} = true := by decide"
        lines << "theorem literal_only_#{index} : includeLiteralTrue #{lean_int(lit)} [#{lean_member(lit)}] = false := by decide"
        lines << "theorem true_only_#{index} : includeLiteralTrue #{lean_int(lit)} [tru] = false := by decide"
        lines << "theorem false_other_#{index} : includeLiteralTrue #{lean_int(lit)} [#{lean_member(lit)}, fls] = false := by decide"
        lines << "theorem missing_literal_#{index} : includeLiteralTrue #{lean_int(lit)} [#{lean_member(lit + 1)}, tru] = false := by decide"
        lines << "theorem empty_#{index} : includeLiteralTrue #{lean_int(lit)} [] = false := by decide"
        lines << "theorem with_extra_#{index} : includeLiteralTrue #{lean_int(lit)} [#{lean_member(lit)}, tru, #{lean_member(0)}] = true := by decide"
        lines << "theorem reversed_#{index} : includeLiteralTrue #{lean_int(lit)} [tru, #{lean_member(lit)}] = true := by decide"
        lines << "#print axioms constraint_#{index}"
      end
      artifact.fetch("candidates").each_with_index do |candidate, i|
        outputs = candidate.fetch("outputs")
        constraints.each_with_index do |row, k|
          lines << "theorem include_literal_true_#{i}_#{k} : includeLiteralTrue #{lean_int(row['literal'])} #{lean_list(outputs[k])} = true := by decide"
          lines << "#print axioms include_literal_true_#{i}_#{k}"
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
