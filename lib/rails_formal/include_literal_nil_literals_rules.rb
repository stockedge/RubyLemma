# frozen_string_literal: true

require "digest"
require "json"
require_relative "include_literal_nil_rules"

module RailsFormal
  module IncludeLiteralNilLiteralsRules
    module_function

    def nil_literal?(member)
      member.nil?
    end

    def literal_of(expected_members)
      return unless expected_members.is_a?(Array) && expected_members.size == 2

      literals = expected_members.select { |member| member.is_a?(Integer) }
      nils = expected_members.count { |member| nil_literal?(member) }
      return unless literals.size == 1 && nils == 1

      literals.first
    end

    def constraint(name, polarity, expected_members)
      return unless polarity == "to" && name == "include"
      return unless literal_of(expected_members)

      "include_literal_nil_literals"
    end

    def combine_singleton_int_nil_expectations(expectations)
      return expectations unless expectations.is_a?(Array) && expectations.any?
      return expectations unless expectations.all? do |exp|
        exp["include_singleton_integer"].is_a?(Integer) || exp["include_nil_literal"] == true
      end
      return expectations unless expectations.any? { |exp| exp["include_singleton_integer"].is_a?(Integer) }
      return expectations unless expectations.any? { |exp| exp["include_nil_literal"] == true }

      mixed_by_input = {}
      expectations.group_by { |exp| exp.dig("operation", "args") }.each do |input, group|
        return expectations unless input.is_a?(Array) && input.all?(Integer)
        observed = group.flat_map { |exp| Array(exp["runtime_evidence"]).map { |event| event["observed_value"] } }.uniq
        literals = group.select { |exp| exp["include_singleton_integer"].is_a?(Integer) }.map { |exp| exp["include_singleton_integer"] }.uniq
        nils = group.select { |exp| exp["include_nil_literal"] == true }
        return expectations unless observed.size == 1 && literals.size == 1 && nils.any?
        return expectations unless accepts?(observed.first, literals.first)

        mixed_by_input[input] = literals.first
      end

      expectations.map do |exp|
        rewritten = exp.merge("include_literal_nil_literals" => "include_literal_nil_literals",
                              "contain_literal" => mixed_by_input.fetch(exp.dig("operation", "args")))
        rewritten.delete("include_singleton_integer")
        rewritten.delete("include_nil_literal")
        rewritten
      end
    end

    def combine_singleton_int_nil_rows(rows)
      return rows unless rows.is_a?(Array) && rows.any?
      return rows unless rows.all? do |row|
        row["include_singleton_integer"].is_a?(Integer) ||
          (row["include_nil_literal"] == true && row["needle"].nil?)
      end
      return rows unless rows.any? { |row| row["include_singleton_integer"].is_a?(Integer) }
      return rows unless rows.any? { |row| row["include_nil_literal"] == true && row["needle"].nil? }

      mixed_by_input = {}
      rows.group_by { |row| row["input"] }.each do |input, group|
        observed = group.map { |row| row["observed"] }.uniq
        literals = group.select { |row| row["include_singleton_integer"].is_a?(Integer) }.map { |row| row["include_singleton_integer"] }.uniq
        nils = group.select { |row| row["include_nil_literal"] == true && row["needle"].nil? }
        return rows unless observed.size == 1 && literals.size == 1 && nils.any?
        return rows unless accepts?(observed.first, literals.first)

        mixed_by_input[input] = literals.first
      end

      rows.map do |row|
        rewritten = row.merge("output" => "include_literal_nil_literals",
                              "parity" => "include_literal_nil_literals",
                              "literal" => mixed_by_input.fetch(row["input"]),
                              "include_literal_nil_literals" => true)
        rewritten.delete("include_singleton_integer")
        rewritten.delete("include_nil_literal")
        rewritten.delete("needle")
        rewritten
      end
    end

    def serialized_completely?(observed)
      IncludeLiteralNilRules.serialized_completely?(observed)
    end

    def unresolved?(observed)
      IncludeLiteralNilRules.unresolved?(observed)
    end

    def holds_members?(observed, literal)
      IncludeLiteralNilRules.holds_members?(observed, literal)
    end

    def accepts?(observed, literal)
      IncludeLiteralNilRules.accepts?(observed, literal)
    end

    def holds?(constraint_row, observed)
      IncludeLiteralNilRules.holds?(constraint_row, observed)
    end

    def witnesses(row)
      IncludeLiteralNilRules.witnesses(row)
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
          row["parity"] == "include_literal_nil_literals" && row["literal"].is_a?(Integer) &&
          row["polarity"] == "to" && accepts?(row["observed"], row["literal"])
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      constraints = rows.group_by { |row| row["input"] }.map do |input, group|
        observed = group.map { |row| row["observed"] }.uniq
        literals = group.map { |row| row["literal"] }.uniq
        return result.merge("status" => "contradictory_expectations", "contradiction_subset" => group) if observed.size > 1 || literals.size > 1
        return result.merge("status" => "unsupported_input") unless accepts?(observed.first, literals.first)

        { "input" => input, "parity" => "include_literal_nil_literals", "literal" => literals.first, "observed" => observed.first }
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
      IncludeLiteralNilRules.applicable?(artifact, input)
    end

    def evaluators(artifact)
      IncludeLiteralNilRules.evaluators(artifact)
    end

    def distinguish(artifact)
      IncludeLiteralNilRules.distinguish(artifact)
    end

    def replay_inputs(artifact, random, trials)
      IncludeLiteralNilRules.replay_inputs(artifact, random, trials)
    end

    def lean_int(value)
      IncludeLiteralNilRules.lean_int(value)
    end

    def lean_opt(value)
      IncludeLiteralNilRules.lean_opt(value)
    end

    def lean_list(values)
      IncludeLiteralNilRules.lean_list(values)
    end

    def lean_source(artifact)
      IncludeLiteralNilRules.lean_source(artifact)
    end
  end
end
