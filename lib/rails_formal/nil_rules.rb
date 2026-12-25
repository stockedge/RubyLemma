# frozen_string_literal: true

require "digest"
require "json"

module RailsFormal
  module NilRules
    module_function

    def constraint(name, polarity, _expected_value)
      return unless polarity == "to" && %w[be_nil assert_nil].include?(name)

      "be_nil"
    end

    def accepts?(observed)
      observed.nil?
    end

    def witnesses(_row)
      [nil]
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
          row["parity"] == "be_nil" && row["polarity"] == "to" && accepts?(row["observed"])
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      constraints = rows.group_by { |row| row["input"] }.map do |input, group|
        observed = group.map { |row| row["observed"] }.uniq
        return result.merge("status" => "contradictory_expectations", "contradiction_subset" => group) if observed.size > 1
        return result.merge("status" => "unsupported_input") unless accepts?(observed.first)

        { "input" => input, "parity" => "be_nil", "observed" => observed.first }
      end
      outputs = constraints.map { nil }
      id = Digest::SHA256.hexdigest(JSON.generate([target, domain, constraints, outputs]))
      candidate = { "candidate_id" => id, "outputs" => outputs, "evidence_ids" => rows.map { |row| row["evidence_id"] },
                    "normative_approved" => false }
      result.merge("status" => "candidates_generated", "constraints" => constraints, "candidates" => [candidate],
                   "surviving_candidate_ids" => [id])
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

    def distinguish(_artifact)
      { "status" => "no_candidates_to_distinguish" }
    end

    def replay_inputs(_artifact, _random, _trials)
      []
    end

    def holds?(_constraint_row, observed)
      accepts?(observed)
    end

    def lean_source(artifact)
      constraints = artifact.fetch("constraints")
      names = constraints.first.fetch("input").each_index.map { |i| "x#{i}" }
      params = names.map { |name| "(#{name} : Int)" }.join(" ")
      body = "false"
      constraints.reverse_each do |row|
        tests = names.zip(row["input"]).map { |name, value| "(#{name} == (#{value}))" }
        body = "if #{tests.join(' && ')} then beNil y else #{body}"
      end
      lines = [
        "def beNil : Option Unit → Bool",
        "  | none => true",
        "  | some _ => false",
        "def accepts_output #{params} (y : Option Unit) : Bool := #{body}"
      ]
      constraints.each_with_index do |_row, index|
        lines << "theorem constraint_#{index} : beNil none = true := by decide"
        lines << "theorem false_not_nil_#{index} : beNil (some ()) = false := by decide"
        lines << "#print axioms constraint_#{index}"
      end
      artifact.fetch("candidates").each_with_index do |candidate, i|
        candidate.fetch("outputs").each_index do |k|
          lines << "theorem be_nil_#{i}_#{k} : beNil none = true := by decide"
          lines << "#print axioms be_nil_#{i}_#{k}"
        end
      end
      lines.join("\n") + "\n"
    end
  end
end
