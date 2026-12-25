# frozen_string_literal: true

require "digest"
require "json"

module RailsFormal
  # Recovers only the predicate that the recorded return value is truthy.
  # It deliberately does not claim the concrete return value.
  module TruthyRules
    module_function

    def constraint(name, polarity, _expected_value)
      return "truthy" if polarity == "to" && name == "be_truthy"
      return "truthy" if polarity == "not_to" && name == "be_falsey"
    end

    def accepts?(observed)
      !(observed.nil? || observed == false)
    end

    def accepts_observed?(row)
      values = row.key?("observed_values") ? Array(row["observed_values"]) : [row["observed"]]
      !values.empty? && values.all? { |value| accepts?(value) }
    end

    def synthesize(rows, domain, target)
      result = { "schema_version" => 1, "kind" => "rails_formal_spec_candidate_set",
                 "domain" => domain, "target" => target, "training_examples_checked" => [],
                 "candidates" => [], "normative_approved" => false, "search_scope" => "recorded_inputs_only",
                 "output_interpretation" => "truthy_predicate" }
      return result.merge("status" => "missing_example") if rows.empty?

      arity = Array(rows.first["input"]).size
      valid = arity.positive? && rows.all? do |row|
        input = row["input"]
        input.is_a?(Array) && input.size == arity && input.all?(Integer) &&
          row["parity"] == "truthy" && %w[to not_to].include?(row["polarity"]) && accepts_observed?(row)
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      constraints = rows.group_by { |row| row["input"] }.map do |input, group|
        { "input" => input, "output" => true, "predicate" => "truthy",
          "observed_values" => group.map { |row| row["observed"] } }
      end
      outputs = constraints.map { true }
      id = Digest::SHA256.hexdigest(JSON.generate([target, domain, constraints, outputs]))
      candidate = { "candidate_id" => id, "outputs" => outputs,
                    "output_interpretation" => "truthy_predicate",
                    "evidence_ids" => rows.map { |row| row["evidence_id"] }, "normative_approved" => false }
      result.merge("status" => "candidates_generated", "constraints" => constraints, "candidates" => [candidate],
                   "surviving_candidate_ids" => [id])
    end

    def evaluators(artifact)
      return [] unless artifact && artifact["status"] == "candidates_generated"

      inputs = artifact.fetch("constraints").map { |row| row["input"] }
      artifact.fetch("candidates").map do |candidate|
        table = inputs.zip(candidate.fetch("outputs")).to_h
        { "id" => candidate["candidate_id"], "evidence_ids" => candidate["evidence_ids"],
          "output_interpretation" => "truthy_predicate", "eval" => ->(input) { table.fetch(input) } }
      end
    end

    def applicable?(artifact, input)
      input.is_a?(Array) && artifact.fetch("constraints").any? { |row| row["input"] == input }
    end

    def holds?(constraint, observed)
      constraint["predicate"] == "truthy" && accepts?(observed)
    end

    def distinguish(_artifact)
      { "status" => "no_candidates_to_distinguish" }
    end

    def replay_inputs(_artifact, _random, _trials)
      []
    end

    def lean_eq(name, value)
      "decide (#{name} = (#{value}))"
    end

    def lean_source(artifact)
      constraints = artifact.fetch("constraints")
      names = constraints.first.fetch("input").each_index.map { |index| "x#{index}" }
      params = names.map { |name| "(#{name} : Int)" }.join(" ")
      body = "false"
      constraints.reverse_each do |row|
        tests = names.zip(row.fetch("input")).map { |name, value| lean_eq(name, value) }
        body = "if #{tests.join(' && ')} then isTruthy y else #{body}"
      end
      lines = [
        "inductive Observed where",
        "  | nil | fls | truthy",
        "def isTruthy : Observed → Bool",
        "  | .nil => false",
        "  | .fls => false",
        "  | .truthy => true",
        "def accepts_output #{params} (y : Observed) : Bool := #{body}"
      ]
      constraints.each_with_index do |row, index|
        args = row.fetch("input").map(&:to_s).join(" ")
        lines << "theorem constraint_#{index} : isTruthy .truthy = true := rfl"
        lines << "theorem false_not_truthy_#{index} : isTruthy .fls = false := rfl"
        lines << "theorem nil_not_truthy_#{index} : isTruthy .nil = false := rfl"
        lines << "theorem truthy_#{index} : accepts_output #{args} .truthy = true := by decide"
        lines << "#print axioms constraint_#{index}"
        lines << "#print axioms false_not_truthy_#{index}"
        lines << "#print axioms nil_not_truthy_#{index}"
        lines << "#print axioms truthy_#{index}"
      end
      artifact.fetch("candidates").each_with_index do |_candidate, i|
        constraints.each_index do |k|
          args = constraints.fetch(k).fetch("input").map(&:to_s).join(" ")
          lines << "theorem truthy_#{i}_#{k} : accepts_output #{args} .truthy = true := by decide"
          lines << "#print axioms truthy_#{i}_#{k}"
        end
      end
      lines.join("\n") + "\n"
    end
  end
end
