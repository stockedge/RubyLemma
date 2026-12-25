# frozen_string_literal: true

require "digest"
require "json"

module RailsFormal
  # Recovers only the predicate that the recorded return value is non-nil.
  # It deliberately does not claim the concrete return value.
  module NonNilRules
    module_function

    def constraint(name, polarity, expected_value)
      return "non_nil" if polarity == "not_to" && name == "be_nil"
      return "non_nil" if %w[refute_nil wont_be_nil].include?(name)
      return "non_nil" if name == "wont_be" && expected_value.nil?
    end

    def accepts?(observed)
      !observed.nil?
    end

    def accepts_observed?(row)
      values = row.key?("observed_values") ? Array(row["observed_values"]) : [row["observed"]]
      !values.empty? && values.all? { |value| accepts?(value) }
    end

    def synthesize(rows, domain, target)
      result = { "schema_version" => 1, "kind" => "rails_formal_spec_candidate_set",
                 "domain" => domain, "target" => target, "training_examples_checked" => [],
                 "candidates" => [], "normative_approved" => false, "search_scope" => "recorded_inputs_only",
                 "output_interpretation" => "non_nil_predicate" }
      return result.merge("status" => "missing_example") if rows.empty?

      arity = Array(rows.first["input"]).size
      valid = arity.positive? && rows.all? do |row|
        input = row["input"]
        input.is_a?(Array) && input.size == arity && input.all?(Integer) &&
          row["parity"] == "non_nil" && row["polarity"] == "not_to" && accepts_observed?(row)
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      constraints = rows.group_by { |row| row["input"] }.map do |input, group|
        { "input" => input, "output" => true, "predicate" => "non_nil",
          "observed_values" => group.map { |row| row["observed"] } }
      end
      outputs = constraints.map { true }
      id = Digest::SHA256.hexdigest(JSON.generate([target, domain, constraints, outputs]))
      candidate = { "candidate_id" => id, "outputs" => outputs,
                    "output_interpretation" => "non_nil_predicate",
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
          "output_interpretation" => "non_nil_predicate", "eval" => ->(input) { table.fetch(input) } }
      end
    end

    def applicable?(artifact, input)
      input.is_a?(Array) && artifact.fetch("constraints").any? { |row| row["input"] == input }
    end

    def holds?(constraint, observed)
      constraint["predicate"] == "non_nil" && accepts?(observed)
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
        body = "if #{tests.join(' && ')} then isNonNil y else #{body}"
      end
      lines = [
        "def isNonNil : Option Unit → Bool",
        "  | none => false",
        "  | some _ => true",
        "def accepts_output #{params} (y : Option Unit) : Bool := #{body}"
      ]
      constraints.each_with_index do |row, index|
        args = row.fetch("input").map(&:to_s).join(" ")
        lines << "theorem constraint_#{index} : isNonNil none = false := by decide"
        lines << "theorem non_nil_#{index} : accepts_output #{args} (some ()) = true := by decide"
        lines << "#print axioms constraint_#{index}"
        lines << "#print axioms non_nil_#{index}"
      end
      artifact.fetch("candidates").each_with_index do |_candidate, i|
        constraints.each_index do |k|
          args = constraints.fetch(k).fetch("input").map(&:to_s).join(" ")
          lines << "theorem non_nil_#{i}_#{k} : accepts_output #{args} (some ()) = true := by decide"
          lines << "#print axioms non_nil_#{i}_#{k}"
        end
      end
      lines.join("\n") + "\n"
    end
  end
end
