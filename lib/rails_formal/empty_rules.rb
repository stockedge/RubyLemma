# frozen_string_literal: true

require "digest"
require "json"

module RailsFormal
  # Recovers only the predicate that the recorded return is empty.
  # It deliberately does not claim the concrete observed return value.
  module EmptyRules
    module_function

    def constraint(name, polarity, _expected_value)
      return "empty" if polarity == "to" && %w[be_empty assert_empty must_be_empty].include?(name)
    end

    def tagged_hash?(observed)
      observed.is_a?(Hash) && observed["type"] == "hash" && observed["entries"].is_a?(Array)
    end

    def accepts?(observed)
      return observed.empty? if observed.is_a?(Array) || observed.is_a?(String) || observed.is_a?(Hash) && !observed.key?("type")
      return observed["entries"].empty? if tagged_hash?(observed)

      false
    end

    def serializable?(observed)
      observed.is_a?(Array) || observed.is_a?(String) || tagged_hash?(observed) ||
        (observed.is_a?(Hash) && !observed.key?("type") && !observed.key?("unsupported_type") && !observed.key?("exception"))
    end

    def synthesize(rows, domain, target)
      result = { "schema_version" => 1, "kind" => "rails_formal_spec_candidate_set",
                 "domain" => domain, "target" => target, "training_examples_checked" => [],
                 "candidates" => [], "normative_approved" => false, "search_scope" => "recorded_inputs_only",
                 "output_interpretation" => "empty_predicate" }
      return result.merge("status" => "missing_example") if rows.empty?

      arity = Array(rows.first["input"]).size
      valid = arity.positive? && rows.all? do |row|
        input = row["input"]
        input.is_a?(Array) && input.size == arity && input.all?(Integer) &&
          row["parity"] == "empty" && row["polarity"] == "to" && accepts?(row["observed"])
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      constraints = rows.group_by { |row| row["input"] }.map do |input, group|
        { "input" => input, "output" => true, "predicate" => "empty",
          "observed" => group.first["observed"] }
      end
      outputs = constraints.map { true }
      id = Digest::SHA256.hexdigest(JSON.generate([target, domain, constraints, outputs]))
      candidate = { "candidate_id" => id, "outputs" => outputs,
                    "output_interpretation" => "empty_predicate",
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
          "output_interpretation" => "empty_predicate", "eval" => ->(input) { table.fetch(input) } }
      end
    end

    def applicable?(artifact, input)
      input.is_a?(Array) && artifact.fetch("constraints").any? { |row| row["input"] == input }
    end

    def holds?(constraint, observed)
      constraint["predicate"] == "empty" && accepts?(observed)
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
        body = "if #{tests.join(' && ')} then isEmpty y else #{body}"
      end
      lines = [
        "inductive Observed where",
        "  | empty | nonempty | other",
        "def isEmpty : Observed → Bool",
        "  | .empty => true",
        "  | .nonempty => false",
        "  | .other => false",
        "def accepts_output #{params} (y : Observed) : Bool := #{body}"
      ]
      constraints.each_with_index do |row, index|
        args = row.fetch("input").map(&:to_s).join(" ")
        lines << "theorem constraint_#{index} : isEmpty .empty = true := rfl"
        lines << "theorem nonempty_not_empty_#{index} : isEmpty .nonempty = false := rfl"
        lines << "theorem other_not_empty_#{index} : isEmpty .other = false := rfl"
        lines << "theorem empty_#{index} : accepts_output #{args} .empty = true := by decide"
        lines << "#print axioms constraint_#{index}"
        lines << "#print axioms nonempty_not_empty_#{index}"
        lines << "#print axioms other_not_empty_#{index}"
        lines << "#print axioms empty_#{index}"
      end
      artifact.fetch("candidates").each_with_index do |_candidate, i|
        constraints.each_index do |k|
          args = constraints.fetch(k).fetch("input").map(&:to_s).join(" ")
          lines << "theorem empty_#{i}_#{k} : accepts_output #{args} .empty = true := by decide"
          lines << "#print axioms empty_#{i}_#{k}"
        end
      end
      lines.join("\n") + "\n"
    end
  end
end
