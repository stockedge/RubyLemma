# frozen_string_literal: true

require "digest"
require "json"

module RailsFormal
  # Recovers only the predicate that the recorded return is frozen.
  # Serialized values drop freeze state, so this does not claim the observed return.
  module FrozenRules
    module_function

    def constraint(name, polarity, _expected_value)
      return "frozen" if polarity == "to" && name == "be_frozen"
    end

    def accepts_row?(row)
      row["observed_frozen"] == true
    end

    def accepts_replay?(observed)
      observed.is_a?(Hash) && observed["frozen"] == true && !observed.key?("exception")
    end

    def synthesize(rows, domain, target)
      result = { "schema_version" => 1, "kind" => "rails_formal_spec_candidate_set",
                 "domain" => domain, "target" => target, "training_examples_checked" => [],
                 "candidates" => [], "normative_approved" => false, "search_scope" => "recorded_inputs_only",
                 "output_interpretation" => "frozen_predicate" }
      return result.merge("status" => "missing_example") if rows.empty?

      arity = Array(rows.first["input"]).size
      valid = arity.positive? && rows.all? do |row|
        input = row["input"]
        input.is_a?(Array) && input.size == arity && input.all?(Integer) &&
          row["parity"] == "frozen" && row["polarity"] == "to" && accepts_row?(row)
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      constraints = rows.group_by { |row| row["input"] }.map do |input, group|
        { "input" => input, "output" => true, "predicate" => "frozen",
          "observed" => group.first["observed"], "observed_frozen" => true }
      end
      outputs = constraints.map { true }
      id = Digest::SHA256.hexdigest(JSON.generate([target, domain, constraints, outputs]))
      candidate = { "candidate_id" => id, "outputs" => outputs,
                    "output_interpretation" => "frozen_predicate",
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
          "output_interpretation" => "frozen_predicate", "eval" => ->(input) { table.fetch(input) } }
      end
    end

    def applicable?(artifact, input)
      input.is_a?(Array) && artifact.fetch("constraints").any? { |row| row["input"] == input }
    end

    def holds?(constraint, observed)
      constraint["predicate"] == "frozen" && accepts_replay?(observed)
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
        body = "if #{tests.join(' && ')} then isFrozen y else #{body}"
      end
      lines = [
        "inductive Observed where",
        "  | frozen | unfrozen",
        "def isFrozen : Observed → Bool",
        "  | .frozen => true",
        "  | .unfrozen => false",
        "def accepts_output #{params} (y : Observed) : Bool := #{body}"
      ]
      constraints.each_with_index do |row, index|
        args = row.fetch("input").map(&:to_s).join(" ")
        lines << "theorem constraint_#{index} : isFrozen .frozen = true := rfl"
        lines << "theorem unfrozen_not_frozen_#{index} : isFrozen .unfrozen = false := rfl"
        lines << "theorem frozen_#{index} : accepts_output #{args} .frozen = true := by decide"
        lines << "#print axioms constraint_#{index}"
        lines << "#print axioms unfrozen_not_frozen_#{index}"
        lines << "#print axioms frozen_#{index}"
      end
      artifact.fetch("candidates").each_with_index do |_candidate, i|
        constraints.each_index do |k|
          args = constraints.fetch(k).fetch("input").map(&:to_s).join(" ")
          lines << "theorem frozen_#{i}_#{k} : accepts_output #{args} .frozen = true := by decide"
          lines << "#print axioms frozen_#{i}_#{k}"
        end
      end
      lines.join("\n") + "\n"
    end
  end
end
