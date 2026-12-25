# frozen_string_literal: true

require "digest"
require "json"
require_relative "include_rules"

module RailsFormal
  module ContainZeroZeroRules
    module_function

    def matcher_pair?(expected_value)
      return false unless expected_value.is_a?(Array) && expected_value.size == 2

      expected_value.all? do |member|
        member.is_a?(Hash) && member["type"] == "matcher" && member.dig("constraint", "name") == "be_zero"
      end
    end

    def constraint(name, polarity, expected_value)
      return unless polarity == "to" && %w[contain_exactly match_array].include?(name)
      return unless matcher_pair?(expected_value)

      "contain_zero_zero"
    end

    def accepts?(observed)
      IncludeRules.integer_array?(observed) && observed.size == 2 && observed.all?(&:zero?)
    end

    def witnesses(_row)
      [[0, 0]]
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
          row["parity"] == "contain_zero_zero" && IncludeRules.integer_array?(row["observed"]) &&
          row["polarity"] == "to" && accepts?(row["observed"])
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      constraints = rows.group_by { |row| row["input"] }.map do |input, group|
        observed = group.map { |row| row["observed"] }.uniq
        return result.merge("status" => "contradictory_expectations", "contradiction_subset" => group) if observed.size > 1
        return result.merge("status" => "unsupported_input") unless accepts?(observed.first)

        { "input" => input, "parity" => "contain_zero_zero", "observed" => observed.first }
      end
      outputs = constraints.map { [0, 0] }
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

    def distinguish(artifact)
      _a, b = evaluators(artifact)
      return { "status" => "no_candidates_to_distinguish" } unless b

      { "status" => "no_candidates_to_distinguish" }
    end

    def replay_inputs(_artifact, _random, _trials)
      []
    end

    def holds?(_constraint_row, observed)
      accepts?(observed)
    end

    def lean_list(values)
      "[#{values.join(', ')}]"
    end

    def lean_source(artifact)
      constraints = artifact.fetch("constraints")
      names = constraints.first.fetch("input").each_index.map { |i| "x#{i}" }
      params = names.map { |name| "(#{name} : Int)" }.join(" ")
      body = "false"
      constraints.reverse_each do |row|
        tests = names.zip(row["input"]).map { |name, value| "(#{name} == (#{value}))" }
        body = "if #{tests.join(' && ')} then containZeroZero y else #{body}"
      end
      lines = [
        "def zeroInt (x : Int) : Bool := decide (x = 0)",
        "def allZero : List Int → Bool",
        "  | [] => true",
        "  | x :: xs => zeroInt x && allZero xs",
        "def containZeroZero (xs : List Int) : Bool := xs.length == 2 && allZero xs",
        "def accepts_output #{params} (y : List Int) : Bool := #{body}"
      ]
      constraints.each_with_index do |row, index|
        lines << "theorem constraint_#{index} : containZeroZero #{lean_list(row['observed'])} = true := by decide"
        lines << "theorem nonzero_#{index} : containZeroZero [0, 1] = false := by decide"
        lines << "theorem short_#{index} : containZeroZero [0] = false := by decide"
        lines << "theorem extra_#{index} : containZeroZero [0, 0, 0] = false := by decide"
        lines << "#print axioms constraint_#{index}"
      end
      artifact.fetch("candidates").each_with_index do |candidate, i|
        outputs = candidate.fetch("outputs")
        constraints.each_with_index do |_row, k|
          lines << "theorem contain_zero_zero_#{i}_#{k} : containZeroZero #{lean_list(outputs[k])} = true := by decide"
          lines << "#print axioms contain_zero_zero_#{i}_#{k}"
        end
      end
      lines.join("\n") + "\n"
    end
  end
end
