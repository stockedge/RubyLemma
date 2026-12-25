# frozen_string_literal: true

require "digest"
require "json"

module RailsFormal
  # Recovers only the predicate that the recorded range covers one integer.
  # It deliberately does not claim the concrete observed range.
  module CoverRules
    module_function

    def constraint(name, polarity, expected_value)
      return expected_value if polarity == "to" && name == "cover" && expected_value.is_a?(Integer)
    end

    def range?(observed)
      observed.is_a?(Hash) && observed["type"] == "range" &&
        observed["begin"].is_a?(Integer) && observed["end"].is_a?(Integer) &&
        [true, false].include?(observed["exclusive"])
    end

    def range_hash(begin_value, end_value, exclusive = false)
      { "type" => "range", "begin" => begin_value, "end" => end_value, "exclusive" => exclusive }
    end

    def accepts?(observed, covered)
      return false unless range?(observed) && covered.is_a?(Integer)

      observed["begin"] <= covered && (observed["exclusive"] ? covered < observed["end"] : covered <= observed["end"])
    end

    def witnesses(row)
      covered = row["covered"]
      observed = row["observed"]
      first = accepts?(observed, covered) ? observed : range_hash(covered, covered)
      second = range_hash(covered, covered)
      second = range_hash(covered - 1, covered + 1) if second == first
      [first, second]
    end

    def synthesize(rows, domain, target)
      result = { "schema_version" => 1, "kind" => "rails_formal_spec_candidate_set",
                 "domain" => domain, "target" => target, "training_examples_checked" => [],
                 "candidates" => [], "normative_approved" => false, "search_scope" => "recorded_inputs_only",
                 "output_interpretation" => "cover_predicate" }
      return result.merge("status" => "missing_example") if rows.empty?

      arity = Array(rows.first["input"]).size
      valid = arity.positive? && rows.all? do |row|
        input = row["input"]
        input.is_a?(Array) && input.size == arity && input.all?(Integer) &&
          row["covered"].is_a?(Integer) && row["polarity"] == "to" &&
          accepts?(row["observed"], row["covered"])
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      constraints = rows.group_by { |row| row["input"] }.map do |input, group|
        covered = group.map { |row| row["covered"] }.uniq
        observed = group.map { |row| row["observed"] }.uniq
        return result.merge("status" => "contradictory_expectations", "contradiction_subset" => group) if covered.size > 1
        return result.merge("status" => "unsupported_input") unless observed.size == 1 && accepts?(observed.first, covered.first)

        { "input" => input, "covered" => covered.first, "observed" => observed.first, "output" => covered.first }
      end
      left, right = constraints.map { |row| witnesses(row) }.transpose
      candidates = [left, right].map do |outputs|
        id = Digest::SHA256.hexdigest(JSON.generate([target, domain, constraints, outputs]))
        { "candidate_id" => id, "outputs" => outputs, "output_interpretation" => "cover_predicate",
          "evidence_ids" => rows.map { |row| row["evidence_id"] }, "normative_approved" => false }
      end
      result.merge("status" => "candidates_generated", "constraints" => constraints, "candidates" => candidates,
                   "surviving_candidate_ids" => candidates.map { |candidate| candidate["candidate_id"] })
    end

    def applicable?(artifact, input)
      input.is_a?(Array) && artifact.fetch("constraints").any? { |row| row["input"] == input }
    end

    def evaluators(artifact)
      return [] unless artifact && artifact["status"] == "candidates_generated"

      inputs = artifact.fetch("constraints").map { |row| row["input"] }
      artifact.fetch("candidates").map do |candidate|
        table = inputs.zip(candidate.fetch("outputs")).to_h
        { "id" => candidate["candidate_id"], "evidence_ids" => candidate["evidence_ids"],
          "output_interpretation" => "cover_predicate", "eval" => ->(input) { table.fetch(input) } }
      end
    end

    def distinguish(artifact)
      a, b = evaluators(artifact)
      return { "status" => "no_candidates_to_distinguish" } unless b

      row = artifact.fetch("constraints").find { |item| witnesses(item).uniq.size > 1 }
      input = row.fetch("input")
      { "status" => "distinguishing_input_found", "distinguishing_input" => input,
        "candidate_a_id" => a["id"], "candidate_b_id" => b["id"],
        "output_a" => a["eval"].call(input), "output_b" => b["eval"].call(input) }
    end

    def replay_inputs(_artifact, _random, _trials)
      []
    end

    def holds?(constraint_row, observed)
      accepts?(observed, constraint_row["covered"])
    end

    def lean_int(value)
      value.negative? ? "(#{value})" : value.to_s
    end

    def lean_covers(range, covered)
      exclusive = range["exclusive"] ? "true" : "false"
      "covers #{lean_int(range['begin'])} #{lean_int(range['end'])} #{lean_int(covered)} #{exclusive}"
    end

    def lean_range(range)
      exclusive = range["exclusive"] ? "true" : "false"
      "(#{lean_int(range['begin'])}, #{lean_int(range['end'])}, #{exclusive})"
    end

    def lean_source(artifact)
      constraints = artifact.fetch("constraints")
      names = constraints.first.fetch("input").each_index.map { |index| "x#{index}" }
      params = names.map { |name| "(#{name} : Int)" }.join(" ")
      body = "false"
      constraints.reverse_each do |row|
        tests = names.zip(row.fetch("input")).map { |name, value| "decide (#{name} = (#{lean_int(value)}))" }
        body = "if #{tests.join(' && ')} then covers y.1 y.2.1 #{lean_int(row['covered'])} y.2.2 else #{body}"
      end
      lines = [
        "def covers (b e n : Int) (exclusive : Bool) : Bool :=",
        "  decide (b ≤ n) && (if exclusive then decide (n < e) else decide (n ≤ e))",
        "def accepts_output #{params} (y : Int × Int × Bool) : Bool := #{body}"
      ]
      constraints.each_with_index do |row, index|
        args = row.fetch("input").map { |value| lean_int(value) }.join(" ")
        observed = row.fetch("observed")
        miss = range_hash(row["covered"] + 1, row["covered"] + 2)
        exclusive_end = range_hash(row["covered"] - 1, row["covered"], true)
        lines << "theorem constraint_#{index} : #{lean_covers(observed, row['covered'])} = true := by decide"
        lines << "theorem uncovered_#{index} : #{lean_covers(miss, row['covered'])} = false := by decide"
        lines << "theorem exclusive_end_#{index} : #{lean_covers(exclusive_end, row['covered'])} = false := by decide"
        lines << "theorem cover_#{index} : accepts_output #{args} #{lean_range(observed)} = true := by decide"
        lines << "#print axioms constraint_#{index}"
        lines << "#print axioms uncovered_#{index}"
        lines << "#print axioms exclusive_end_#{index}"
        lines << "#print axioms cover_#{index}"
      end
      artifact.fetch("candidates").each_with_index do |candidate, i|
        outputs = candidate.fetch("outputs")
        constraints.each_with_index do |row, k|
          args = row.fetch("input").map { |value| lean_int(value) }.join(" ")
          lines << "theorem cover_#{i}_#{k} : accepts_output #{args} #{lean_range(outputs[k])} = true := by decide"
          lines << "#print axioms cover_#{i}_#{k}"
        end
      end
      if artifact["candidates"].size > 1
        found = distinguish(artifact)
        lines << "theorem candidates_differ : #{lean_range(found['output_a'])} ≠ #{lean_range(found['output_b'])} := by decide"
        lines << "#print axioms candidates_differ"
      end
      lines.join("\n") + "\n"
    end
  end
end
