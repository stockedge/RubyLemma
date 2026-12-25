# frozen_string_literal: true

require "digest"
require "json"
require_relative "string_lean_proofs"
require_relative "string_candidate_ambiguity"
require_relative "substring_rules"

module RailsFormal
  module ExcludeSubstringRules
    module_function

    def constraint(name, polarity, expected_members, expected_value, observed)
      rspec = name == "include" && polarity == "not_to"
      minitest = name == "refute_includes"
      return unless rspec || minitest
      return unless observed.is_a?(String)

      needle = expected_value
      needle = expected_members.first if needle.nil? && expected_members.is_a?(Array) && expected_members.size == 1
      needle.is_a?(String) && !needle.empty? ? needle : nil
    end

    def accepts?(needle, observed)
      needle.is_a?(String) && observed.is_a?(String) && !observed.include?(needle)
    end

    def needles_of(row)
      Array(row["needles"] || [row["needle"]]).compact
    end

    def holds?(constraint_row, observed)
      needles_of(constraint_row).all? { |needle| accepts?(needle, observed) }
    end

    def witnesses(row)
      observed = row["observed"]
      first = holds?(row, observed) ? observed : ""
      second = ""
      if second == first
        second = "x"
        second = "y" if needles_of(row).any? { |needle| second.include?(needle) }
      end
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
        input.is_a?(Array) && input.size == arity && serializable_input?(input) &&
          input.map { |value| lean_input_type(value) } == Array(rows.first["input"]).map { |value| lean_input_type(value) } &&
          row["needle"].is_a?(String) && !row["needle"].empty? && row["observed"].is_a?(String) &&
          row["polarity"] == "to" && accepts?(row["needle"], row["observed"])
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      constraints = rows.group_by { |row| row["input"] }.map do |input, group|
        observed = group.map { |row| row["observed"] }.uniq
        return result.merge("status" => "contradictory_expectations", "contradiction_subset" => group) if observed.size > 1
        return result.merge("status" => "unsupported_input") unless group.all? { |row| accepts?(row["needle"], observed.first) }

        { "input" => input, "observed" => observed.first, "needles" => group.map { |row| row["needle"] }.uniq }
      end
      left, right = constraints.map { |row| witnesses(row) }.transpose
      global_output = ""
      global_outputs = Array.new(constraints.length, global_output) if constraints.all? { |row| holds?(row, global_output) }
      candidates = [left, right, global_outputs].compact.uniq.map do |outputs|
        output_mode = outputs.uniq.one? ? "constant_output" : "recorded_input_lookup"
        id = Digest::SHA256.hexdigest(JSON.generate([target, domain, constraints, outputs, output_mode]))
        { "candidate_id" => id, "outputs" => outputs, "evidence_ids" => rows.map { |row| row["evidence_id"] },
          "output_mode" => output_mode,
          "normative_approved" => false }
      end
      result.merge("status" => "candidates_generated", "constraints" => constraints, "candidates" => candidates,
                   "surviving_candidate_ids" => candidates.map { |c| c["candidate_id"] },
                   "search_scope" => "recorded_input_lookup_plus_constant_output_hypotheses",
                   "candidate_space_complete" => false,
                   "ambiguity" => StringCandidateAmbiguity.for_recorded_inputs(constraints, candidates))
    end

    def serializable_input?(input)
      input.all? { |value| lean_input_type(value) }
    end

    def lean_input_type(value)
      return "Int" if value.is_a?(Integer)
      return "String" if value.is_a?(String)
      return "Bool" if value == true || value == false

      nil
    end

    def lean_input_literal(value)
      value.is_a?(String) ? value.inspect : value.to_s
    end

    def applicable?(artifact, input)
      return false unless input.is_a?(Array) && serializable_input?(input)

      schema = artifact.fetch("constraints").first.fetch("input").map { |value| lean_input_type(value) }
      return false unless input.map { |value| lean_input_type(value) } == schema

      artifact.fetch("candidates").any? { |candidate| candidate["output_mode"] == "constant_output" } ||
        artifact.fetch("constraints").any? { |row| row["input"] == input }
    end

    def evaluators(artifact)
      return [] unless artifact && %w[candidates_generated holdout_inconclusive].include?(artifact["status"])

      inputs = artifact.fetch("constraints").map { |row| row["input"] }
      artifact.fetch("candidates").map do |candidate|
        table = inputs.zip(candidate.fetch("outputs")).to_h
        evaluator = if candidate["output_mode"] == "constant_output"
                      ->(_input) { candidate.fetch("outputs").first }
                    else
                      ->(input) { table[input] }
                    end
        { "id" => candidate["candidate_id"], "evidence_ids" => candidate["evidence_ids"], "eval" => evaluator }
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

    def lean_string(value)
      value.inspect
    end

    def lean_source(artifact)
      constraints = artifact.fetch("constraints")
      names = constraints.first.fetch("input").each_index.map { |i| "x#{i}" }
      params = names.zip(constraints.first.fetch("input")).map { |name, value| "(#{name} : #{lean_input_type(value)})" }.join(" ")
      body = "false"
      constraints.reverse_each do |row|
        tests = names.zip(row["input"]).map { |name, value| "(#{name} == (#{lean_input_literal(value)}))" }
        checks = row.fetch("needles").map { |needle| "(excludes #{lean_string(needle)} y)" }
        body = "if #{tests.join(' && ')} then #{checks.join(' && ')} else #{body}"
      end
      lines = [
        "import LeanRuby.CoreToRuby.Core",
        "def contains (needle hay : String) : Bool :=",
        "  LeanRuby.CoreToRuby.rubyStringContains hay needle",
        "def excludes (needle hay : String) : Bool :=",
        "  !(contains needle hay)",
        "def accepts_output #{params} (y : String) : Bool := #{body}"
      ]
      constraints.each_with_index do |row, index|
        row_args = names.zip(row.fetch("input")).map { |name, value| "(#{name} := (#{lean_input_literal(value)}))" }.join(" ")
        row_predicate = row.fetch("needles").map { |needle| "(excludes #{lean_string(needle)} y)" }.join(" && ")
        lines << "theorem accepts_output_row_#{index} (y : String) : accepts_output #{row_args} y = (#{row_predicate}) := by simp [accepts_output]"
        lines << "#print axioms accepts_output_row_#{index}"
        row.fetch("needles").each_with_index do |needle, j|
          lines << "theorem constraint_#{index}_#{j} : excludes #{lean_string(needle)} #{lean_string(row['observed'])} = true := #{StringLeanProofs.proof('contains', lean_string(needle), lean_string(row['observed']), true, negated: true)}"
          lines << "theorem present_#{index}_#{j} : excludes #{lean_string(needle)} #{lean_string(needle)} = false := #{StringLeanProofs.proof('contains', lean_string(needle), lean_string(needle), false, negated: true)}"
          lines << "#print axioms constraint_#{index}_#{j}"
        end
      end
      artifact.fetch("candidates").each_with_index do |candidate, i|
        if candidate["output_mode"] == "constant_output"
          lines << "def candidate_#{i} #{params} : String := #{lean_string(candidate.fetch('outputs').first)}"
          lines << "theorem candidate_#{i}_total #{params} : candidate_#{i} #{names.join(' ')} = #{lean_string(candidate.fetch('outputs').first)} := rfl"
          lines << "#print axioms candidate_#{i}_total"
        end
        outputs = candidate.fetch("outputs")
        constraints.each_with_index do |row, k|
          row.fetch("needles").each_with_index do |needle, j|
            lines << "theorem exclude_substr_#{i}_#{k}_#{j} : excludes #{lean_string(needle)} #{lean_string(outputs[k])} = true := #{StringLeanProofs.proof('contains', lean_string(needle), lean_string(outputs[k]), true, negated: true)}"
            lines << "#print axioms exclude_substr_#{i}_#{k}_#{j}"
          end
        end
      end
      if artifact["candidates"].size > 1
        found = distinguish(artifact)
        lines << "theorem candidates_differ : #{lean_string(found['output_a'])} ≠ #{lean_string(found['output_b'])} := by decide"
        lines << "#print axioms candidates_differ"
      end
      lines.join("\n") + "\n"
    end
  end
end
