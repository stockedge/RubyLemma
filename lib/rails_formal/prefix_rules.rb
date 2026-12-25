# frozen_string_literal: true

require "digest"
require "json"
require_relative "string_lean_proofs"
require_relative "string_candidate_ambiguity"

module RailsFormal
  module PrefixRules
    module_function

    def constraint(name, polarity)
      return unless polarity == "to"
      return "start" if name == "start_with"
      return "end" if name == "end_with"
    end

    def accepts?(affix, needle, observed)
      return false unless %w[start end].include?(affix) && needle.is_a?(String) && observed.is_a?(String)

      affix == "end" ? observed.end_with?(needle) : observed.start_with?(needle)
    end

    def compatible?(rows)
      starts = rows.select { |row| row["affix"] == "start" }.map { |row| row["needle"] }
      ends = rows.select { |row| row["affix"] == "end" }.map { |row| row["needle"] }
      prefix_chain?(starts) && prefix_chain?(ends.map(&:reverse))
    end

    def prefix_chain?(needles)
      needles.combination(2).all? { |left, right| left.start_with?(right) || right.start_with?(left) }
    end

    def longest(needles)
      needles.max_by(&:length) || ""
    end

    def witness_string(rows)
      start = longest(rows.select { |row| row["affix"] == "start" }.map { |row| row["needle"] })
      ending = longest(rows.select { |row| row["affix"] == "end" }.map { |row| row["needle"] })
      return start if ending.empty?
      return ending if start.empty?
      return start if start.end_with?(ending)
      return ending if ending.start_with?(start)

      start + ending
    end

    def witnesses(row)
      rows = Array(row["constraints"] || [row])
      observed = row["observed"]
      first = rows.all? { |item| accepts?(item["affix"], item["needle"], observed) } ? observed : witness_string(rows)
      second = witness_string(rows)
      second = "#{second}x" if second == first && rows.any? { |item| item["affix"] == "start" }
      second = "x#{second}" if second == first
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
          %w[start end].include?(row["affix"]) && row["needle"].is_a?(String) && row["observed"].is_a?(String) &&
          row["polarity"] == "to" && accepts?(row["affix"], row["needle"], row["observed"])
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      constraints = rows.group_by { |row| row["input"] }.map do |input, group|
        observed = group.map { |row| row["observed"] }.uniq
        return result.merge("status" => "contradictory_expectations", "contradiction_subset" => group) if observed.size > 1
        return result.merge("status" => "contradictory_expectations", "contradiction_subset" => group) unless compatible?(group)
        return result.merge("status" => "unsupported_input") unless group.all? { |row| accepts?(row["affix"], row["needle"], observed.first) }

        { "input" => input, "observed" => observed.first, "constraints" => group.map { |row| row.slice("affix", "needle") } }
      end
      left, right = constraints.map { |row| witnesses(row) }.transpose
      all_constraints = constraints.flat_map { |row| row.fetch("constraints") }
      global_output = witness_string(all_constraints)
      global_outputs = Array.new(constraints.length, global_output)
      candidates = [left, right, global_outputs].uniq.map do |outputs|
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

    def holds?(constraint_row, observed)
      Array(constraint_row["constraints"] || [constraint_row]).all? do |item|
        accepts?(item["affix"] || constraint_row["affix"], item["needle"] || constraint_row["needle"], observed)
      end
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
        checks = row.fetch("constraints").map do |item|
          pred = item["affix"] == "end" ? "endsWith" : "startsWith"
          "(#{pred} #{lean_string(item['needle'])} y)"
        end
        body = "if #{tests.join(' && ')} then #{checks.join(' && ')} else #{body}"
      end
      lines = [
        "import LeanRuby.CoreToRuby.Core",
        "def startsWith (needle hay : String) : Bool :=",
        "  LeanRuby.CoreToRuby.rubyStringStartsWith hay needle",
        "def endsWith (needle hay : String) : Bool :=",
        "  LeanRuby.CoreToRuby.rubyStringEndsWith hay needle",
        "def accepts_output #{params} (y : String) : Bool := #{body}"
      ]
      constraints.each_with_index do |row, index|
        row_args = names.zip(row.fetch("input")).map { |name, value| "(#{name} := (#{lean_input_literal(value)}))" }.join(" ")
        row_predicate = row.fetch("constraints").map do |item|
          pred = item["affix"] == "end" ? "endsWith" : "startsWith"
          "(#{pred} #{lean_string(item.fetch('needle'))} y)"
        end.join(" && ")
        lines << "theorem accepts_output_row_#{index} (y : String) : accepts_output #{row_args} y = (#{row_predicate}) := by simp [accepts_output]"
        lines << "#print axioms accepts_output_row_#{index}"
        row.fetch("constraints").each_with_index do |item, j|
          pred = item["affix"] == "end" ? "endsWith" : "startsWith"
          lines << "theorem constraint_#{index}_#{j} : #{pred} #{lean_string(item['needle'])} #{lean_string(row['observed'])} = true := #{StringLeanProofs.proof(pred, lean_string(item['needle']), lean_string(row['observed']), true)}"
          bad = item["affix"] == "end" ? "#{item['needle']}z" : "z#{item['needle']}"
          bad = "qq" if accepts?(item["affix"], item["needle"], bad)
          lines << "theorem rejected_#{index}_#{j} : #{pred} #{lean_string(item['needle'])} #{lean_string(bad)} = false := #{StringLeanProofs.proof(pred, lean_string(item['needle']), lean_string(bad), false)}"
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
          row.fetch("constraints").each_with_index do |item, j|
            pred = item["affix"] == "end" ? "endsWith" : "startsWith"
            lines << "theorem prefix_#{i}_#{k}_#{j} : #{pred} #{lean_string(item['needle'])} #{lean_string(outputs[k])} = true := #{StringLeanProofs.proof(pred, lean_string(item['needle']), lean_string(outputs[k]), true)}"
            lines << "#print axioms prefix_#{i}_#{k}_#{j}"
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
