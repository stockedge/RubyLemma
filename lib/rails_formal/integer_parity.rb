# frozen_string_literal: true

require "digest"
require "json"

module RailsFormal
  module IntegerParity
    module_function

    def constraint(name, polarity)
      case [name, polarity]
      when ["be_odd", "to"], ["be_even", "not_to"] then "odd"
      when ["be_even", "to"], ["be_odd", "not_to"] then "even"
      end
    end

    def pinned_conflict?(parity_rows, pinned_rows)
      parity_rows.any? do |parity_row|
        pinned_rows.any? do |pinned|
          pinned["input"] == parity_row["input"] && pinned["output"].is_a?(Integer) &&
            !accepts?(parity_row["parity"] || parity_row["output"], pinned["output"])
        end
      end
    end

    def synthesize(rows, domain, target)
      result = { "schema_version" => 1, "kind" => "rails_formal_spec_candidate_set",
                 "domain" => domain, "target" => target, "training_examples_checked" => [],
                 "candidates" => [], "normative_approved" => false, "search_scope" => "recorded_integer_inputs_only" }
      return result.merge("status" => "missing_example") if rows.empty?

      arity = Array(rows.first["input"]).size
      valid = arity.positive? && rows.all? do |row|
        input = row["input"]
        input.is_a?(Array) && input.size == arity && input.all?(Integer) &&
          %w[odd even].include?(row["output"]) && row["observed"].is_a?(Integer) &&
          row["polarity"] == "to" && accepts?(row["output"], row["observed"])
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      constraints = rows.group_by { |row| row["input"] }.map do |input, group|
        parities = group.map { |row| row["output"] }.uniq
        return result.merge("status" => "contradictory_expectations", "contradiction_subset" => group) if parities.size > 1

        { "input" => input, "parity" => parities.first, "observed" => group.first["observed"] }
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

    def witnesses(row)
      observed = row["observed"]
      first = accepts?(row["parity"], observed) ? observed : (row["parity"] == "odd" ? 1 : 0)
      [first, first + 2]
    end

    def accepts?(parity, output)
      output.is_a?(Integer) && (parity == "odd" ? output.odd? : output.even?)
    end

    def applicable?(artifact, input)
      input.is_a?(Array) && input.all?(Integer) && artifact.fetch("constraints").any? { |row| row["input"] == input }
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
      a, b = evaluators(artifact)
      return { "status" => "no_candidates_to_distinguish" } unless b

      row = artifact.fetch("constraints").find { |item| witnesses(item.merge("observed" => a["eval"].call(item["input"]))).uniq.size > 1 }
      input = row.fetch("input")
      { "status" => "distinguishing_input_found", "distinguishing_input" => input,
        "candidate_a_id" => a["id"], "candidate_b_id" => b["id"],
        "output_a" => a["eval"].call(input), "output_b" => b["eval"].call(input) }
    end

    def replay_inputs(_artifact, _random, _trials)
      []
    end

    def lean_args(input)
      input.map { |value| "(#{value})" }.join(" ")
    end

    def lean_source(artifact)
      constraints = artifact.fetch("constraints")
      names = constraints.first.fetch("input").each_index.map { |i| "x#{i}" }
      params = names.map { |name| "(#{name} : Int)" }.join(" ")
      body = "false"
      constraints.reverse_each do |row|
        tests = names.zip(row["input"]).map { |name, value| "(#{name} == (#{value}))" }
        check = row["parity"] == "odd" ? "(y % 2 != 0)" : "(y % 2 == 0)"
        body = "if #{tests.join(' && ')} then #{check} else #{body}"
      end
      lines = ["def accepts_output #{params} (y : Int) : Bool := #{body}"]
      constraints.each_with_index do |row, index|
        pred = row["parity"] == "odd" ? "y % 2 ≠ 0" : "y % 2 = 0"
        lines << "theorem constraint_#{index} (y : Int) : accepts_output #{lean_args(row['input'])} y = true ↔ #{pred} := by"
        lines << "  simp [accepts_output]"
        lines << "#print axioms constraint_#{index}"
      end
      artifact.fetch("candidates").each_with_index do |candidate, i|
        outputs = candidate.fetch("outputs")
        expr = "(#{outputs.last})"
        (constraints.length - 2).downto(0) do |j|
          tests = names.zip(constraints[j]["input"]).map { |name, value| "(#{name} == (#{value}))" }
          expr = "if #{tests.join(' && ')} then (#{outputs[j]}) else #{expr}"
        end
        lines << "def candidate_#{i} #{params} : Int := #{expr}"
        constraints.each_with_index do |row, k|
          pred = row["parity"] == "odd" ? "% 2 ≠ 0" : "% 2 = 0"
          lines << "theorem parity_#{i}_#{k} : candidate_#{i} #{lean_args(row['input'])} #{pred} := by decide"
          lines << "#print axioms parity_#{i}_#{k}"
        end
      end
      if artifact["candidates"].size > 1
        args = lean_args(distinguish(artifact).fetch("distinguishing_input"))
        lines << "theorem candidates_differ : candidate_0 #{args} ≠ candidate_1 #{args} := by decide"
        lines << "#print axioms candidates_differ"
      end
      lines.join("\n") + "\n"
    end
  end
end
