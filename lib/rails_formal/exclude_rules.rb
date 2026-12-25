# frozen_string_literal: true

require "digest"
require "json"
require_relative "include_rules"

module RailsFormal
  module ExcludeRules
    module_function

    def constraint(name, polarity, expected_members, expected_value)
      rspec = name == "include" && polarity == "not_to"
      minitest = name == "refute_includes"
      return unless rspec || minitest

      IncludeRules.members_of(expected_members, expected_value)
    end

    def accepts?(excluded, observed)
      IncludeRules.integer_array?(excluded) && IncludeRules.integer_array?(observed) &&
        excluded.none? { |member| observed.include?(member) }
    end

    def witnesses(row)
      observed = row["observed"]
      excluded = row.fetch("excluded")
      first = accepts?(excluded, observed) ? observed : []
      second = []
      second = [IncludeRules.extra_member(excluded)] if second == first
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
        input.is_a?(Array) && input.size == arity && input.all?(Integer) &&
          IncludeRules.integer_array?(row["excluded"]) && !row["excluded"].empty? &&
          IncludeRules.integer_array?(row["observed"]) && accepts?(row["excluded"], row["observed"])
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      constraints = rows.group_by { |row| row["input"] }.map do |input, group|
        excluded = group.flat_map { |row| row["excluded"] }.uniq
        observed = group.map { |row| row["observed"] }.uniq
        return result.merge("status" => "contradictory_expectations", "contradiction_subset" => group) if observed.size > 1
        return result.merge("status" => "unsupported_input") unless accepts?(excluded, observed.first)

        { "input" => input, "excluded" => excluded, "observed" => observed.first }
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
        body = "if #{tests.join(' && ')} then excludesAll #{lean_list(row['excluded'])} y else #{body}"
      end
      lines = [
        "def memInt (x : Int) : List Int → Bool",
        "  | [] => false",
        "  | y :: ys => x == y || memInt x ys",
        "def excludesAll (need observed : List Int) : Bool :=",
        "  need.all (fun x => !(memInt x observed))",
        "def accepts_output #{params} (y : List Int) : Bool := #{body}"
      ]
      constraints.each_with_index do |row, index|
        lines << "theorem constraint_#{index} : excludesAll #{lean_list(row['excluded'])} #{lean_list(row['observed'])} = true := by decide"
        lines << "theorem present_member_#{index} : excludesAll #{lean_list(row['excluded'])} #{lean_list(row['excluded'])} = false := by decide"
        lines << "#print axioms constraint_#{index}"
      end
      artifact.fetch("candidates").each_with_index do |candidate, i|
        outputs = candidate.fetch("outputs")
        constraints.each_with_index do |row, k|
          lines << "theorem exclude_#{i}_#{k} : excludesAll #{lean_list(row['excluded'])} #{lean_list(outputs[k])} = true := by decide"
          lines << "#print axioms exclude_#{i}_#{k}"
        end
      end
      if artifact["candidates"].size > 1
        found = distinguish(artifact)
        lines << "theorem candidates_differ : #{lean_list(found['output_a'])} ≠ #{lean_list(found['output_b'])} := by decide"
        lines << "#print axioms candidates_differ"
      end
      lines.join("\n") + "\n"
    end
  end
end
