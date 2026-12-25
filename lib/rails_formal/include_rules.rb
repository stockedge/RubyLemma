# frozen_string_literal: true

require "digest"
require "json"
require_relative "lookup_rules"

module RailsFormal
  module IncludeRules
    module_function

    def integer_array?(value)
      value.is_a?(Array) && value.all?(Integer)
    end

    def members_of(expected_members, expected_value)
      members = expected_members
      members = expected_value if members.nil?
      members = [members] unless members.is_a?(Array)
      integer_array?(members) && !members.empty? ? members : nil
    end

    def accepts?(members, observed)
      integer_array?(members) && integer_array?(observed) && members.all? { |member| observed.include?(member) }
    end

    def extra_member(members)
      candidate = 0
      candidate += 1 while members.include?(candidate)
      candidate
    end

    def witnesses(row)
      members = row.fetch("members")
      observed = row["observed"]
      first = accepts?(members, observed) ? observed : members
      [first, members + [extra_member(members)]]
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
          integer_array?(row["members"]) && !row["members"].empty? && integer_array?(row["observed"]) &&
          row["polarity"] == "to" && accepts?(row["members"], row["observed"])
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      constraints = rows.group_by { |row| row["input"] }.map do |input, group|
        members = group.flat_map { |row| row["members"] }.uniq
        observed = group.map { |row| row["observed"] }.uniq
        return result.merge("status" => "contradictory_expectations", "contradiction_subset" => group) if observed.size > 1
        return result.merge("status" => "unsupported_input") unless accepts?(members, observed.first)

        { "input" => input, "members" => members, "observed" => observed.first }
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

    def lean_args(input)
      input.map { |value| value.is_a?(Integer) ? "(#{value})" : JSON.generate(value) }.join(" ")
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
        check = "containsAll #{lean_list(row['members'])} y"
        body = "if #{tests.join(' && ')} then #{check} else #{body}"
      end
      lines = [
        "def memInt (x : Int) : List Int → Bool",
        "  | [] => false",
        "  | y :: ys => x == y || memInt x ys",
        "def containsAll (need observed : List Int) : Bool :=",
        "  need.all (fun x => memInt x observed)",
        "def accepts_output #{params} (y : List Int) : Bool := #{body}"
      ]
      constraints.each_with_index do |row, index|
        lines << "theorem constraint_#{index} : containsAll #{lean_list(row['members'])} #{lean_list(row['observed'])} = true := by decide"
        lines << "theorem missing_member_#{index} : containsAll #{lean_list(row['members'])} #{lean_list(row['members'][0...-1])} = false := by decide" unless row["members"].empty?
        lines << "#print axioms constraint_#{index}"
      end
      artifact.fetch("candidates").each_with_index do |candidate, i|
        outputs = candidate.fetch("outputs")
        constraints.each_with_index do |row, k|
          lines << "theorem include_#{i}_#{k} : containsAll #{lean_list(row['members'])} #{lean_list(outputs[k])} = true := by decide"
          lines << "#print axioms include_#{i}_#{k}"
        end
      end
      if artifact["candidates"].size > 1
        args = lean_args(distinguish(artifact).fetch("distinguishing_input"))
        left = artifact["candidates"][0]["outputs"][constraints.index { |row| row["input"] == distinguish(artifact)["distinguishing_input"] }]
        right = artifact["candidates"][1]["outputs"][constraints.index { |row| row["input"] == distinguish(artifact)["distinguishing_input"] }]
        lines << "theorem candidates_differ : #{lean_list(left)} ≠ #{lean_list(right)} := by decide"
        lines << "#print axioms candidates_differ"
      end
      lines.join("\n") + "\n"
    end
  end
end
