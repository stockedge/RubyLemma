# frozen_string_literal: true

require "digest"
require "json"

module RailsFormal
  module IncludeLiteralStringRules
    module_function

    def needle_of(expected_members, expected_value)
      return unless expected_members.is_a?(Array) && expected_members.size == 1

      needle = expected_members.first
      return unless needle.is_a?(String)
      return if !expected_value.nil? && expected_value != needle

      needle
    end

    def constraint(name, polarity, expected_members, expected_value, observed)
      return unless polarity == "to" && %w[include assert_includes].include?(name)
      return unless observed.is_a?(Array)

      needle_of(expected_members, expected_value)
    end

    def serialized_completely?(value)
      case value
      when Integer, TrueClass, FalseClass, String, NilClass then true
      when Array then value.all? { |item| serialized_completely?(item) }
      when Hash
        return false if value.key?("unsupported_type") || value.key?("exception")
        return value["name"].is_a?(String) if value["type"] == "symbol"
        return Array(value["entries"]).all? { |entry| serialized_completely?(entry["key"]) && serialized_completely?(entry["value"]) } if value["type"] == "hash"

        value.all? { |key, item| key.is_a?(String) && serialized_completely?(item) }
      else
        false
      end
    end

    def unresolved?(observed)
      observed.is_a?(Array) && !serialized_completely?(observed)
    end

    def accepts?(observed, needle)
      serialized_completely?(observed) && holds_members?(observed, needle)
    end

    def holds_members?(observed, needle)
      needle.is_a?(String) && observed.is_a?(Array) && observed.include?(needle)
    end

    def holds?(constraint_row, observed)
      return false if unresolved?(observed)

      holds_members?(observed, constraint_row["needle"])
    end

    def extra_member(needle)
      needle == "" ? "x" : ""
    end

    def witnesses(row)
      needle = row.fetch("needle")
      observed = row["observed"]
      first = accepts?(observed, needle) ? observed : [needle]
      second = [needle, extra_member(needle)]
      second = [extra_member(needle), needle] if second == first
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
          row["needle"].is_a?(String) && row["polarity"] == "to" &&
          accepts?(row["observed"], row["needle"])
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      constraints = rows.group_by { |row| row["input"] }.map do |input, group|
        observed = group.map { |row| row["observed"] }.uniq
        needles = group.map { |row| row["needle"] }.uniq
        return result.merge("status" => "contradictory_expectations", "contradiction_subset" => group) if observed.size > 1 || needles.size > 1
        return result.merge("status" => "unsupported_input") unless accepts?(observed.first, needles.first)

        { "input" => input, "needle" => needles.first, "observed" => observed.first }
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
      return { "status" => "no_candidates_to_distinguish" } unless row

      input = row.fetch("input")
      { "status" => "distinguishing_input_found", "distinguishing_input" => input,
        "candidate_a_id" => a["id"], "candidate_b_id" => b["id"],
        "output_a" => a["eval"].call(input), "output_b" => b["eval"].call(input) }
    end

    def replay_inputs(_artifact, _random, _trials)
      []
    end

    def lean_member(item, needle)
      item == needle ? "hit" : "miss"
    end

    def lean_list(values, needle)
      "[#{Array(values).map { |item| lean_member(item, needle) }.join(', ')}]"
    end

    def lean_source(artifact)
      constraints = artifact.fetch("constraints")
      names = constraints.first.fetch("input").each_index.map { |i| "x#{i}" }
      params = names.map { |name| "(#{name} : Int)" }.join(" ")
      body = "false"
      constraints.reverse_each do |row|
        tests = names.zip(row["input"]).map { |name, value| "(#{name} == (#{value}))" }
        body = "if #{tests.join(' && ')} then anyHit y else #{body}"
      end
      lines = [
        "inductive NeedleMember where",
        "  | hit : NeedleMember",
        "  | miss : NeedleMember",
        "  deriving DecidableEq, Repr",
        "open NeedleMember",
        "def anyHit : List NeedleMember → Bool",
        "  | [] => false",
        "  | hit :: _ => true",
        "  | miss :: xs => anyHit xs",
        "def accepts_output #{params} (y : List NeedleMember) : Bool := #{body}"
      ]
      constraints.each_with_index do |row, index|
        needle = row.fetch("needle")
        extra = extra_member(needle)
        lines << "theorem constraint_#{index} : anyHit #{lean_list(row['observed'], needle)} = true := by decide"
        lines << "theorem missing_#{index} : anyHit [miss] = false := by decide"
        lines << "theorem empty_#{index} : anyHit [] = false := by decide"
        lines << "theorem with_extra_#{index} : anyHit #{lean_list([needle, extra], needle)} = true := by decide"
        lines << "theorem reversed_#{index} : anyHit #{lean_list([extra, needle], needle)} = true := by decide"
        lines << "#print axioms constraint_#{index}"
      end
      artifact.fetch("candidates").each_with_index do |candidate, i|
        outputs = candidate.fetch("outputs")
        constraints.each_with_index do |row, k|
          lines << "theorem include_literal_string_#{i}_#{k} : anyHit #{lean_list(outputs[k], row['needle'])} = true := by decide"
          lines << "#print axioms include_literal_string_#{i}_#{k}"
        end
      end
      if artifact["candidates"].size > 1
        found = distinguish(artifact)
        index = constraints.index { |row| row["input"] == found["distinguishing_input"] }
        needle = constraints.fetch(index).fetch("needle")
        lines << "theorem candidates_differ : #{lean_list(found['output_a'], needle)} ≠ #{lean_list(found['output_b'], needle)} := by decide"
        lines << "#print axioms candidates_differ"
      end
      lines.join("\n") + "\n"
    end
  end
end
