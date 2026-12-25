# frozen_string_literal: true

require "digest"
require "json"
require_relative "include_literal_string_rules"

module RailsFormal
  module IncludeLiteralIntStringRules
    module_function

    def members_of(expected_members, expected_value)
      return unless expected_members.is_a?(Array) && expected_members.size == 2

      integers = expected_members.select { |member| member.is_a?(Integer) }
      strings = expected_members.select { |member| member.is_a?(String) }
      return unless integers.size == 1 && strings.size == 1
      return if !expected_value.nil? && expected_value != expected_members

      { "literal" => integers.first, "needle" => strings.first }
    end

    def constraint(name, polarity, expected_members, expected_value, observed)
      return unless polarity == "to" && name == "include"
      return unless observed.is_a?(Array)

      members_of(expected_members, expected_value)
    end

    def extras_allowed_integer_member?(observed, literal)
      literal.is_a?(Integer) && serialized_completely?(observed) && observed.is_a?(Array) && observed.include?(literal)
    end

    def combine_singleton_int_string_expectations(expectations)
      return expectations unless expectations.is_a?(Array) && expectations.any?
      return expectations unless expectations.all? do |exp|
        exp["include_singleton_integer"].is_a?(Integer) || exp["include_literal_string"].is_a?(String)
      end
      return expectations unless expectations.any? { |exp| exp["include_singleton_integer"].is_a?(Integer) }
      return expectations unless expectations.any? { |exp| exp["include_literal_string"].is_a?(String) }

      mixed_by_input = {}
      expectations.group_by { |exp| exp.dig("operation", "args") }.each do |input, group|
        return expectations unless input.is_a?(Array) && input.all?(Integer)
        observed = group.flat_map { |exp| Array(exp["runtime_evidence"]).map { |event| event["observed_value"] } }.uniq
        literals = group.filter_map { |exp| exp["include_singleton_integer"] }.uniq
        needles = group.filter_map { |exp| exp["include_literal_string"] }.uniq
        return expectations unless observed.size == 1 && literals.size == 1 && needles.size == 1
        return expectations unless accepts?(observed.first, literals.first, needles.first)

        mixed_by_input[input] = { "literal" => literals.first, "needle" => needles.first }
      end

      expectations.map do |exp|
        rewritten = exp.merge("include_literal_int_string" => mixed_by_input.fetch(exp.dig("operation", "args")))
        rewritten.delete("include_singleton_integer")
        rewritten.delete("include_literal_string")
        rewritten
      end
    end

    def combine_singleton_int_string_rows(rows)
      return rows unless rows.is_a?(Array) && rows.any?
      return rows unless rows.all? do |row|
        row["include_singleton_integer"].is_a?(Integer) || (row["include_literal_string"] && row["needle"].is_a?(String))
      end
      return rows unless rows.any? { |row| row["include_singleton_integer"].is_a?(Integer) }
      return rows unless rows.any? { |row| row["include_literal_string"] && row["needle"].is_a?(String) }

      mixed_by_input = {}
      rows.group_by { |row| row["input"] }.each do |input, group|
        observed = group.map { |row| row["observed"] }.uniq
        literals = group.filter_map { |row| row["include_singleton_integer"] }.uniq
        needles = group.filter_map { |row| row["needle"] if row["include_literal_string"] }.uniq
        return rows unless observed.size == 1 && literals.size == 1 && needles.size == 1
        return rows unless accepts?(observed.first, literals.first, needles.first)

        mixed_by_input[input] = { "literal" => literals.first, "needle" => needles.first }
      end

      rows.map do |row|
        mixed = mixed_by_input.fetch(row["input"])
        rewritten = row.merge("output" => [mixed["literal"], mixed["needle"]],
                              "literal" => mixed["literal"], "needle" => mixed["needle"],
                              "include_literal_int_string" => true)
        rewritten.delete("include_singleton_integer")
        rewritten.delete("include_literal_string")
        rewritten
      end
    end

    def drop_uncombined_singleton_integers(items, key)
      return items unless items.is_a?(Array)

      items.reject { |item| item[key].is_a?(Integer) }
    end

    def serialized_completely?(value)
      IncludeLiteralStringRules.serialized_completely?(value)
    end

    def unresolved?(observed)
      IncludeLiteralStringRules.unresolved?(observed)
    end

    def holds_members?(observed, literal, needle)
      literal.is_a?(Integer) && needle.is_a?(String) && observed.is_a?(Array) &&
        observed.include?(literal) && observed.include?(needle)
    end

    def accepts?(observed, literal, needle)
      serialized_completely?(observed) && holds_members?(observed, literal, needle)
    end

    def holds?(constraint_row, observed)
      return false if unresolved?(observed)

      holds_members?(observed, constraint_row["literal"], constraint_row["needle"])
    end

    def extra_member(needle)
      needle == "" ? "x" : ""
    end

    def witnesses(row)
      literal = row.fetch("literal")
      needle = row.fetch("needle")
      observed = row["observed"]
      first = accepts?(observed, literal, needle) ? observed : [literal, needle]
      second = [literal, needle, extra_member(needle)]
      second = [needle, literal, extra_member(needle)] if second == first
      second = [needle, literal] if lean_list(first, literal, needle) == lean_list(second, literal, needle)
      second = [literal, needle] if lean_list(first, literal, needle) == lean_list(second, literal, needle)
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
          row["literal"].is_a?(Integer) && row["needle"].is_a?(String) &&
          row["polarity"] == "to" && accepts?(row["observed"], row["literal"], row["needle"])
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      constraints = rows.group_by { |row| row["input"] }.map do |input, group|
        observed = group.map { |row| row["observed"] }.uniq
        literals = group.map { |row| row["literal"] }.uniq
        needles = group.map { |row| row["needle"] }.uniq
        if observed.size > 1 || literals.size > 1 || needles.size > 1
          return result.merge("status" => "contradictory_expectations", "contradiction_subset" => group)
        end
        return result.merge("status" => "unsupported_input") unless accepts?(observed.first, literals.first, needles.first)

        { "input" => input, "literal" => literals.first, "needle" => needles.first, "observed" => observed.first }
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

    def lean_member(item, literal, needle)
      return "intLit" if item == literal
      return "strLit" if item == needle

      "other"
    end

    def lean_list(values, literal, needle)
      "[#{Array(values).map { |item| lean_member(item, literal, needle) }.join(', ')}]"
    end

    def lean_source(artifact)
      constraints = artifact.fetch("constraints")
      names = constraints.first.fetch("input").each_index.map { |i| "x#{i}" }
      params = names.map { |name| "(#{name} : Int)" }.join(" ")
      body = "false"
      constraints.reverse_each do |row|
        tests = names.zip(row["input"]).map { |name, value| "(#{name} == (#{value}))" }
        body = "if #{tests.join(' && ')} then (anyIntLit y && anyStrLit y) else #{body}"
      end
      lines = [
        "inductive IntOrStrMember where",
        "  | intLit : IntOrStrMember",
        "  | strLit : IntOrStrMember",
        "  | other : IntOrStrMember",
        "  deriving DecidableEq, Repr",
        "open IntOrStrMember",
        "def anyIntLit : List IntOrStrMember → Bool",
        "  | [] => false",
        "  | intLit :: _ => true",
        "  | _ :: xs => anyIntLit xs",
        "def anyStrLit : List IntOrStrMember → Bool",
        "  | [] => false",
        "  | strLit :: _ => true",
        "  | _ :: xs => anyStrLit xs",
        "def accepts_output #{params} (y : List IntOrStrMember) : Bool := #{body}"
      ]
      constraints.each_with_index do |row, index|
        literal = row.fetch("literal")
        needle = row.fetch("needle")
        extra = extra_member(needle)
        present = lean_list(row["observed"], literal, needle)
        missing_str = lean_list([literal], literal, needle)
        missing_int = lean_list([needle], literal, needle)
        with_extra = lean_list([literal, needle, extra], literal, needle)
        reversed = lean_list([needle, literal], literal, needle)
        lines << "theorem constraint_#{index} : (anyIntLit #{present} && anyStrLit #{present}) = true := by decide"
        lines << "theorem missing_string_#{index} : (anyIntLit #{missing_str} && anyStrLit #{missing_str}) = false := by decide"
        lines << "theorem missing_integer_#{index} : (anyIntLit #{missing_int} && anyStrLit #{missing_int}) = false := by decide"
        lines << "theorem empty_#{index} : (anyIntLit [] && anyStrLit []) = false := by decide"
        lines << "theorem with_extra_#{index} : (anyIntLit #{with_extra} && anyStrLit #{with_extra}) = true := by decide"
        lines << "theorem reversed_#{index} : (anyIntLit #{reversed} && anyStrLit #{reversed}) = true := by decide"
        lines << "#print axioms constraint_#{index}"
      end
      artifact.fetch("candidates").each_with_index do |candidate, i|
        outputs = candidate.fetch("outputs")
        constraints.each_with_index do |row, k|
          encoded = lean_list(outputs[k], row.fetch("literal"), row.fetch("needle"))
          lines << "theorem include_literal_int_string_#{i}_#{k} : (anyIntLit #{encoded} && anyStrLit #{encoded}) = true := by decide"
          lines << "#print axioms include_literal_int_string_#{i}_#{k}"
        end
      end
      if artifact["candidates"].size > 1
        found = distinguish(artifact)
        index = constraints.index { |row| row["input"] == found["distinguishing_input"] }
        row = constraints.fetch(index)
        lines << "theorem candidates_differ : #{lean_list(found['output_a'], row['literal'], row['needle'])} ≠ #{lean_list(found['output_b'], row['literal'], row['needle'])} := by decide"
        lines << "#print axioms candidates_differ"
      end
      lines.join("\n") + "\n"
    end
  end
end
