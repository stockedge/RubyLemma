# frozen_string_literal: true

require "digest"
require "json"
require_relative "include_literal_symbol_rules"

module RailsFormal
  module IncludeLiteralSymbolsRules
    module_function

    def needles_of(expected_members, expected_value)
      return unless expected_members.is_a?(Array) && expected_members.size >= 2
      return unless expected_members.all? { |member| IncludeLiteralSymbolRules.symbol?(member) }
      return unless expected_members.uniq.size == expected_members.size
      return if !expected_value.nil? && expected_value != expected_members && expected_value != expected_members.first

      expected_members
    end

    def combined_singleton_needles_by_input(groups)
      return unless groups.is_a?(Hash) && groups.any?

      needles_by_input = {}
      groups.each do |input, needles_and_observed|
        return unless input.is_a?(Array) && input.all?(Integer)
        needles = needles_and_observed.map(&:first)
        observed = needles_and_observed.map(&:last).uniq
        return unless observed.size == 1 && observed.first.is_a?(Array)
        return unless needles.all? { |needle| IncludeLiteralSymbolRules.symbol?(needle) }

        needles_by_input[input] = needles.uniq
      end
      return unless needles_by_input.values.all? { |needles| needles.size >= 2 }

      needles_by_input
    end

    def combine_singleton_symbol_expectations(expectations)
      return expectations unless expectations.is_a?(Array) && expectations.any? &&
                                 expectations.all? { |exp| IncludeLiteralSymbolRules.symbol?(exp["include_literal_symbol"]) }

      groups = expectations.group_by { |exp| exp.dig("operation", "args") }.transform_values do |group|
        group.map do |exp|
          observed = Array(exp["runtime_evidence"]).map { |event| event["observed_value"] }.uniq
          [exp["include_literal_symbol"], observed.size == 1 ? observed.first : nil]
        end
      end
      needles_by_input = combined_singleton_needles_by_input(groups)
      return expectations unless needles_by_input

      expectations.map do |exp|
        rewritten = exp.merge("include_literal_symbols" => needles_by_input.fetch(exp.dig("operation", "args")))
        rewritten.delete("include_literal_symbol")
        rewritten
      end
    end

    def combine_singleton_symbol_rows(rows)
      return rows unless rows.is_a?(Array) && rows.any? &&
                         rows.all? { |row| row["include_literal_symbol"] && IncludeLiteralSymbolRules.symbol?(row["needle"]) }

      groups = rows.group_by { |row| row["input"] }.transform_values do |group|
        group.map { |row| [row["needle"], row["observed"]] }
      end
      needles_by_input = combined_singleton_needles_by_input(groups)
      return rows unless needles_by_input

      rows.map do |row|
        rewritten = row.merge("output" => needles_by_input.fetch(row["input"]),
                              "needles" => needles_by_input.fetch(row["input"]),
                              "include_literal_symbols" => true)
        rewritten.delete("needle")
        rewritten.delete("include_literal_symbol")
        rewritten
      end
    end

    def constraint(name, polarity, expected_members, expected_value, observed)
      return unless polarity == "to" && %w[include].include?(name)
      return unless observed.is_a?(Array)

      needles_of(expected_members, expected_value)
    end

    def serialized_completely?(value)
      IncludeLiteralStringRules.serialized_completely?(value)
    end

    def unresolved?(observed)
      IncludeLiteralStringRules.unresolved?(observed)
    end

    def holds_members?(observed, needles)
      needles.is_a?(Array) && needles.size >= 2 && needles.all? { |needle| IncludeLiteralSymbolRules.symbol?(needle) } &&
        observed.is_a?(Array) && needles.all? { |needle| observed.include?(needle) }
    end

    def accepts?(observed, needles)
      serialized_completely?(observed) && holds_members?(observed, needles)
    end

    def holds?(constraint_row, observed)
      return false if unresolved?(observed)

      holds_members?(observed, constraint_row["needles"])
    end

    def extra_member(needles)
      names = needles.map { |needle| needle.fetch("name") }
      candidate = ""
      candidate = "x" if names.include?(candidate)
      candidate = "y" if names.include?(candidate)
      IncludeLiteralSymbolRules.tagged(candidate)
    end

    def lean_member(item, needles)
      index = needles.index(item)
      index.nil? ? "miss" : "hit#{index}"
    end

    def lean_list(values, needles)
      "[#{Array(values).map { |item| lean_member(item, needles) }.join(', ')}]"
    end

    def witnesses(row)
      needles = row.fetch("needles")
      observed = row["observed"]
      first = accepts?(observed, needles) ? observed : needles
      second = needles
      second = needles + [extra_member(needles)] if lean_list(first, needles) == lean_list(second, needles)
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
          row["needles"].is_a?(Array) && row["needles"].size >= 2 &&
          row["needles"].all? { |needle| IncludeLiteralSymbolRules.symbol?(needle) } &&
          row["polarity"] == "to" && accepts?(row["observed"], row["needles"])
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      constraints = rows.group_by { |row| row["input"] }.map do |input, group|
        observed = group.map { |row| row["observed"] }.uniq
        needles = group.map { |row| row["needles"] }.uniq
        return result.merge("status" => "contradictory_expectations", "contradiction_subset" => group) if observed.size > 1 || needles.size > 1
        return result.merge("status" => "unsupported_input") unless accepts?(observed.first, needles.first)

        { "input" => input, "needles" => needles.first, "observed" => observed.first }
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

    def lean_source(artifact)
      constraints = artifact.fetch("constraints")
      needles = constraints.first.fetch("needles")
      names = constraints.first.fetch("input").each_index.map { |i| "x#{i}" }
      params = names.map { |name| "(#{name} : Int)" }.join(" ")
      hits = needles.each_index.map { |i| "hasHit#{i} y" }
      body = "false"
      constraints.reverse_each do |row|
        tests = names.zip(row["input"]).map { |name, value| "(#{name} == (#{value}))" }
        body = "if #{tests.join(' && ')} then (#{hits.join(' && ')}) else #{body}"
      end
      lines = ["inductive NeedleIndex where", "  | miss : NeedleIndex"]
      needles.each_index { |i| lines << "  | hit#{i} : NeedleIndex" }
      lines << "  deriving DecidableEq, Repr"
      lines << "open NeedleIndex"
      needles.each_index do |i|
        lines << "def hasHit#{i} : List NeedleIndex → Bool"
        lines << "  | [] => false"
        lines << "  | hit#{i} :: _ => true"
        lines << "  | _ :: xs => hasHit#{i} xs"
      end
      lines << "def accepts_output #{params} (y : List NeedleIndex) : Bool := #{body}"
      constraints.each_with_index do |row, index|
        row_needles = row.fetch("needles")
        extra = extra_member(row_needles)
        present = lean_list(row["observed"], row_needles)
        missing = lean_list([row_needles.first], row_needles)
        with_extra = lean_list(row_needles + [extra], row_needles)
        reversed = lean_list(row_needles.reverse, row_needles)
        checks = row_needles.each_index.map { |i| "hasHit#{i}" }
        lines << "theorem constraint_#{index} : (#{checks.map { |fn| "#{fn} #{present}" }.join(' && ')}) = true := by decide"
        lines << "theorem missing_#{index} : (#{checks.map { |fn| "#{fn} #{missing}" }.join(' && ')}) = false := by decide"
        lines << "theorem empty_#{index} : (#{checks.map { |fn| "#{fn} []" }.join(' && ')}) = false := by decide"
        lines << "theorem with_extra_#{index} : (#{checks.map { |fn| "#{fn} #{with_extra}" }.join(' && ')}) = true := by decide"
        lines << "theorem reversed_#{index} : (#{checks.map { |fn| "#{fn} #{reversed}" }.join(' && ')}) = true := by decide"
        lines << "#print axioms constraint_#{index}"
      end
      artifact.fetch("candidates").each_with_index do |candidate, i|
        outputs = candidate.fetch("outputs")
        constraints.each_with_index do |row, k|
          checks = row.fetch("needles").each_index.map { |n| "hasHit#{n} #{lean_list(outputs[k], row.fetch('needles'))}" }
          lines << "theorem include_literal_symbols_#{i}_#{k} : (#{checks.join(' && ')}) = true := by decide"
          lines << "#print axioms include_literal_symbols_#{i}_#{k}"
        end
      end
      if artifact["candidates"].size > 1
        found = distinguish(artifact)
        index = constraints.index { |row| row["input"] == found["distinguishing_input"] }
        needles = constraints.fetch(index).fetch("needles")
        lines << "theorem candidates_differ : #{lean_list(found['output_a'], needles)} ≠ #{lean_list(found['output_b'], needles)} := by decide"
        lines << "#print axioms candidates_differ"
      end
      lines.join("\n") + "\n"
    end
  end
end
