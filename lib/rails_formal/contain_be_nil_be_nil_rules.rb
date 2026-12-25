# frozen_string_literal: true

require "digest"
require "json"
require_relative "contain_nil_be_nil_rules"

module RailsFormal
  module ContainBeNilBeNilRules
    module_function

    def matcher_pair?(expected_value)
      return false unless expected_value.is_a?(Array) && expected_value.size == 2

      expected_value.all? { |member| ContainNilBeNilRules.nil_matcher?(member) }
    end

    def constraint(name, polarity, expected_value)
      return unless polarity == "to" && %w[contain_exactly match_array].include?(name)
      return unless matcher_pair?(expected_value)

      "contain_be_nil_be_nil"
    end

    def serialized_completely?(observed)
      ContainNilBeNilRules.serialized_completely?(observed)
    end

    def unresolved?(observed)
      ContainNilBeNilRules.unresolved?(observed)
    end

    def accepts?(observed)
      ContainNilBeNilRules.accepts?(observed)
    end

    def witnesses(_row)
      [[nil, nil]]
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
          row["parity"] == "contain_be_nil_be_nil" && serialized_completely?(row["observed"]) &&
          row["polarity"] == "to" && accepts?(row["observed"])
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      constraints = rows.group_by { |row| row["input"] }.map do |input, group|
        observed = group.map { |row| row["observed"] }.uniq
        return result.merge("status" => "contradictory_expectations", "contradiction_subset" => group) if observed.size > 1
        return result.merge("status" => "unsupported_input") unless accepts?(observed.first)

        { "input" => input, "parity" => "contain_be_nil_be_nil", "observed" => observed.first }
      end
      outputs = constraints.map { [nil, nil] }
      id = Digest::SHA256.hexdigest(JSON.generate([target, domain, constraints, outputs]))
      candidate = { "candidate_id" => id, "outputs" => outputs, "evidence_ids" => rows.map { |row| row["evidence_id"] },
                    "normative_approved" => false }
      result.merge("status" => "candidates_generated", "constraints" => constraints, "candidates" => [candidate],
                   "surviving_candidate_ids" => [id])
    end

    def applicable?(artifact, input)
      ContainNilBeNilRules.applicable?(artifact, input)
    end

    def evaluators(artifact)
      ContainNilBeNilRules.evaluators(artifact)
    end

    def distinguish(artifact)
      ContainNilBeNilRules.distinguish(artifact)
    end

    def replay_inputs(_artifact, _random, _trials)
      []
    end

    def holds?(_constraint_row, observed)
      accepts?(observed)
    end

    def lean_list(values)
      ContainNilBeNilRules.lean_list(values)
    end

    def lean_source(artifact)
      constraints = artifact.fetch("constraints")
      names = constraints.first.fetch("input").each_index.map { |i| "x#{i}" }
      params = names.map { |name| "(#{name} : Int)" }.join(" ")
      body = "false"
      constraints.reverse_each do |row|
        tests = names.zip(row["input"]).map { |name, value| "(#{name} == (#{value}))" }
        body = "if #{tests.join(' && ')} then containBeNilBeNil y else #{body}"
      end
      lines = [
        "def isNone : Option Int → Bool",
        "  | none => true",
        "  | some _ => false",
        "def containBeNilBeNil : List (Option Int) → Bool",
        "  | [a, b] => isNone a && isNone b",
        "  | _ => false",
        "theorem containBeNilBeNil_characterization (xs : List (Option Int)) : containBeNilBeNil xs = true ↔ xs = [none, none] := by",
        "  cases xs with",
        "  | nil => simp [containBeNilBeNil]",
        "  | cons a tail =>",
        "    cases tail with",
        "    | nil => simp [containBeNilBeNil]",
        "    | cons b rest =>",
        "      cases rest with",
        "      | nil => cases a <;> cases b <;> simp [containBeNilBeNil, isNone]",
        "      | cons c rest => simp [containBeNilBeNil]",
        "def accepts_output #{params} (y : List (Option Int)) : Bool := #{body}"
      ]
      constraints.each_with_index do |row, index|
        lines << "theorem constraint_#{index} : containBeNilBeNil #{lean_list(row['observed'])} = true := by decide"
        lines << "theorem short_#{index} : containBeNilBeNil [none] = false := by decide"
        lines << "theorem extra_#{index} : containBeNilBeNil [none, none, none] = false := by decide"
        lines << "theorem mixed_int_#{index} : containBeNilBeNil [none, some 0] = false := by decide"
        lines << "theorem reversed_int_#{index} : containBeNilBeNil [some 1, none] = false := by decide"
        lines << "#print axioms constraint_#{index}"
      end
      artifact.fetch("candidates").each_with_index do |candidate, i|
        outputs = candidate.fetch("outputs")
        constraints.each_with_index do |_row, k|
          lines << "theorem contain_be_nil_be_nil_#{i}_#{k} : containBeNilBeNil #{lean_list(outputs[k])} = true := by decide"
          lines << "#print axioms contain_be_nil_be_nil_#{i}_#{k}"
        end
      end
      lines.join("\n") + "\n"
    end
  end
end
