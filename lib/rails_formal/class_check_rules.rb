# frozen_string_literal: true

require "digest"
require "json"

module RailsFormal
  # Recovers only the recorded class predicate. Serialized values lose subclass
  # identity, so training and replay use the live class and ancestor names.
  module ClassCheckRules
    INSTANCE_MATCHERS = %w[be_instance_of be_an_instance_of an_instance_of assert_instance_of].freeze
    KIND_MATCHERS = %w[be_a be_an be_kind_of be_a_kind_of a_kind_of assert_kind_of].freeze

    module_function

    def class_name(expected_value)
      return expected_value if expected_value.is_a?(String) && expected_value.match?(/\A[A-Z]\w*(?:::[A-Z]\w*)*\z/)

      nil
    end

    def live_observation?(observed)
      observed.is_a?(Hash) && observed["class"].is_a?(String) && !observed["class"].empty? &&
        !observed.key?("exception")
    end

    def accepts_row?(row, mode)
      name = class_name(row["class_name"])
      return false unless name && row["polarity"] == "to"

      if mode == "instance_of"
        row["observed_class"] == name
      else
        Array(row["observed_ancestors"]).include?(name)
      end
    end

    def accepts_replay?(observed, name, mode)
      return false unless class_name(name) && live_observation?(observed)

      mode == "instance_of" ? observed["class"] == name : Array(observed["ancestors"]).include?(name)
    end

    def synthesize(rows, domain, target, mode)
      interpretation = "#{mode}_predicate"
      result = { "schema_version" => 1, "kind" => "rails_formal_spec_candidate_set",
                 "domain" => domain, "target" => target, "training_examples_checked" => [],
                 "candidates" => [], "normative_approved" => false, "search_scope" => "recorded_inputs_only",
                 "output_interpretation" => interpretation }
      return result.merge("status" => "missing_example") if rows.empty?

      arity = Array(rows.first["input"]).size
      valid = arity.positive? && rows.all? do |row|
        input = row["input"]
        input.is_a?(Array) && input.size == arity && input.all?(Integer) &&
          class_name(row["class_name"]) && row["polarity"] == "to" && accepts_row?(row, mode)
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      constraints = rows.group_by { |row| row["input"] }.map do |input, group|
        names = group.map { |row| row["class_name"] }.uniq
        classes = group.map { |row| row["observed_class"] }.uniq
        return result.merge("status" => "contradictory_expectations", "contradiction_subset" => group) if names.size > 1
        return result.merge("status" => "unsupported_input") unless classes.size == 1 && accepts_row?(group.first, mode)

        { "input" => input, "output" => true, "class_name" => names.first,
          "observed_class" => classes.first, "observed_ancestors" => group.first["observed_ancestors"],
          "predicate" => mode }
      end
      outputs = constraints.map { true }
      id = Digest::SHA256.hexdigest(JSON.generate([target, domain, constraints, outputs]))
      candidate = { "candidate_id" => id, "outputs" => outputs, "output_interpretation" => interpretation,
                    "evidence_ids" => rows.map { |row| row["evidence_id"] }, "normative_approved" => false }
      result.merge("status" => "candidates_generated", "constraints" => constraints, "candidates" => [candidate],
                   "surviving_candidate_ids" => [id])
    end

    def evaluators(artifact, interpretation)
      return [] unless artifact && artifact["status"] == "candidates_generated"

      inputs = artifact.fetch("constraints").map { |row| row["input"] }
      artifact.fetch("candidates").map do |candidate|
        table = inputs.zip(candidate.fetch("outputs")).to_h
        { "id" => candidate["candidate_id"], "evidence_ids" => candidate["evidence_ids"],
          "output_interpretation" => interpretation, "eval" => ->(input) { table.fetch(input) } }
      end
    end

    def applicable?(artifact, input)
      input.is_a?(Array) && artifact.fetch("constraints").any? { |row| row["input"] == input }
    end

    def holds?(constraint, observed, mode)
      constraint["predicate"] == mode && accepts_replay?(observed, constraint["class_name"], mode)
    end

    def lean_string(value)
      value.to_s.inspect
    end

    def lean_list(names)
      "[" + Array(names).map { |name| lean_string(name) }.join(", ") + "]"
    end

    def lean_source(artifact, mode)
      constraints = artifact.fetch("constraints")
      lines = [
        "def exactClass (observed className : String) : Bool :=",
        "  decide (observed = className)",
        "def hasAncestor (ancestors : List String) (className : String) : Bool :=",
        "  ancestors.contains className",
        mode == "instance_of" ?
          "def accepts_output (observedClass : String) (_ancestors : List String) (className : String) : Bool := exactClass observedClass className" :
          "def accepts_output (_observedClass : String) (ancestors : List String) (className : String) : Bool := hasAncestor ancestors className"
      ]
      constraints.each_with_index do |row, index|
        name = row.fetch("class_name")
        observed_class = row.fetch("observed_class")
        ancestors = Array(row["observed_ancestors"])
        other = [name, observed_class, "Integer", "String"].find { |candidate| candidate != name && !ancestors.include?(candidate) } || "RailsFormalMissingClass"
        if mode == "instance_of"
          lines << "theorem constraint_#{index} : exactClass #{lean_string(observed_class)} #{lean_string(name)} = true := by decide"
          lines << "theorem other_class_#{index} : exactClass #{lean_string(other)} #{lean_string(name)} = false := by decide"
        else
          lines << "theorem constraint_#{index} : hasAncestor #{lean_list(ancestors)} #{lean_string(name)} = true := by decide"
          lines << "theorem missing_ancestor_#{index} : hasAncestor #{lean_list(ancestors)} #{lean_string(other)} = false := by decide"
        end
        lines << "#print axioms constraint_#{index}"
        if mode == "instance_of"
          lines << "#print axioms other_class_#{index}"
        else
          lines << "#print axioms missing_ancestor_#{index}"
        end
        if observed_class != name && mode == "instance_of"
          lines << "theorem class_not_expected_#{index} : #{lean_string(observed_class)} ≠ #{lean_string(name)} := by decide"
          lines << "#print axioms class_not_expected_#{index}"
        end
      end
      artifact.fetch("candidates").each_with_index do |_candidate, i|
        constraints.each_with_index do |row, k|
          name = row.fetch("class_name")
          if mode == "instance_of"
            lines << "theorem #{mode}_#{i}_#{k} : exactClass #{lean_string(row.fetch('observed_class'))} #{lean_string(name)} = true := by decide"
          else
            lines << "theorem #{mode}_#{i}_#{k} : hasAncestor #{lean_list(row['observed_ancestors'])} #{lean_string(name)} = true := by decide"
          end
          lines << "#print axioms #{mode}_#{i}_#{k}"
        end
      end
      lines.join("\n") + "\n"
    end
  end

  module InstanceOfRules
    module_function

    def constraint(name, polarity, expected_value)
      return unless polarity == "to" && ClassCheckRules::INSTANCE_MATCHERS.include?(name)

      ClassCheckRules.class_name(expected_value)
    end

    def accepts_row?(row)
      ClassCheckRules.accepts_row?(row, "instance_of")
    end

    def live_observation?(observed)
      ClassCheckRules.live_observation?(observed)
    end

    def synthesize(rows, domain, target)
      ClassCheckRules.synthesize(rows, domain, target, "instance_of")
    end

    def evaluators(artifact)
      ClassCheckRules.evaluators(artifact, "instance_of_predicate")
    end

    def applicable?(artifact, input)
      ClassCheckRules.applicable?(artifact, input)
    end

    def holds?(constraint, observed)
      ClassCheckRules.holds?(constraint, observed, "instance_of")
    end

    def distinguish(_artifact)
      { "status" => "no_candidates_to_distinguish" }
    end

    def replay_inputs(_artifact, _random, _trials)
      []
    end

    def lean_source(artifact)
      ClassCheckRules.lean_source(artifact, "instance_of")
    end
  end

  module KindOfRules
    module_function

    def constraint(name, polarity, expected_value)
      return unless polarity == "to" && ClassCheckRules::KIND_MATCHERS.include?(name)

      ClassCheckRules.class_name(expected_value)
    end

    def accepts_row?(row)
      ClassCheckRules.accepts_row?(row, "kind_of")
    end

    def live_observation?(observed)
      ClassCheckRules.live_observation?(observed)
    end

    def synthesize(rows, domain, target)
      ClassCheckRules.synthesize(rows, domain, target, "kind_of")
    end

    def evaluators(artifact)
      ClassCheckRules.evaluators(artifact, "kind_of_predicate")
    end

    def applicable?(artifact, input)
      ClassCheckRules.applicable?(artifact, input)
    end

    def holds?(constraint, observed)
      ClassCheckRules.holds?(constraint, observed, "kind_of")
    end

    def distinguish(_artifact)
      { "status" => "no_candidates_to_distinguish" }
    end

    def replay_inputs(_artifact, _random, _trials)
      []
    end

    def lean_source(artifact)
      ClassCheckRules.lean_source(artifact, "kind_of")
    end
  end
end
