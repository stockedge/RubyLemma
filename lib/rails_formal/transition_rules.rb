# frozen_string_literal: true

require "open3"
require "digest"
require "json"
require_relative "lookup_rules"
require_relative "integer_polynomial"
require_relative "predicate_rules"

module RailsFormal
  module TransitionRules
    module_function

    def signature(state)
      return unless state.is_a?(Hash) && !state.empty?
      return unless state.all? { |k, v| k.is_a?(String) && k.start_with?("@") && %w[integer boolean].include?(PredicateRules.type(v)) }

      state.sort.map { |name, value| [name, PredicateRules.type(value)] }
    end

    def synthesize(rows, domain, target)
      sig = signature(rows.first&.dig("input", 0))
      valid = sig && rows.all? do |row|
        row["receiver_state"] && row["operator"] == "==" && signature(row.dig("input", 0)) == sig &&
          row["output"].is_a?(Hash) && row["output"].key?("return_value") &&
          signature(row.dig("output", "next_state")) == sig
      end
      return { "status" => "unsupported_input", "domain" => domain, "candidates" => [] } unless valid

      artifact = LookupRules.synthesize(rows, domain, target)
      fields = sig.map(&:first)
      artifact["state_fields"] = fields
      return artifact unless artifact["status"] == "candidates_generated"

      artifact["search_scope"] = "recorded_state_and_arguments_only"
      artifact["components"] = infer_components(rows, fields, target)
      artifact
    end

    # Independently replay every recorded state/input pair from the generated
    # Lean relation table. Never use inferred component formulas as evidence for
    # a state transition: those formulas are hypotheses over the observed rows.
    def verify_recorded_steps(artifact)
      return { "status" => "unknown", "checked" => 0 } unless artifact["status"] == "candidates_generated"

      failures = []
      rows = artifact.fetch("training_examples_checked")
      rows.each_with_index do |row, index|
        state, *args = row.fetch("input")
        output = row.fetch("output")
        proof = trace_proof(artifact, state, [args], [[output.fetch("return_value")], output.fetch("next_state")])
        failures << { "index" => index, "evidence_id" => row["evidence_id"], "proof" => proof } unless proof["status"] == "lean_checked"
      end

      { "status" => failures.empty? ? "lean_checked" : "unknown",
        "checked" => rows.length, "failures" => failures }
    rescue KeyError, TypeError, ArgumentError => error
      { "status" => "unknown", "checked" => 0,
        "reason" => "invalid_transition_artifact:#{error.class}" }
    end

    # Check that each Ruby candidate evaluator returns the same values as the
    # corresponding generated Lean candidate on training inputs and a seeded,
    # bounded probe set. The Lean facts are pointwise; they are not a refinement
    # proof for the Ruby implementation or a proof over every possible input.
    def verify_component_evaluators(artifact, trials: 24, seed: 20_260_619)
      return { "status" => "unknown", "components" => {} } unless artifact["status"] == "candidates_generated"

      results = artifact.fetch("components").to_h do |name, model|
        family = COMPONENT_FAMILIES.fetch(model.fetch("domain"))
        evaluators = family.evaluators(model)
        random = Random.new(seed)
        inputs = (model.fetch("training_examples_checked").map { |row| row.fetch("input") } +
          family.replay_inputs(model, random, trials)).uniq
        proof = component_probe_proof(family, model, evaluators, inputs)
        [name, { "status" => proof["status"], "candidate_count" => evaluators.length,
                 "probe_count" => inputs.length, "seed" => seed,
                 "semantic_claim" => if family == IntegerPolynomial
                                       "all integer inputs: candidate expression equals the coefficient-feature-dot evaluator; Ruby agreement is separately finite-probe checked"
                                     else
                                       "all typed inputs: candidate expression equals the serialized decision-tree evaluator; Ruby agreement is separately finite-probe checked"
                                     end,
                 "input_digest" => Digest::SHA256.hexdigest(JSON.generate(inputs)),
                 "lean_sha256" => proof["lean_sha256"], "exit_code" => proof["exit_code"],
                 "diagnostic_sha256" => Digest::SHA256.hexdigest(proof.fetch("diagnostic", "")),
                 "diagnostic_excerpt" => proof.fetch("diagnostic", "")[0, 1_200] }]
      end

      overall = if results.empty?
                  "not_applicable"
                elsif results.values.all? { |row| row["status"] == "lean_checked" }
                  "lean_checked"
                else
                  "unknown"
                end
      { "status" => overall,
        "components" => results }
    rescue KeyError, TypeError, ArgumentError => error
      { "status" => "unknown", "components" => {}, "reason" => "invalid_component_artifact:#{error.class}" }
    end

    def component_probe_proof(family, model, evaluators, inputs)
      return { "status" => "unknown", "diagnostic" => "no candidate evaluators or inputs" } if evaluators.empty? || inputs.empty?

      arity = model.fetch("argument_types").length if model.key?("argument_types")
      arity ||= model.fetch("arity")
      lean_types = model["domain"] == "predicate"
      facts = evaluators.each_with_index.flat_map do |evaluator, candidate_index|
        inputs.map do |input|
          expected = evaluator.fetch("eval").call(input)
          args = if family == IntegerPolynomial
                   IntegerPolynomial.lean_args(input, arity)
                 else
                   input.map { |value| PredicateRules.literal(value) }.join(" ")
                 end
          output = lean_types ? (expected ? "true" : "false") : "(#{expected} : Int)"
          "candidate_#{candidate_index} #{args} = #{output}"
        end
      end
      source = +"import Lean\n"
      source << family.lean_source(model)
      source << polynomial_feature_semantics_source(model) if family == IntegerPolynomial
      source << predicate_tree_semantics_source(model) if family == PredicateRules
      facts.each_with_index do |fact, index|
        source << "theorem runtime_candidate_probe_#{index} : #{fact} := by decide\n"
        source << "#print axioms runtime_candidate_probe_#{index}\n"
      end
      source << "theorem runtime_candidate_probes : True := by trivial\n"
      source << "#print axioms runtime_candidate_probes\n"
      checked = check_proof(source, "runtime_candidate_probes")
      checked.merge("lean_sha256" => Digest::SHA256.hexdigest(source))
    end

    def polynomial_feature_semantics_source(model)
      columns = IntegerPolynomial.terms(model.fetch("arity"), model.fetch("domain"))
      source = +<<~LEAN
        def featureValue (term : List Nat) (xs : List Int) : Int :=
          match term with
          | [] => 1
          | [i] => xs.getD i 0
          | [i, j] => if i == j then let x := xs.getD i 0; x * (x - 1) / 2 else xs.getD i 0 * xs.getD j 0
          | _ => 0
        def featureDot (features : List (List Nat)) (coefficients xs : List Int) : Int :=
          ((features.zip coefficients).map fun pair => pair.2 * featureValue pair.1 xs).sum
      LEAN
      terms_literal = "[#{columns.map { |term| "[#{term.join(', ')}]" }.join(', ')}]"
      variables = (1..model.fetch("arity")).map { |index| "x#{index}" }
      inputs_literal = "[#{variables.join(', ')}]"
      model.fetch("candidates").each_with_index do |candidate, index|
        coefficients = "[#{candidate.fetch('coefficients').join(', ')}]"
        args = variables.join(" ")
        source << "theorem candidate_#{index}_feature_semantics (#{args} : Int) : candidate_#{index} #{args} = featureDot #{terms_literal} #{coefficients} #{inputs_literal} := by\n"
        source << "  simp [candidate_#{index}, featureDot, featureValue] <;> omega\n"
        source << "#print axioms candidate_#{index}_feature_semantics\n"
      end
      source
    end

    def predicate_tree_semantics_source(model)
      source = +<<~LEAN
        inductive PredicateValue where
          | integer : Int → PredicateValue
          | boolean : Bool → PredicateValue
          | string : String → PredicateValue
        inductive PredicateCondition where
          | truthy : Nat → PredicateCondition
          | intLeConst : Nat → Int → PredicateCondition
          | stringEq : Nat → String → PredicateCondition
          | intLeArg : Nat → Nat → PredicateCondition
        inductive PredicateTree where
          | leaf : Bool → PredicateTree
          | branch : PredicateCondition → PredicateTree → PredicateTree → PredicateTree
        def evalPredicateCondition (args : List PredicateValue) : PredicateCondition → Bool
          | .truthy index =>
            match args.getD index (.boolean false) with
            | .boolean value => value
            | _ => false
          | .intLeConst index bound =>
            match args.getD index (.integer 0) with
            | .integer value => decide (value ≤ bound)
            | _ => false
          | .stringEq index expected =>
            match args.getD index (.string "") with
            | .string value => value == expected
            | _ => false
          | .intLeArg left right =>
            match args.getD left (.integer 0), args.getD right (.integer 0) with
            | .integer a, .integer b => decide (a ≤ b)
            | _, _ => false
        def evalPredicateTree (args : List PredicateValue) : PredicateTree → Bool
          | .leaf result => result
          | .branch condition yes no =>
            if evalPredicateCondition args condition then evalPredicateTree args yes else evalPredicateTree args no
      LEAN
      lean_types = { "integer" => "Int", "boolean" => "Bool", "string" => "String" }
      types = model.fetch("argument_types")
      variables = types.each_index.map { |index| "x#{index + 1}" }
      signature = variables.zip(types).map { |variable, type| "(#{variable} : #{lean_types.fetch(type)})" }.join(" ")
      args_literal = "[#{variables.zip(types).map { |variable, type| "(PredicateValue.#{type} #{variable})" }.join(', ')}]"
      model.fetch("candidates").each_with_index do |candidate, index|
        tree_name = "predicate_tree_#{index}"
        source << "def #{tree_name} : PredicateTree := #{predicate_tree_literal(candidate.fetch('tree'))}\n"
        args = variables.join(" ")
        source << "theorem candidate_#{index}_ast_semantics #{signature} : candidate_#{index} #{args} = evalPredicateTree #{args_literal} #{tree_name} := by\n"
        source << "  simp [candidate_#{index}, #{tree_name}, evalPredicateTree, evalPredicateCondition]\n"
        source << "#print axioms candidate_#{index}_ast_semantics\n"
      end
      source
    end

    def predicate_tree_literal(tree)
      return "PredicateTree.leaf #{tree ? 'true' : 'false'}" unless tree.is_a?(Hash)

      index = tree.fetch("index")
      condition = case tree["cut"]
                  when nil then "PredicateCondition.truthy #{index}"
                  when Hash then "PredicateCondition.intLeArg #{index} #{tree.fetch('cut').fetch('argument')}"
                  when String then "PredicateCondition.stringEq #{index} #{PredicateRules.literal(tree.fetch('cut'))}"
                  when Integer then "PredicateCondition.intLeConst #{index} (#{tree.fetch('cut')} : Int)"
                  else raise ArgumentError, "unsupported predicate tree condition"
                  end
      "PredicateTree.branch (#{condition}) (#{predicate_tree_literal(tree.fetch('yes'))}) (#{predicate_tree_literal(tree.fetch('no'))})"
    end

    COMPONENT_FAMILIES = { "affine" => IntegerPolynomial, "predicate" => PredicateRules }.freeze

    def infer_components(rows, fields, target)
      inputs = rows.map { |row| row["input"].first.values_at(*fields) + row["input"].drop(1) }
      return {} unless inputs.all? { |args| args.all? { |arg| PredicateRules.type(arg) } }

      (fields + ["return_value"]).each_with_object({}) do |name, models|
        examples = rows.zip(inputs).map do |row, args|
          output = row.fetch("output")
          value = name == "return_value" ? output.fetch(name) : output.fetch("next_state").fetch(name)
          { "input" => args, "output" => value, "polarity" => "to", "evidence_id" => row["evidence_id"] }
        end
        domain = if examples.all? { |example| PredicateRules.type(example["output"]) == "boolean" }
                   "predicate"
                 elsif inputs.all? { |args| args.all?(Integer) } && examples.all? { |example| example["output"].is_a?(Integer) }
                   "affine"
                 end
        next unless domain

        model = COMPONENT_FAMILIES.fetch(domain).synthesize(examples, domain, target.merge("component" => name))
        models[name] = model if model["status"] == "candidates_generated"
      end
    end

    def replay(artifact, input, kind)
      refusal = { "status" => "unsupported", "answer" => nil }
      if artifact["status"] == "contradictory_expectations"
        return refusal.merge("status" => "contradictory", "evidence" => artifact["contradiction_subset"])
      end
      return refusal unless kind == "point_observation"

      if input.is_a?(Array)
        state, *args = input
        calls = [args]
      elsif input.is_a?(Hash) && input.keys.sort == %w[calls state]
        state, calls = input.values_at("state", "calls")
      end
      return refusal unless state.is_a?(Hash) && calls.is_a?(Array) && calls.any? && calls.all?(Array)

      initial = state
      rows = artifact.fetch("training_examples_checked").group_by { |row| row.fetch("input") }
      evidence = []
      returns = []
      calls.each_with_index do |args, index|
        matches = rows[[state, *args]]
        unless matches
          proof = trace_proof(artifact, initial, calls, nil)
          return refusal.merge("status" => "unknown", "trace_proof" => proof) unless proof["status"] == "lean_checked"

          return refusal.merge("status" => "unobserved_transition", "step_index" => index,
                               "evidence" => evidence, "trace_proof" => proof)
        end

        evidence.concat(matches.map { |row| row.fetch("evidence_id") })
        output = matches.first.fetch("output")
        state = output.fetch("next_state")
        returns << output.fetch("return_value")
      end
      proof = trace_proof(artifact, initial, calls, [returns, state])
      return refusal.merge("status" => "unknown", "trace_proof" => proof) unless proof["status"] == "lean_checked"

      if input.is_a?(Array)
        return { "status" => "observed_for_this_input_only", "trace_proof" => proof, "answer" => returns.first,
                 "next_state" => state, "evidence" => evidence }
      end

      { "status" => "replayed_recorded_transitions", "trace_proof" => proof, "answer" => { "returns" => returns, "final_state" => state },
        "evidence" => evidence, "scope" => "composition_of_observed_steps_only" }
    end

    def literal(value)
      PredicateRules.literal(JSON.generate(value))
    end

    def state_literal(state)
      literal(state.sort.to_h)
    end

    def transition_table(artifact)
      rows = artifact.fetch("table").map do |entry|
        before, *args = entry.fetch("input")
        result = entry.fetch("output")
        key = "(#{state_literal(before)}, #{literal(args)})"
        value = "(#{literal(result.fetch("return_value"))}, #{state_literal(result.fetch("next_state"))})"
        "(#{key}, #{value})"
      end
      <<~LEAN
        #{File.read(File.expand_path("../../Rails/RecordedTransitions.lean", __dir__))}
        open Rails.RecordedTransitions
        set_option maxRecDepth 10000
        def transitions : List (Entry String String String) := [#{rows.join(", ")}]
      LEAN
    end

    def trace_proof(artifact, initial, calls, result)
      args = calls.map { |args_row| literal(args_row) }.join(", ")
      prefix = "(step transitions) #{state_literal(initial)} [#{args}]"
      statement = if result
                    values, state = result
                    outputs = values.map { |value| literal(value) }.join(", ")
                    "Trace #{prefix} [#{outputs}] #{state_literal(state)} := by rw [← run_iff_trace]; decide"
                  else
                    "run #{prefix} = none := by decide"
                  end
      source = transition_table(artifact) + "theorem recorded_trace : #{statement}\n#print axioms recorded_trace\n"
      check_proof(source, "recorded_trace")
    end

    def check_proof(source, theorem)
      diagnostic, status = Open3.capture2e("lean", "--stdin", stdin_data: source, chdir: File.expand_path("../..", __dir__))
      audited = diagnostic.match?(/'#{Regexp.escape(theorem)}' (?:depends on axioms:|does not depend on any axioms)/)
      axioms = diagnostic.scan(/depends on axioms:\s*\[([^\]]*)\]/).flatten.flat_map { |names| names.split(",").map(&:strip) }
      checked = status.success? && audited && (axioms - %w[propext Classical.choice Quot.sound]).empty?
      { "status" => checked ? "lean_checked" : "unknown", "lean_source" => source, "exit_code" => status.exitstatus,
        "lean_sha256" => Digest::SHA256.hexdigest(source), "diagnostic" => diagnostic }
    rescue Errno::ENOENT
      { "status" => "blocked", "reason" => "Lean or transition definitions missing" }
    end

    def lean_source(artifact)
      # The finite relation and the inferred component formulas have separate proof obligations.
      source = transition_table(artifact)
      artifact.fetch("training_examples_checked").each_with_index do |row, index|
        state, *args = row.fetch("input")
        output = row.fetch("output")
        source << "theorem recorded_step_#{index} : step transitions #{state_literal(state)} #{literal(args)} = " \
                  "some (#{literal(output.fetch("return_value"))}, #{state_literal(output.fetch("next_state"))}) := by decide\n"
        source << "#print axioms recorded_step_#{index}\n"
      end
      source << "theorem recorded_steps_complete : (#{artifact.fetch('training_examples_checked').map.with_index { |row, index| "step transitions #{state_literal(row.fetch('input').first)} #{literal(row.fetch('input').drop(1))} = some (#{literal(row.dig('output', 'return_value'))}, #{state_literal(row.dig('output', 'next_state'))})" }.join(" ∧ ")}) := by decide\n"
      source << "#print axioms recorded_steps_complete\n"
      artifact.fetch("components").each_value.with_index do |model, index|
        source << "\nnamespace Component#{index}\n" << COMPONENT_FAMILIES.fetch(model.fetch("domain")).lean_source(model) << "\nend Component#{index}\n"
      end
      source
    end

    def distinguish(artifact)
      return LookupRules.distinguish(artifact) unless artifact["components"]

      artifact["components"].each do |name, model|
        next if model.fetch("candidates").one?

        witness = COMPONENT_FAMILIES.fetch(model.fetch("domain")).distinguish(model)
        args = witness["distinguishing_input"]
        next unless args

        fields = artifact.fetch("state_fields")
        return witness.merge("component" => name, "distinguishing_input" => [fields.zip(args).to_h, *args.drop(fields.size)])
      end
      LookupRules.distinguish(artifact)
    end
  end
end
