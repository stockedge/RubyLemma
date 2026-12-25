# frozen_string_literal: true

require "digest"
require "json"
require_relative "active_record_rule_replay"
require_relative "spec_answerability_gate"

module RailsFormal
  module ModelRuleQuery
    module_function

    def answer(source, model, input, kind, target = "save")
      doc = JSON.parse(source)
      return unsupported unless doc.is_a?(Hash) && input.is_a?(Hash) && !input.empty?

      rows = case doc["kind"]
             when "active_record_application_replay" then doc.fetch("models")
             when "active_record_rule_replay" then [doc]
             else return unsupported
             end
      matches = rows.select { |row| row["model"] == model }
      return unsupported unless matches.one?

      row = matches.first
      return unsupported unless row["kind"] == "active_record_rule_replay" &&
                                row.dig("baseline", "saved") == true && row.dig("baseline", "rolled_back") == true

      return update_answer(row, input, kind, target) if %w[update uniqueness_update committed_update].include?(target)
      return unsupported unless target == "save"

      guards = row.fetch("interaction_rules", [])
      if guards.any? && (input.size > 1 || (row.fetch("interaction_baseline").keys & input.keys).any?)
        return guarded_answer(row, input, kind, Digest::SHA256.hexdigest(source))
      end
      return unsupported unless input.size == 1

      name, value = input.first
      rules = row.fetch("rules").select { |rule| rule["attribute"] == name }
      probes = row.fetch("probes")
      return unsupported if rules.empty? || probes.empty? || probes.any? { |probe| probe["rolled_back"] != true }

      observations = []
      digest = Digest::SHA256.hexdigest(source)
      probes.each_with_index do |probe, i|
        next unless probe["attribute"] == name && [true, false].include?(probe["saved"])

        observations << { "input" => { name => probe.fetch("input") }, "output" => probe["saved"],
                          "observation_id" => "#{digest}:#{model}:probe:#{i}" }
      end
      return unsupported if observations.empty?

      contradictory = observations.group_by { |obs| obs["input"] }.any? do |_attrs, group|
        group.map { |obs| obs["output"] }.uniq.size > 1
      end
      evaluator = ->(attrs) { rules.all? { |rule| ActiveRecordRuleReplay.accepts?(rule, attrs.fetch(name)) } }
      if !contradictory && kind != "point_observation"
        return unsupported unless row["status"] == "matched_on_probes" && row["unsupported"] == []
        return unsupported unless typed?(row.fetch("column_types").fetch(name), value)
        return unsupported if rules.any? { |rule| rule["kind"] == "required_parent" && !value.nil? }
        return unsupported unless rules.all? { |rule| valid_rule?(rule) }

        expected = rules.flat_map { |rule| ActiveRecordRuleReplay.boundary_values(rule) }.uniq
        recorded = observations.map { |obs| obs["input"][name] }
        return unsupported unless (expected - recorded).empty?
        return unsupported unless observations.all? { |obs| evaluator.call(obs["input"]) == obs["output"] }
      end

      bundle = {
        "contradictory" => contradictory, "covered_observed_targets" => ["save"], "evidence_ids" => [digest],
        "point_observations" => observations, "normative_approved" => false,
        "candidates" => [{ "id" => "#{model}.#{name}", "eval" => evaluator }]
      }
      query = { "input" => input, "observed_target" => "save", "question_kind" => kind }
      SpecAnswerabilityGate.answer_query(query: query, spec_bundle: bundle).merge(
        "model" => model, "input" => input, "scope" => "one attribute varied from the replay baseline"
      )
    rescue KeyError, TypeError, NoMethodError, ArgumentError
      unsupported
    end

    def update_answer(row, input, kind, target)
      require_relative "transition_rules"
      return unsupported unless kind == "point_observation"

      if target == "uniqueness_update"
        return unsupported unless input.keys.sort == %w[case changes] && %w[same_owner other_owner].include?(input["case"])
        return unsupported unless input["changes"].is_a?(Hash)

        condition = input["case"]
        changes = input.fetch("changes")
      else
        changes = input
      end
      committed = target == "committed_update"
      probes = row.fetch(committed ? "committed_updates" : "#{target}_probes")
      digest = Digest::SHA256.hexdigest(JSON.generate([row.fetch("model"), probes]))
      unless digest == row[committed ? "committed_update_sha256" : "#{target}_sha256"]
        return SpecAnswerabilityGate.build_response(status: "evidence_stale", answer: nil, guarantee_scope: [],
          evidence: [], out_of_scope: ["modified_update_probes"], minimal_check_needed: "Regenerate the replay report.")
      end

      matches = probes.each_index.select do |i|
        probes[i]["changes"].eql?(changes) && probes[i]["case"] == condition
      end
      return unsupported if matches.empty?
      observations = probes.values_at(*matches)
      return unsupported unless observations.all? do |probe|
        complete = if committed
                     probe["same_baseline"] == true && !probe.key?("rolled_back")
                   else
                     probe["rolled_back"] == true && probe["before"].eql?(probe["restored"])
                   end
        complete && probe["before"].is_a?(Hash) &&
          probe["after"].is_a?(Hash) && [true, false].include?(probe["saved"])
      end
      if observations.map { |probe| probe.values_at("before", "saved", "after", "frame_before", "frame_after") }.uniq.size > 1
        return SpecAnswerabilityGate.build_response(status: "contradictory", answer: nil, guarantee_scope: [],
          evidence: observations, out_of_scope: [], minimal_check_needed: "Resolve the conflicting persisted updates.")
      end

      probe = observations.first
      proof = update_proof(probe, committed: committed)
      return { "status" => "unknown", "answer" => nil, "update_proof" => proof } unless proof["status"] == "lean_checked"

      key = [probe.fetch("before"), probe.fetch("changes")]
      output = { "return_value" => probe.fetch("saved"), "next_state" => probe.fetch("after") }
      rows = matches.map { |i| { "input" => key, "output" => output, "evidence_id" => "#{digest}:#{target}:#{i}" } }
      artifact = { "status" => "candidates_generated", "table" => [rows.first], "training_examples_checked" => rows }
      TransitionRules.replay(artifact, key, kind).merge(
        "model" => row.fetch("model"), "observed_target" => target, "input" => input, "update_proof" => proof,
        "before" => key.first, "expected_after" => probe["expected_after"],
        "persistence_matches" => probe["persistence_matches"], "changed_tables" => probe["changed_tables"],
        "normative_approved" => false,
        "scope" => committed ? "recorded update after commit in an isolated database" : "recorded update in a rolled-back transaction"
      )
    end

    def update_proof(probe, committed: false)
      predicted, saved, matches = probe.values_at("predicted", "saved", "persistence_matches")
      counts = probe.values_at("count_before", "count_after")
      return { "status" => "unsupported" } unless counts.all? { |n| n.is_a?(Integer) && n >= 0 } &&
        [predicted, saved, matches].all? { |value| value == true || value == false }

      expected = predicted ? probe["before"].merge(probe["changes"]) : probe["before"]
      return { "status" => "unknown" } unless expected.eql?(probe["expected_after"])

      frames = probe.values_at("frame_before", "frame_after")
      return { "status" => "unknown" } unless frames.all? { |frame| frame.is_a?(Hash) && frame.any? }
      return { "status" => "unknown" } unless committed || frames.first == probe["frame_restored"]

      changed = (frames[0].keys | frames[1].keys).select { |table| frames[0][table] != frames[1][table] }
      return { "status" => "unknown" } unless changed == probe["changed_tables"]

      names = committed ? %w[before changes after frame_before frame_after] :
                          %w[before changes after restored frame_before frame_after frame_restored]
      values = names.map do |name|
        cells = probe.fetch(name).sort.map do |column, value|
          "(#{PredicateRules.literal(column)}, #{TransitionRules.literal(value)})"
        end
        "[#{cells.join(", ")}]"
      end
      agrees = predicted == saved && matches
      ownership = ""
      if probe["case"]
        return { "status" => "unknown" } unless probe.fetch("occupied").eql?(probe.fetch("changes"))
        occupied = TransitionRules.literal(probe.fetch("occupied_id"))
        updating = TransitionRules.literal(probe.fetch("updating_id"))
        key = TransitionRules.literal(probe.fetch("changes").sort)
        return { "status" => "unknown" } unless (occupied == updating) == (probe["case"] == "same_owner")

        ownership = "theorem recorded_ownership : availableTo [(#{occupied}, #{key})] #{updating} #{key} = #{predicted} := by decide"
      end
      outcome = "#{predicted} #{saved} #{counts.join(" ")}"
      check = if committed
                "committed #{values.join(" ")} #{outcome}"
              else
                "framed (agrees #{values.take(4).join(" ")} #{outcome}) #{values.drop(4).join(" ")}"
              end
      source = <<~LEAN
        #{File.read(File.expand_path("../../Rails/PersistedUpdate.lean", __dir__))}
        open Rails.PersistedUpdate
        #{ownership}
        theorem recorded_update :
            #{check} = #{agrees} := by decide
        #print axioms recorded_update
      LEAN
      proof = TransitionRules.check_proof(source, "recorded_update")
      proof["agrees"] = agrees if proof["status"] == "lean_checked"
      proof
    end

    def guarded_answer(row, input, kind, digest)
      context = row.fetch("interaction_baseline")
      guards = row.fetch("interaction_rules")
      return unsupported unless input.size == 1 || input.keys.sort == context.keys.sort
      return unsupported unless (input.keys - context.keys).empty?

      rules = row.fetch("rules").select { |rule| context.key?(rule["attribute"]) }
      probes = row.fetch("interaction_probes")
      singles = row.fetch("probes")
      return unsupported unless (probes + singles).all? { |probe| probe["rolled_back"] == true }

      observations = probes.map { |probe| [probe.fetch("input"), probe.fetch("saved")] }
      singles.each do |probe|
        name = probe.fetch("attribute")
        observations << [context.merge(name => probe.fetch("input")), probe.fetch("saved")] if context.key?(name)
      end
      observations.select! { |_, saved| [true, false].include?(saved) }
      conflict = observations.group_by(&:first).any? { |_, group| group.map(&:last).uniq.size > 1 }
      evaluate = lambda do |attrs|
        values = context.merge(attrs)
        guards.none? { |guard| ValidationGuard.matches?(guard, values) } &&
          rules.all? { |rule| ActiveRecordRuleReplay.accepts?(rule, values.fetch(rule["attribute"])) }
      end
      unless conflict || kind == "point_observation"
        return unsupported unless row["status"] == "matched_on_probes" && row["unsupported"] == []
        return unsupported unless input.all? { |name, value| typed?(row.fetch("column_types").fetch(name), value) }
        return unsupported unless rules.all? { |rule| valid_rule?(rule) && rule["kind"] != "required_parent" }
        # Outside the independent constraints a failed save cannot isolate the guard.
        if input.size > 1 && observations.none? { |attrs, _| attrs == input }
          return unsupported unless rules.all? { |rule| ActiveRecordRuleReplay.accepts?(rule, input.fetch(rule["attribute"])) }
        end
        return unsupported unless guards.all? { |guard| ValidationGuard.satisfiable?(guard) }
        return unsupported if guards.any? do |guard|
          guard["source"] == "comparison" && ValidationGuard.domains(guard).keys.any? { |name| context.merge(input)[name].nil? }
        end
        required = ActiveRecordRuleReplay.interaction_inputs(guards, context)
        return unsupported unless (required - probes.map { |p| p["input"] }).empty?
        return unsupported unless probes.all? do |probe|
          next false unless probe["expected_errors_observed"] == true && [true, false].include?(probe["saved"])

          guards.all? do |guard|
            !ValidationGuard.matches?(guard, probe.fetch("input")) ||
              Array(probe.dig("errors", guard["attribute"])).include?(guard["error"])
          end
        end
        return unsupported unless rules.all? do |rule|
          recorded = singles.select { |p| p["attribute"] == rule["attribute"] }.map { |p| p["input"] }
          (ActiveRecordRuleReplay.boundary_values(rule) - recorded).empty?
        end
        return unsupported unless observations.all? { |attrs, saved| evaluate.call(attrs) == saved }
      end
      points = observations.each_with_index.filter_map do |(attrs, saved), i|
        next unless attrs == context.merge(input)

        { "input" => input, "output" => saved, "observation_id" => "#{digest}:#{row['model']}:interaction:#{i}" }
      end
      bundle = { "contradictory" => conflict, "covered_observed_targets" => ["save"], "evidence_ids" => [digest],
                 "point_observations" => points, "normative_approved" => false,
                 "candidates" => [{ "id" => "#{row['model']}.interaction", "eval" => evaluate }] }
      query = { "input" => input, "observed_target" => "save", "question_kind" => kind }
      SpecAnswerabilityGate.answer_query(query: query, spec_bundle: bundle).merge(
        "model" => row["model"], "input" => input, "scope" => "validation conditions with other attributes at baseline"
      )
    end

    def valid_rule?(rule)
      case rule["kind"]
      when "not_null", "required_parent", "presence", "absence" then true
      when "numericality"
        rule.fetch("bounds").all? do |op, value|
          ActiveRecordRuleReplay::COMPARISONS.key?(op.to_sym) && value.is_a?(Integer)
        end
      when "length"
        bounds = rule.fetch("bounds")
        bounds.any? && bounds.all? do |op, value|
          ActiveRecordRuleReplay::LENGTH_COMPARISONS.key?(op.to_sym) && value.is_a?(Integer) &&
            value.between?(0, ActiveRecordRuleReplay::MAX_PROBE_LENGTH)
        end
      when "format"
        rule["pattern"].is_a?(String) && !rule["pattern"].empty?
      when "inclusion", "exclusion"
        choices = rule.fetch("choices")
        choices.is_a?(Array) && choices.size.between?(1, ActiveRecordRuleReplay::MAX_CHOICES) &&
          (choices.all?(Integer) || choices.all?(String))
      else false
      end
    end

    def typed?(type, value)
      return true if value.nil?

      case type
      when "integer" then value.is_a?(Integer)
      when "string", "text" then value.is_a?(String)
      when "boolean" then [true, false].include?(value)
      else false
      end
    end

    def unsupported
      SpecAnswerabilityGate.build_response(
        status: "unsupported", answer: nil, evidence: [], guarantee_scope: [],
        out_of_scope: ["incomplete_model_or_unsupported_input"],
        minimal_check_needed: "Provide a complete replay and typed attributes covered by the selected model."
      )
    end
  end
end
