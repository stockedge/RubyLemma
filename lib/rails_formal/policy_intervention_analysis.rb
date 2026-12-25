# frozen_string_literal: true

require_relative "policy_expression"
require_relative "policy_feature_tier"
require_relative "policy_intervention_catalog"

module RailsFormal
  # 介入実験の実行結果から、述語ごとに「結果を反転させたノブ（= 効いている条件）」を求め、
  # 合成式が読む条件と突き合わせる。
  #
  # 突き合わせは名前ではなく水準まで見る。`role.contains(0)` と `role.contains(0) or role.contains(1)` はどちらも role を使うが、
  # 「operator に変えたとき結果が反転するか」の予測が違う。そこで、事実行の変数のうち介入したノブの射影に載る変数だけを
  # 新しい水準の値に置き換えて式を再評価し、式が予測する反転と、実 Rails で起きた反転を比べる。
  # 射影に載らない変数（SQL の結果 ID・bind 値・行数など）は元の値のまま残る。
  module PolicyInterventionAnalysis
    PE = PolicyExpression
    SAMPLE_DISAGREEMENT_LIMIT = 3
    class Error < StandardError; end

    module_function

    # executions: 実行側が書いた {"scenarios" => [{"id", "base_results", "interventions" => [{"id", "results"}]}], "unexecutable_predicates" => {}}。
    # expressions_by_kind: {"tiered" => {"Policy#predicate?" => 式}, ...}。式が無い述語は、その種類では比べない。
    def analyze(plan:, execution:, catalog:, facts_by_predicate:, expressions_by_kind:, measured_rows: nil)
      executed_scenarios = index_execution(plan, execution)
      unexecutable = execution.fetch("unexecutable_predicates", {})
      identification = causal_identification(execution)
      predicates = facts_by_predicate.keys.sort.to_h do |predicate_key|
        next [predicate_key, { "status" => "unexecutable", "reason" => unexecutable.fetch(predicate_key) }] if unexecutable.key?(predicate_key)

        effects = knob_effects(plan, executed_scenarios, predicate_key)
        observed_flips = effects.select { |_, effect| effect["flipped"].positive? }.keys.sort
        causal_knobs = identification.fetch("status") == "identified" ? observed_flips : []
        expressions = expressions_by_kind.to_h { |kind, by_predicate| [kind, by_predicate[predicate_key]] }.compact
        comparisons = expressions.to_h do |kind, source|
          [kind, compare_expression(source, predicate_key, catalog:, plan:, executed_scenarios:, facts: facts_by_predicate.fetch(predicate_key),
                                     effects:, measured: measured_rows&.fetch(predicate_key), causal_knobs:, identified: identification.fetch("status") == "identified")]
        end
        [predicate_key, { "status" => "executed", "observed_flip_knobs" => observed_flips, "causal_knobs" => causal_knobs,
                          "causal_identification" => identification, "interactions" => interaction_report(plan, executed_scenarios, predicate_key),
                          "knob_effects" => effects, "expressions" => comparisons }]
      end
      { "schema_version" => 1, "causal_identification" => identification, "predicates" => predicates,
        "summary" => summarize(predicates, expressions_by_kind.keys) }
    end

    # #25 A flip is only causal when the execution was observed and the DB/cache
    # were isolated. Without a recorded isolation/validity boundary the report
    # keeps the flips as observations and refuses the causal label.
    def causal_identification(execution)
      isolation = execution["isolation"]
      validity = execution["validity"]
      reasons = []
      reasons << "no isolation record" unless isolation.is_a?(Hash)
      if isolation.is_a?(Hash)
        reasons << "invalid isolation" unless isolation.fetch("validity", "valid") == "valid"
        reasons << "database was not isolated" unless %w[transaction_rollback separate_database].include?(isolation["database"])
        reasons << "cache was not isolated" unless %w[cleared namespaced disabled].include?(isolation["cache"])
      end
      reasons << "execution was not marked valid" unless validity == "valid"
      scenarios = execution.fetch("scenarios", [])
      reasons << "no observed scenarios" if scenarios.empty?
      invalid = scenarios.select do |scenario|
        records = [scenario] + Array(scenario["interventions"]) + Array(scenario["multi_knob_interventions"])
        records.any? do |record|
          record.fetch("status", "valid") != "valid" || record.fetch("validity", "valid") != "valid"
        end
      end
      reasons << "#{invalid.length} scenario(s) timed out or were invalid" unless invalid.empty?
      {
        "status" => reasons.empty? ? "identified" : "unidentified",
        "reasons" => reasons.uniq,
        "isolation" => isolation,
        "validity" => validity,
        "note" => "Causal attribution is limited to the recorded isolated execution; unrecorded effects remain unidentified."
      }
    end

    def index_execution(plan, execution)
      by_id = execution.fetch("scenarios").to_h { [_1.fetch("id"), _1] }
      raise Error, "duplicate execution scenario id" unless by_id.length == execution.fetch("scenarios").length
      plan.fetch("scenarios").each do |scenario|
        executed = by_id[scenario.fetch("id")] or raise Error, "scenario #{scenario.fetch('id')} was planned but has no execution result"
        check_ids!(scenario, executed, "interventions", scenario.fetch("interventions"))
        check_ids!(scenario, executed, "multi_knob_interventions", scenario.fetch("multi_knob_interventions", []))
      end
      by_id
    end

    def check_ids!(scenario, executed, key, planned)
      executed_entries = Array(executed[key])
      executed_ids = executed_entries.map { _1.fetch("id") }.sort
      planned_ids = planned.map { _1.fetch("id") }.sort
      return if executed_ids == planned_ids

      raise Error, "scenario #{scenario.fetch('id')}: executed #{key} differ from the plan " \
                   "(missing #{(planned_ids - executed_ids).first(3)}, extra #{(executed_ids - planned_ids).first(3)})"
    end

    # ノブごとに、全 scenario の介入のうち結果が反転した数。水準の組（from → to）ごとの内訳も持つ。
    def knob_effects(plan, executed_scenarios, predicate_key)
      effects = plan.fetch("knobs").keys.to_h { [_1, { "tested" => 0, "flipped" => 0, "by_transition" => {} }] }
      plan.fetch("scenarios").each do |scenario|
        executed = executed_scenarios.fetch(scenario.fetch("id"))
        base_result = executed.fetch("base_results").fetch(predicate_key)
        results_by_id = executed.fetch("interventions").to_h { [_1.fetch("id"), _1.fetch("results")] }
        scenario.fetch("interventions").each do |intervention|
          flipped = results_by_id.fetch(intervention.fetch("id")).fetch(predicate_key) != base_result
          effect = effects.fetch(intervention.fetch("knob"))
          transition = effect["by_transition"]["#{intervention.fetch('from_level')}->#{intervention.fetch('to_level')}"] ||= { "tested" => 0, "flipped" => 0 }
          [effect, transition].each do |counter|
            counter["tested"] += 1
            counter["flipped"] += 1 if flipped
          end
        end
      end
      effects
    end

    def compare_expression(source, predicate_key, catalog:, plan:, executed_scenarios:, facts:, effects:, measured:, causal_knobs: nil, identified: true)
      node = PE.parse(source)
      variable_names = facts.fetch("variables").map { _1.fetch("name") }
      expression_variables = PE.variables(node)
      missing = expression_variables - variable_names
      raise Error, "#{predicate_key}: expression variables are not in the facts: #{missing.inspect}" unless missing.empty?

      knob_names = plan.fetch("knobs").keys
      projected = knob_names.to_h { [_1, catalog.projected_variables(_1, variable_names, policy: facts.fetch("policy"))] }
      causal_knobs ||= effects.select { |_, effect| effect["flipped"].positive? }.keys
      cases = prediction_cases(node, predicate_key, catalog:, plan:, executed_scenarios:, facts:, variable_names:, expression_variables:)
      atoms = PE.atoms(node).map { |atom| classify_atom(atom, projected, causal_knobs) }
      measured_result = measured && measured_cases(node, expression_variables, predicate_key, plan:, executed_scenarios:, measured:)
      used_knobs = atoms.flat_map { _1.fetch("knobs") }.uniq.sort
      proxy_conditions = atoms.reject { _1["classification"] == "supported" }.map { _1.fetch("atom") }
      unidentifiable = atoms.select { _1["classification"] == "no_knob" }.map { _1.fetch("atom") }
      {
        "expression" => source,
        "highest_tier" => PolicyFeatureTier.highest_tier(source).to_s,
        "base_misfit_rows" => cases.fetch(:base_misfit_rows),
        "knob_predictions" => cases.fetch(:by_knob).sort.to_h,
        "fully_projected" => (expression_variables - projected.values.flatten).empty?,
        "measured" => measured_result,
        "used_knobs" => used_knobs,
        "used_but_not_causal_knobs" => (used_knobs - causal_knobs).sort,
        "causal_but_unused_knobs" => (causal_knobs - used_knobs).sort,
        "proxy_conditions" => proxy_conditions,
        "unidentifiable_conditions" => unidentifiable,
        "verdict" => identified ? verdict(measured_result, used_knobs, causal_knobs) : "not_causally_identified",
        "agrees_with_interventions" => identified && cases.fetch(:by_knob).values.all? { _1["predicted_only"].zero? && _1["actual_only"].zero? },
        "spurious_knobs" => cases.fetch(:by_knob).select { |_, counts| counts["predicted_only"].positive? }.keys.sort,
        "missed_knobs" => cases.fetch(:by_knob).select { |_, counts| counts["actual_only"].positive? }.keys.sort,
        "atoms" => atoms,
        "unprojected_variables" => (expression_variables - projected.values.flatten).sort
      }
    end

    # 実測の変数で介入後の結果を外すなら mispredicts_interventions。当たるのに式の条件が効いたノブと食い違うなら、
    # 式の変数が複数のノブの合成（SQL の結果が在籍状態で空になる等）を映している。名前どおりに読むと誤る。
    def verdict(measured_result, used_knobs, causal_knobs)
      return "not_measured" unless measured_result
      return "mispredicts_interventions" if measured_result.fetch("mismatches").positive?

      used_knobs.sort == causal_knobs.sort ? "matches_causal_knobs" : "predictive_but_conditions_differ_from_causes"
    end

    # 実行時に観測した変数の値（射影の仮定なし）で式を評価し、介入後の状態も含めて結果を当てるかを調べる。
    def measured_cases(node, expression_variables, predicate_key, plan:, executed_scenarios:, measured:)
      missing = expression_variables - measured.fetch(:variables)
      raise Error, "#{predicate_key}: expression variables were not observed in the intervention run: #{missing.inspect}" unless missing.empty?

      counts = { "cases" => 0, "mismatches" => 0, "base_cases" => 0, "base_mismatches" => 0, "mismatches_by_knob" => Hash.new(0), "samples" => [] }
      plan.fetch("scenarios").each do |scenario|
        executed = executed_scenarios.fetch(scenario.fetch("id"))
        labelled_results = { "base" => [nil, executed.fetch("base_results").fetch(predicate_key)] }
        executed.fetch("interventions").each do |intervention|
          knob = scenario.fetch("interventions").find { _1.fetch("id") == intervention.fetch("id") }.fetch("knob")
          labelled_results[intervention.fetch("id")] = [knob, intervention.fetch("results").fetch(predicate_key)]
        end
        labelled_results.each do |label, (knob, actual)|
          values = measured.fetch(:rows_by_tag).fetch("#{scenario.fetch('id')}|#{label}") { raise Error, "#{predicate_key}: no observed variables for #{scenario.fetch('id')}|#{label}" }
          mismatch = PE.evaluate_row(node, values.slice(*expression_variables)) != actual
          counts["cases"] += 1
          counts["base_cases"] += 1 if label == "base"
          next unless mismatch

          counts["mismatches"] += 1
          counts["base_mismatches"] += 1 if label == "base"
          counts["mismatches_by_knob"][knob || "base"] += 1
          counts["samples"] << { "label" => label, "actual" => actual, "assignment" => scenario.fetch("assignment") } if counts["samples"].length < SAMPLE_DISAGREEMENT_LIMIT
        end
      end
      counts.merge("mismatches_by_knob" => counts.fetch("mismatches_by_knob").sort.to_h)
    end

    # 式の 1 条件（原子命題）が、どのノブに連動し、そのノブが実際に効いていたか。
    #   supported       連動するノブのどれかが述語の結果を反転させた。
    #   not_causal      ノブには連動するが、そのノブは述語の結果に効かなかった（代理変数・偶然の一致）。
    #   no_knob         どのノブの射影にも載らない変数だけを読む（SQL の行数・ID・実行の痕跡など）。介入では動かない。
    def classify_atom(atom, projected, causal_knobs)
      variables = PE.variables(atom)
      knobs = projected.select { |_, projected_variables| (projected_variables & variables).any? }.keys
      classification = if knobs.empty? then "no_knob" elsif (knobs & causal_knobs).any? then "supported" else "not_causal" end
      { "atom" => PE.to_quint(atom), "tier" => PolicyFeatureTier.tier_of_atom(atom).to_s, "knobs" => knobs, "classification" => classification }
    end

    # 述語の事実行 × 介入ごとに、式の予測する反転と実際の反転を比べる。
    def prediction_cases(node, predicate_key, catalog:, plan:, executed_scenarios:, facts:, variable_names:, expression_variables:)
      by_knob = plan.fetch("knobs").keys.to_h { [_1, { "cases" => 0, "both_flip" => 0, "neither_flips" => 0, "predicted_only" => 0, "actual_only" => 0, "samples" => [] }] }
      base_misfit_rows = []
      plan.fetch("scenarios").each do |scenario|
        origin = scenario.fetch("origins")[predicate_key] or next
        executed = executed_scenarios.fetch(scenario.fetch("id"))
        base_result = executed.fetch("base_results").fetch(predicate_key)
        results_by_id = executed.fetch("interventions").to_h { [_1.fetch("id"), _1.fetch("results")] }
        origin.fetch("row_indexes").each do |row_index|
          values = facts.fetch("rows").fetch(row_index).fetch("values")
          predicted_base = PE.evaluate_row(node, values.slice(*expression_variables))
          base_misfit_rows << { "scenario_id" => scenario.fetch("id"), "row_index" => row_index } unless predicted_base == facts.fetch("rows").fetch(row_index).fetch("result")
          scenario.fetch("interventions").each do |intervention|
            overrides = catalog.override(intervention.fetch("knob"), intervention.fetch("to_level"), values, variable_names, policy: facts.fetch("policy"))
            predicted_after = PE.evaluate_row(node, values.merge(overrides).slice(*expression_variables))
            actual_after = results_by_id.fetch(intervention.fetch("id")).fetch(predicate_key)
            tally_case(by_knob.fetch(intervention.fetch("knob")), intervention, scenario, row_index, predicted_flip: predicted_after != predicted_base, actual_flip: actual_after != base_result)
          end
        end
      end
      { by_knob: by_knob.reject { |_, counts| counts["cases"].zero? }, base_misfit_rows: }
    end

    def tally_case(counts, intervention, scenario, row_index, predicted_flip:, actual_flip:)
      counts["cases"] += 1
      outcome = if predicted_flip && actual_flip then "both_flip" elsif predicted_flip then "predicted_only" elsif actual_flip then "actual_only" else "neither_flips" end
      counts[outcome] += 1
      return unless %w[predicted_only actual_only].include?(outcome) && counts["samples"].length < SAMPLE_DISAGREEMENT_LIMIT

      counts["samples"] << { "outcome" => outcome, "scenario_id" => scenario.fetch("id"), "assignment" => scenario.fetch("assignment"), "row_index" => row_index, "from_level" => intervention.fetch("from_level"), "to_level" => intervention.fetch("to_level") }
    end

    # #25 Pairwise interaction check over the recorded factorial results. A
    # combined intervention is only comparable when both component single-knob
    # results were observed in the same scenario; otherwise it is unidentifiable.
    def interaction_report(plan, executed_scenarios, predicate_key)
      rows = []
      plan.fetch("scenarios").each do |scenario|
        executed = executed_scenarios.fetch(scenario.fetch("id"))
        base = executed.fetch("base_results").fetch(predicate_key)
        singles = executed.fetch("interventions").to_h { [_1.fetch("id"), _1.fetch("results").fetch(predicate_key)] }
        executed_multi = Array(executed["multi_knob_interventions"]).to_h { [_1.fetch("id"), _1] }
        scenario.fetch("multi_knob_interventions", []).each do |planned|
          combined = executed_multi[planned.fetch("id")] or next
          changes = planned.fetch("changes")
          component_plan = changes.map do |knob, level|
            scenario.fetch("interventions").find { _1.fetch("knob") == knob && _1.fetch("to_level") == level }
          end
          if component_plan.any?(&:nil?) || component_plan.any? { |intervention| !singles.key?(intervention.fetch("id")) }
            rows << { "id" => planned.fetch("id"), "knobs" => changes.keys, "status" => "unidentifiable",
                      "reason" => "a component single-knob intervention was not observed in the same scenario" }
            next
          end
          component_results = component_plan.map { |intervention| singles.fetch(intervention.fetch("id")) }
          actual = combined.fetch("results").fetch(predicate_key)
          # Boolean factorial prediction: parity of component flips under the
          # additive (XOR) model. A mismatch is a detected interaction, not a
          # causal ordering.
          predicted = base
          component_results.each { |result| predicted ^= (result != base) }
          rows << {
            "id" => planned.fetch("id"), "knobs" => changes.keys,
            "component_results" => component_results, "base_result" => base,
            "actual_combined_result" => actual, "additive_prediction" => predicted,
            "status" => actual == predicted ? "no_interaction" : "interaction_detected"
          }
        end
      end
      { "pairs" => rows, "detected" => rows.count { _1.fetch("status") == "interaction_detected" },
        "unidentifiable" => rows.count { _1.fetch("status") == "unidentifiable" } }
    end

    def summarize(predicates, kinds)
      executed = predicates.select { |_, report| report["status"] == "executed" }
      interactions = executed.values.flat_map { _1.fetch("interactions").fetch("pairs") }
      identification = executed.values.map { _1.fetch("causal_identification") }.uniq
      {
        "predicate_count" => predicates.length,
        "executed_count" => executed.length,
        "unexecutable" => predicates.select { |_, report| report["status"] == "unexecutable" }.transform_values { _1.fetch("reason") },
        "predicates_without_causal_knob" => executed.select { |_, report| report.fetch("causal_knobs").empty? }.keys,
        "causal_identification" => identification.length == 1 ? identification.first : { "status" => "mixed", "records" => identification },
        "interactions" => {
          "tested" => interactions.length,
          "detected" => interactions.count { _1.fetch("status") == "interaction_detected" },
          "unidentifiable" => interactions.count { _1.fetch("status") == "unidentifiable" }
        },
        "by_expression_kind" => kinds.to_h { |kind| [kind, summarize_kind(executed, kind)] }
      }
    end

    def summarize_kind(executed, kind)
      compared = executed.select { |_, report| report.fetch("expressions").key?(kind) }
      atoms = compared.values.flat_map { _1.fetch("expressions").fetch(kind).fetch("atoms") }
      {
        "compared_count" => compared.length,
        "agree" => compared.select { |_, report| report.dig("expressions", kind, "agrees_with_interventions") }.keys,
        "disagree" => compared.reject { |_, report| report.dig("expressions", kind, "agrees_with_interventions") }.keys,
        "disagree_with_only_projected_variables" => compared.select { |_, report| !report.dig("expressions", kind, "agrees_with_interventions") && report.dig("expressions", kind, "fully_projected") }.keys,
        "measured_all_correct" => compared.select { |_, report| report.dig("expressions", kind, "measured")&.fetch("mismatches")&.zero? }.keys,
        "verdict_counts" => compared.values.map { _1.dig("expressions", kind, "verdict") }.tally.sort.to_h,
        "measured_mismatching" => compared.select { |_, report| report.dig("expressions", kind, "measured")&.fetch("mismatches")&.positive? }.keys,
        "base_misfit" => compared.reject { |_, report| report.dig("expressions", kind, "base_misfit_rows").empty? }.keys,
        "atom_classification_counts" => atoms.map { _1.fetch("classification") }.tally.sort.to_h,
        "predicates_with_proxy_atoms" => compared.select { |_, report| report.dig("expressions", kind, "atoms").any? { _1.fetch("classification") != "supported" } }.keys,
        "proxy_condition_count" => compared.sum { |_, report| report.dig("expressions", kind, "proxy_conditions").length },
        "unidentifiable_condition_count" => compared.sum { |_, report| report.dig("expressions", kind, "unidentifiable_conditions").length }
      }
    end
  end
end
