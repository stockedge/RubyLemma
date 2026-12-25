# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/policy_intervention_plan"
require_relative "../lib/rails_formal/policy_intervention_analysis"

# 述語は「active かつ（level が high、または自分が owner）」を実アプリの真の規則とする。
class PolicyInterventionTest < Minitest::Test
  Plan = RailsFormal::PolicyInterventionPlan
  Analysis = RailsFormal::PolicyInterventionAnalysis
  Catalog = RailsFormal::PolicyInterventionCatalog
  LEVEL = "sql_x_aaaaaa_level"
  LEVEL_IS_NIL = "sql_x_aaaaaa_level_is_nil"
  LOOKUP_RAN = "sql_x_aaaaaa_bind0_is_nil"

  def catalog_definition
    {
      "schema_version" => 1,
      "knobs" => {
        "level" => {
          "levels" => %w[none low high], "default_level" => "none", "unobservable_when" => { LOOKUP_RAN => "true" },
          "projections" => [{ "levels" => {
            "none" => { "variables" => { LEVEL => "Set()", LEVEL_IS_NIL => "true" } },
            "low" => { "variables" => { LEVEL => "Set(0)", LEVEL_IS_NIL => "false" } },
            "high" => { "variables" => { LEVEL => "Set(1)", LEVEL_IS_NIL => "false" } }
          } }]
        },
        "active" => {
          "levels" => %w[yes no], "default_level" => "yes",
          "projections" => [{ "levels" => { "yes" => { "variables" => { "account_active" => "true" } }, "no" => { "variables" => { "account_active" => "false" } } } }]
        },
        "owner" => {
          "levels" => %w[other self], "default_level" => "other",
          "projections" => [{ "policies" => ["SamplePolicy"], "levels" => {
            "self" => { "variables" => { "record_owner" => { "same_as" => "actor_id" } } },
            "other" => { "variables" => { "record_owner" => { "different_from" => "actor_id" } } }
          } }]
        },
        "region" => { "levels" => %w[north south], "default_level" => "north", "projections" => [] }
      },
      "constraints" => [{ "if" => { "owner" => "self" }, "requires" => { "level" => %w[low high] }, "reason" => "owner needs a level" }]
    }
  end

  def catalog = Catalog.new(catalog_definition)

  def true_rule(assignment)
    assignment.fetch("active") == "yes" && (assignment.fetch("level") == "high" || assignment.fetch("owner") == "self")
  end

  # level と active と owner を変数にした事実行。lookup_ran が偽の行は level を引く SQL が走らなかった行。
  def fact_row(level:, active:, owner:, lookup_ran: true, result: nil)
    result = true_rule({ "level" => level, "active" => active, "owner" => owner }) if result.nil?
    set = { "none" => "Set()", "low" => "Set(0)", "high" => "Set(1)" }.fetch(level)
    { "example" => "row", "result" => result, "values" => {
      LEVEL => set, LEVEL_IS_NIL => (level == "none").to_s, LOOKUP_RAN => (!lookup_ran).to_s,
      "account_active" => (active == "yes").to_s, "actor_id" => "1", "record_owner" => owner == "self" ? "1" : "2"
    } }
  end

  def facts(rows)
    names = rows.first.fetch("values").keys
    { "policy" => "SamplePolicy", "predicate" => "edit?", "variables" => names.map { { "name" => _1, "type" => "str" } }, "rows" => rows }
  end

  def sample_rows
    [
      fact_row(level: "high", active: "yes", owner: "other"),
      fact_row(level: "none", active: "yes", owner: "other"),
      fact_row(level: "low", active: "yes", owner: "self"),
      fact_row(level: "high", active: "no", owner: "other")
    ]
  end

  def build_plan(rows = sample_rows, multi: false) = Plan.build(catalog:, facts_by_predicate: { "SamplePolicy#edit?" => facts(rows) }, multi_knob: multi)

  # 実アプリの代わりに真の規則で計画を実行する（実行側の spec と同じ形式の結果を作る）。
  def execute(plan, rule: method(:true_rule), multi: false, isolation: { "database" => "transaction_rollback", "cache" => "cleared" })
    scenarios = plan.fetch("scenarios").map do |scenario|
      assignment = scenario.fetch("assignment")
      executed = { "id" => scenario.fetch("id"), "base_results" => { "SamplePolicy#edit?" => rule.call(assignment) },
                   "interventions" => scenario.fetch("interventions").map do |intervention|
                     { "id" => intervention.fetch("id"), "results" => { "SamplePolicy#edit?" => rule.call(assignment.merge(intervention.fetch("knob") => intervention.fetch("to_level"))) } }
                   end }
      if multi
        executed["multi_knob_interventions"] = scenario.fetch("multi_knob_interventions").map do |intervention|
          { "id" => intervention.fetch("id"), "results" => { "SamplePolicy#edit?" => rule.call(assignment.merge(intervention.fetch("changes"))) } }
        end
      end
      executed
    end
    { "scenarios" => scenarios, "unexecutable_predicates" => {}, "isolation" => isolation, "validity" => "valid" }
  end

  def analyze(expressions, rule: method(:true_rule), rows: sample_rows, multi: false, isolation: { "database" => "transaction_rollback", "cache" => "cleared" })
    plan = build_plan(rows, multi:)
    Analysis.analyze(plan:, execution: execute(plan, rule:, multi:, isolation:), catalog:,
                     facts_by_predicate: { "SamplePolicy#edit?" => facts(rows) },
                     expressions_by_kind: { "candidate" => { "SamplePolicy#edit?" => expressions } })
  end

  def comparison(report) = report.dig("predicates", "SamplePolicy#edit?", "expressions", "candidate")

  def test_decode_restores_levels_and_leaves_unobserved_knobs_to_the_default
    row = fact_row(level: "low", active: "no", owner: "self")
    decoded = catalog.decode(row.fetch("values"), row.fetch("values").keys, policy: "SamplePolicy")
    assert_equal({ "level" => "low", "active" => "no", "owner" => "self" }, decoded)
  end

  def test_decode_fails_when_an_observed_knob_matches_no_level
    row = fact_row(level: "low", active: "yes", owner: "other")
    row["values"][LEVEL] = "Set(9)"
    error = assert_raises(Catalog::Error) { catalog.decode(row.fetch("values"), row.fetch("values").keys, policy: "SamplePolicy") }
    assert_match(/knob level matches no decodable level/, error.message)
  end

  def test_projection_restricted_to_a_policy_is_ignored_for_other_policies
    row = fact_row(level: "low", active: "yes", owner: "self")
    decoded = catalog.decode(row.fetch("values"), row.fetch("values").keys, policy: "OtherPolicy")
    refute decoded.key?("owner")
  end

  def test_override_copies_or_offsets_a_related_variable_and_ignores_variables_missing_from_the_facts
    values = fact_row(level: "low", active: "yes", owner: "self").fetch("values")
    assert_equal({ "record_owner" => "2" }, catalog.override("owner", "other", values, values.keys, policy: "SamplePolicy"))
    assert_equal({ "record_owner" => "1" }, catalog.override("owner", "self", values, values.keys, policy: "SamplePolicy"))
    assert_equal({ LEVEL => "Set(1)" }, catalog.override("level", "high", values, [LEVEL], policy: "SamplePolicy"))
    assert_empty catalog.override("region", "south", values, values.keys, policy: "SamplePolicy")
  end

  def test_different_from_needs_an_integer_variable
    values = fact_row(level: "low", active: "yes", owner: "self").fetch("values").merge("actor_id" => "abc")
    assert_raises(Catalog::Error) { catalog.override("owner", "other", values, values.keys, policy: "SamplePolicy") }
  end

  def test_each_distinct_decoded_state_becomes_one_scenario_with_single_knob_interventions
    plan = build_plan
    assert_equal 4, plan.fetch("scenarios").length
    scenario = plan.fetch("scenarios").find { _1.fetch("assignment") == { "level" => "high", "active" => "yes", "owner" => "other", "region" => "north" } }
    assert_equal({ "SamplePolicy#edit?" => { "row_indexes" => [0], "result_counts" => { "true" => 1, "false" => 0 }, "agreed_result" => true } }, scenario.fetch("origins"))
    changed_knobs = scenario.fetch("interventions").map { _1.fetch("knob") }.tally
    assert_equal({ "level" => 2, "active" => 1, "owner" => 1, "region" => 1 }, changed_knobs)
    assert_equal %w[region], plan.dig("predicates", "SamplePolicy#edit?", "unobserved_knobs")
  end

  def test_interventions_that_break_a_constraint_are_listed_as_inapplicable_with_the_reason
    scenario = build_plan.fetch("scenarios").find { _1.fetch("assignment").values_at("level", "owner") == %w[low self] }
    assert_equal [{ "knob" => "level", "from_level" => "low", "to_level" => "none", "reason" => "owner needs a level" }], scenario.fetch("inapplicable_interventions")
  end

  def test_a_row_whose_lookup_did_not_run_expands_to_every_level_of_the_unobservable_knob
    rows = [fact_row(level: "none", active: "no", owner: "other", lookup_ran: false)]
    levels = build_plan(rows).fetch("scenarios").map { _1.dig("assignment", "level") }.sort
    assert_equal %w[high low none], levels
  end

  def test_expansion_drops_states_that_violate_a_constraint_and_fails_when_nothing_is_left
    rows = [fact_row(level: "none", active: "yes", owner: "self", lookup_ran: false)]
    assert_equal %w[high low], build_plan(rows).fetch("scenarios").map { _1.dig("assignment", "level") }.sort
    only_none = [fact_row(level: "none", active: "yes", owner: "self")]
    assert_raises(Plan::Error) { build_plan(only_none) }
  end

  def test_scenario_origins_record_when_rows_of_one_state_disagree
    rows = [fact_row(level: "high", active: "yes", owner: "other"), fact_row(level: "high", active: "yes", owner: "other", result: false)]
    origin = build_plan(rows).fetch("scenarios").first.dig("origins", "SamplePolicy#edit?")
    assert_nil origin.fetch("agreed_result")
    assert_equal({ "true" => 1, "false" => 1 }, origin.fetch("result_counts"))
  end

  def test_the_true_rule_is_recovered_and_its_expression_agrees_with_every_intervention
    report = analyze("(account_active and (#{LEVEL}.contains(1) or (record_owner == actor_id)))")
    assert_equal %w[active level owner], report.dig("predicates", "SamplePolicy#edit?", "causal_knobs")
    assert comparison(report).fetch("agrees_with_interventions")
    assert_empty comparison(report).fetch("base_misfit_rows")
    assert_equal %w[supported], comparison(report).fetch("atoms").map { _1.fetch("classification") }.uniq
  end

  # 式が level の水準（admin 相当の high だけか、low も含むか）を取り違えていれば、名前が同じでも反転の予測が外れる。
  def test_an_expression_with_the_wrong_level_is_caught_at_the_level_not_the_name
    report = analyze("(account_active and (#{LEVEL}.contains(0) or #{LEVEL}.contains(1) or (record_owner == actor_id)))")
    refute comparison(report).fetch("agrees_with_interventions")
    assert_equal %w[level], comparison(report).fetch("spurious_knobs")
    assert_equal({ "outcome" => "predicted_only", "from_level" => "none", "to_level" => "low" }, comparison(report).dig("knob_predictions", "level", "samples").first.slice("outcome", "from_level", "to_level"))
  end

  def test_a_knob_the_expression_cannot_see_is_reported_as_missed
    report = analyze("(#{LEVEL}.contains(1) or (record_owner == actor_id))")
    assert_equal %w[active], comparison(report).fetch("missed_knobs")
  end

  # 実行の痕跡（SQL が行を返したか）に頼る式は、介入で動かせない変数を読む。式の変数は元の値のまま残り、予測が外れる。
  def test_conditions_on_variables_no_knob_projects_are_unprojected_and_mispredict
    report = analyze("(account_active and (not(#{LOOKUP_RAN}) or (record_owner == actor_id)))")
    assert_equal [LOOKUP_RAN], comparison(report).fetch("unprojected_variables")
    assert_includes comparison(report).fetch("atoms").map { _1.fetch("classification") }, "no_knob"
    refute comparison(report).fetch("agrees_with_interventions")
  end

  def test_a_condition_that_follows_a_knob_with_no_causal_effect_is_not_causal
    rule = ->(assignment) { assignment.fetch("active") == "yes" }
    report = analyze("account_active or #{LEVEL}.contains(1)", rule:)
    classification = comparison(report).fetch("atoms").to_h { [_1.fetch("atom"), _1.fetch("classification")] }
    assert_equal "supported", classification.fetch("account_active")
    assert_equal "not_causal", classification.fetch("#{LEVEL}.contains(1)")
  end

  def test_an_expression_that_does_not_even_fit_the_observed_rows_is_reported
    report = analyze("account_active", rows: sample_rows)
    assert_equal 1, comparison(report).fetch("base_misfit_rows").length
  end

  def test_expression_variables_missing_from_the_facts_stop_the_analysis
    error = assert_raises(Analysis::Error) { analyze("unknown_variable") }
    assert_match(/not in the facts/, error.message)
  end

  def test_a_planned_scenario_without_an_execution_result_stops_the_analysis
    plan = build_plan
    execution = execute(plan)
    execution["scenarios"].pop
    error = assert_raises(Analysis::Error) do
      Analysis.analyze(plan:, execution:, catalog:, facts_by_predicate: { "SamplePolicy#edit?" => facts(sample_rows) }, expressions_by_kind: { "candidate" => { "SamplePolicy#edit?" => "account_active" } })
    end
    assert_match(/no execution result/, error.message)
  end

  def test_unexecutable_predicates_are_listed_with_their_reason
    plan = build_plan
    execution = execute(plan).merge("unexecutable_predicates" => { "SamplePolicy#edit?" => "needs an external service" })
    report = Analysis.analyze(plan:, execution:, catalog:, facts_by_predicate: { "SamplePolicy#edit?" => facts(sample_rows) }, expressions_by_kind: { "candidate" => {} })
    assert_equal({ "SamplePolicy#edit?" => "needs an external service" }, report.dig("summary", "unexecutable"))
  end

  # 実アプリでは、active でないと level を引く SQL が走らず、level の変数は空のままになる。
  def measured_values(assignment)
    level_visible = assignment.fetch("active") == "yes"
    set = level_visible ? { "none" => "Set()", "low" => "Set(0)", "high" => "Set(1)" }.fetch(assignment.fetch("level")) : "Set()"
    { LEVEL => set, LEVEL_IS_NIL => (set == "Set()").to_s, LOOKUP_RAN => (!level_visible).to_s, "account_active" => (assignment.fetch("active") == "yes").to_s,
      "actor_id" => "1", "record_owner" => assignment.fetch("owner") == "self" ? "1" : "2" }
  end

  def measured_rows_for(plan)
    rows_by_tag = {}
    plan.fetch("scenarios").each do |scenario|
      rows_by_tag["#{scenario.fetch('id')}|base"] = measured_values(scenario.fetch("assignment"))
      scenario.fetch("interventions").each do |intervention|
        changed = scenario.fetch("assignment").merge(intervention.fetch("knob") => intervention.fetch("to_level"))
        rows_by_tag["#{scenario.fetch('id')}|#{intervention.fetch('id')}"] = measured_values(changed)
      end
    end
    { "SamplePolicy#edit?" => { variables: measured_values(plan.fetch("scenarios").first.fetch("assignment")).keys, rows_by_tag: } }
  end

  def analyze_with_measured(expression)
    plan = build_plan
    Analysis.analyze(plan:, execution: execute(plan), catalog:, facts_by_predicate: { "SamplePolicy#edit?" => facts(sample_rows) },
                     expressions_by_kind: { "candidate" => { "SamplePolicy#edit?" => expression } }, measured_rows: measured_rows_for(plan))
  end

  # 変数が「ノブの値そのもの」でなく「ノブと別の条件の合成」を映す場合、射影で予測すると外れるが、実測の変数で評価すれば当たる。
  def test_measured_variables_show_that_an_expression_predicts_interventions_even_when_the_projection_assumption_fails
    report = analyze_with_measured("(#{LEVEL}.contains(1) or (account_active and (record_owner == actor_id)))")
    refute comparison(report).fetch("agrees_with_interventions")
    assert_equal 0, comparison(report).dig("measured", "mismatches")
    assert_equal %w[SamplePolicy#edit?], report.dig("summary", "by_expression_kind", "candidate", "measured_all_correct")
    assert_equal "matches_causal_knobs", comparison(report).fetch("verdict")
  end

  # level の変数が active の合成を映すので、active を式に書かなくても予測は当たる。ただし式の条件は効いたノブと一致しない。
  def test_an_expression_that_folds_a_gate_into_a_variable_is_predictive_but_its_conditions_differ_from_the_causes
    report = analyze_with_measured("(#{LEVEL}.contains(1) or ((#{LEVEL}.size() > 0) and (record_owner == actor_id)))")
    assert_equal "predictive_but_conditions_differ_from_causes", comparison(report).fetch("verdict")
    assert_equal %w[active], comparison(report).fetch("causal_but_unused_knobs")
  end

  def test_measured_mismatches_are_counted_per_knob_with_the_state_they_happened_in
    report = analyze_with_measured("(#{LEVEL}.contains(1) or (record_owner == actor_id))")
    measured = comparison(report).fetch("measured")
    assert_operator measured.fetch("mismatches"), :>, 0
    assert_equal measured.fetch("mismatches"), measured.fetch("mismatches_by_knob").values.sum
    assert_equal "mispredicts_interventions", comparison(report).fetch("verdict")
    assert_includes measured.fetch("mismatches_by_knob").keys, "active"
    assert measured.fetch("samples").all? { _1.key?("assignment") && _1.key?("label") }
  end

  def test_variables_that_were_not_observed_in_the_intervention_run_stop_the_analysis
    plan = build_plan
    measured = measured_rows_for(plan)
    measured.fetch("SamplePolicy#edit?")[:variables] -= ["account_active"]
    error = assert_raises(Analysis::Error) do
      Analysis.analyze(plan:, execution: execute(plan), catalog:, facts_by_predicate: { "SamplePolicy#edit?" => facts(sample_rows) },
                       expressions_by_kind: { "candidate" => { "SamplePolicy#edit?" => "account_active" } }, measured_rows: measured)
    end
    assert_match(/not observed/, error.message)
  end

  def test_multi_knob_interventions_are_constrained_and_kept_separate_from_single_knob_planning
    plan = build_plan(multi: true)
    assert_equal true, plan.dig("multi_knob", "enabled")
    assert_equal 2, plan.dig("multi_knob", "max_knobs")
    assert_equal "transaction_rollback_or_separate_database_required", plan.dig("execution_contract", "database")
    assert_equal "clear_or_namespace_required", plan.dig("execution_contract", "cache")
    scenario = plan.fetch("scenarios").find { _1.dig("assignment", "owner") == "other" }
    refute_empty scenario.fetch("multi_knob_interventions")
    scenario.fetch("multi_knob_interventions").each do |intervention|
      assert_equal 2, intervention.fetch("changes").length
    end
    constrained = plan.fetch("scenarios").find { _1.dig("assignment", "owner") == "self" }
    constrained.fetch("multi_knob_interventions").each do |intervention|
      assert_nil catalog.violated_constraint(constrained.fetch("assignment").merge(intervention.fetch("changes")))
    end
  end

  def test_isolated_execution_is_required_before_a_flip_is_called_causal
    expressions = "(account_active and (#{LEVEL}.contains(1) or (record_owner == actor_id)))"
    identified = analyze(expressions)
    assert_equal "identified", identified.dig("summary", "causal_identification", "status")
    assert_equal %w[active level owner], identified.dig("predicates", "SamplePolicy#edit?", "causal_knobs")
    refute_empty identified.dig("predicates", "SamplePolicy#edit?", "observed_flip_knobs")

    unidentified = analyze(expressions, isolation: nil)
    predicate = unidentified.dig("predicates", "SamplePolicy#edit?")
    assert_equal "unidentified", unidentified.dig("summary", "causal_identification", "status")
    assert_empty predicate.fetch("causal_knobs")
    refute_empty predicate.fetch("observed_flip_knobs")
    assert_equal "not_causally_identified", predicate.dig("expressions", "candidate", "verdict")
    refute predicate.dig("expressions", "candidate", "agrees_with_interventions")
  end

  def test_an_invalid_scenario_blocks_causal_claims_and_proxy_conditions_are_reported
    expressions = "(account_active and (not(#{LOOKUP_RAN}) or (record_owner == actor_id)))"
    plan = build_plan
    execution = execute(plan)
    execution.fetch("scenarios").first["status"] = "invalid"
    report = Analysis.analyze(plan:, execution:, catalog:, facts_by_predicate: { "SamplePolicy#edit?" => facts(sample_rows) },
                              expressions_by_kind: { "candidate" => { "SamplePolicy#edit?" => expressions } })
    predicate = report.dig("predicates", "SamplePolicy#edit?")
    assert_equal "unidentified", predicate.dig("causal_identification", "status")
    assert(predicate.dig("causal_identification", "reasons").any? { |reason| reason.include?("invalid") })
    assert_empty predicate.fetch("causal_knobs")
    comparison = predicate.dig("expressions", "candidate")
    assert_includes comparison.fetch("unidentifiable_conditions"), LOOKUP_RAN
    refute_empty comparison.fetch("proxy_conditions")
    assert_equal false, comparison.fetch("agrees_with_interventions")
  end

  def test_duplicate_scenario_cannot_overwrite_an_observation
    plan = build_plan
    execution = execute(plan)
    execution["scenarios"] << execution["scenarios"].first.dup
    assert_raises(Analysis::Error) { Analysis.index_execution(plan, execution) }
  end

  def test_malformed_isolation_and_unobserved_interventions_cannot_identify_effects
    plan = build_plan(multi: true)
    [
      ->(e) { e["isolation"] = "cleared" },
      ->(e) { e.delete("validity") },
      ->(e) { e["isolation"]["validity"] = "invalid" },
      ->(e) { e["scenarios"].first["status"] = "unobserved" },
      ->(e) { e["scenarios"].first.fetch("interventions").fetch(0)["status"] = "timeout" },
      ->(e) { e["scenarios"].first.fetch("multi_knob_interventions").fetch(0)["status"] = "invalid" }
    ].each do |invalidate|
      execution = execute(plan, multi: true)
      invalidate.call(execution)
      assert_equal "unidentified", Analysis.causal_identification(execution).fetch("status")
    end
  end

  def test_interaction_detection_compares_a_combined_knob_against_component_single_knob_effects
    rule = ->(assignment) { assignment.fetch("active") == "yes" && assignment.fetch("level") == "high" }
    plan = build_plan(multi: true)
    report = Analysis.analyze(plan:, execution: execute(plan, rule:, multi: true), catalog:,
                              facts_by_predicate: { "SamplePolicy#edit?" => facts(sample_rows) },
                              expressions_by_kind: { "candidate" => { "SamplePolicy#edit?" => "account_active" } })
    interactions = report.dig("predicates", "SamplePolicy#edit?", "interactions")
    assert_operator interactions.fetch("pairs").length, :>, 0
    assert_operator interactions.fetch("detected"), :>, 0
    sample = interactions.fetch("pairs").find { _1.fetch("status") == "interaction_detected" }
    assert_equal %w[active level], sample.fetch("knobs").sort
    refute_equal sample.fetch("actual_combined_result"), sample.fetch("additive_prediction")
  end
end
