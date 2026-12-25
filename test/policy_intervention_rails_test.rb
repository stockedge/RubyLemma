# frozen_string_literal: true

require "json"
require "minitest/autorun"
require_relative "../lib/rails_formal/policy_intervention_plan"
require_relative "../lib/rails_formal/policy_intervention_analysis"
require_relative "support/rails_leave_policy_probe_client"

# #25 Constrained single/multi-knob interventions executed through the real
# Rails application. Each scenario and each intervention runs against a real
# SQLite database inside a rollback transaction; the report distinguishes
# causal flips from proxy conditions and unidentifiable interactions.
class PolicyInterventionRailsTest < Minitest::Test
  Plan = RailsFormal::PolicyInterventionPlan
  Analysis = RailsFormal::PolicyInterventionAnalysis
  Catalog = RailsFormal::PolicyInterventionCatalog
  Client = RailsLeavePolicyProbeClient
  PREDICATE = "LeavePolicy#approve?"

  OBSERVATION_SCENARIOS = [
    { "id" => "obs-manager-same", "action" => "approve", "actor_role" => "manager", "same_department" => true, "same_actor" => false },
    { "id" => "obs-manager-other", "action" => "approve", "actor_role" => "manager", "same_department" => false, "same_actor" => false },
    { "id" => "obs-member-same", "action" => "approve", "actor_role" => "member", "same_department" => true, "same_actor" => false },
    { "id" => "obs-self-member", "action" => "approve", "actor_role" => "member", "same_department" => true, "same_actor" => true }
  ].freeze

  def catalog_definition
    {
      "schema_version" => 1,
      "knobs" => {
        "actor_role" => {
          "levels" => %w[member manager admin], "default_level" => "member",
          "projections" => [{ "levels" => {
            "member" => { "variables" => { "actor_role" => "\"member\"" } },
            "manager" => { "variables" => { "actor_role" => "\"manager\"" } },
            "admin" => { "variables" => { "actor_role" => "\"admin\"" } }
          } }]
        },
        "same_department" => {
          "levels" => %w[no yes], "default_level" => "no",
          "projections" => [{ "levels" => {
            "no" => { "variables" => { "same_department" => "false" } },
            "yes" => { "variables" => { "same_department" => "true" } }
          } }]
        },
        "same_actor" => {
          "levels" => %w[no yes], "default_level" => "no",
          "projections" => [{ "levels" => {
            "no" => { "variables" => { "same_actor" => "false" } },
            "yes" => { "variables" => { "same_actor" => "true" } }
          } }]
        }
      },
      "constraints" => []
    }
  end

  def setup
    skip "Rails fixture is unavailable" unless Client.available?

    @probe = Client.run(OBSERVATION_SCENARIOS)
  rescue RuntimeError => error
    skip "real Rails database is unavailable: #{error.message.lines.first}" if error.message.match?(/sqlite3|LoadError|cannot load such file/i)

    raise
  end

  def facts
    rows = @probe.fetch("scenarios").map do |scenario|
      variables = scenario.fetch("variables")
      literals = variables.merge("actor_role" => JSON.generate(variables.fetch("actor_role")))
      { "values" => literals, "result" => variables.fetch("allowed") == "true" }
    end
    {
      "policy" => "LeavePolicy", "predicate" => "approve?",
      "variables" => [
        { "name" => "actor_role", "type" => "str" },
        { "name" => "same_department", "type" => "bool" },
        { "name" => "same_actor", "type" => "bool" }
      ],
      "rows" => rows
    }
  end

  def scenario_from(assignment)
    {
      "action" => "approve",
      "actor_role" => assignment.fetch("actor_role"),
      "same_department" => assignment.fetch("same_department") == "yes",
      "same_actor" => assignment.fetch("same_actor") == "yes"
    }
  end

  def execute_plan(plan)
    requests = []
    plan.fetch("scenarios").each do |scenario|
      requests << scenario_from(scenario.fetch("assignment")).merge("id" => scenario.fetch("id"))
      scenario.fetch("interventions").each do |intervention|
        requests << scenario_from(scenario.fetch("assignment").merge(intervention.fetch("knob") => intervention.fetch("to_level"))).merge("id" => intervention.fetch("id"))
      end
      scenario.fetch("multi_knob_interventions").each do |intervention|
        requests << scenario_from(scenario.fetch("assignment").merge(intervention.fetch("changes"))).merge("id" => intervention.fetch("id"))
      end
    end
    probe = Client.run(requests)
    by_id = probe.fetch("scenarios").to_h { [_1.fetch("id"), _1] }
    execution = {
      "scenarios" => plan.fetch("scenarios").map do |scenario|
        base = by_id.fetch(scenario.fetch("id"))
        {
          "id" => scenario.fetch("id"),
          "base_results" => { PREDICATE => base.fetch("variables").fetch("allowed") == "true" },
          "interventions" => scenario.fetch("interventions").map do |intervention|
            observed = by_id.fetch(intervention.fetch("id"))
            { "id" => intervention.fetch("id"), "results" => { PREDICATE => observed.fetch("variables").fetch("allowed") == "true" } }
          end,
          "multi_knob_interventions" => scenario.fetch("multi_knob_interventions").map do |intervention|
            observed = by_id.fetch(intervention.fetch("id"))
            { "id" => intervention.fetch("id"), "results" => { PREDICATE => observed.fetch("variables").fetch("allowed") == "true" } }
          end,
          "status" => "valid"
        }
      end,
      "unexecutable_predicates" => {},
      "isolation" => probe.fetch("isolation"),
      "validity" => "valid"
    }
    [execution, by_id, probe]
  end

  def measured_rows(plan, by_id)
    variables = facts.fetch("variables").map { _1.fetch("name") }
    rows_by_tag = {}
    plan.fetch("scenarios").each do |scenario|
      base = by_id.fetch(scenario.fetch("id")).fetch("variables")
      rows_by_tag["#{scenario.fetch('id')}|base"] = base.merge("actor_role" => JSON.generate(base.fetch("actor_role")))
      scenario.fetch("interventions").each do |intervention|
        observed = by_id.fetch(intervention.fetch("id")).fetch("variables")
        rows_by_tag["#{scenario.fetch('id')}|#{intervention.fetch('id')}"] = observed.merge("actor_role" => JSON.generate(observed.fetch("actor_role")))
      end
    end
    { PREDICATE => { variables: variables, rows_by_tag: rows_by_tag } }
  end

  def test_real_single_and_multi_knob_interventions_identify_causes
    plan = Plan.build(catalog: Catalog.new(catalog_definition), facts_by_predicate: { PREDICATE => facts }, multi_knob: true)
    assert_equal true, plan.dig("multi_knob", "enabled")
    assert_equal "transaction_rollback_or_separate_database_required", plan.dig("execution_contract", "database")
    assert_equal "clear_or_namespace_required", plan.dig("execution_contract", "cache")

    execution, by_id, probe = execute_plan(plan)
    assert_equal "SQLite", probe.dig("database", "adapter")
    assert_equal "transaction_rollback", probe.dig("isolation", "database")
    assert_equal "cleared", probe.dig("isolation", "cache")

    expression = "not(same_actor) and (actor_role == \"admin\" or (actor_role == \"manager\" and same_department))"
    report = Analysis.analyze(
      plan:, execution:,
      catalog: Catalog.new(catalog_definition), facts_by_predicate: { PREDICATE => facts },
      expressions_by_kind: { "candidate" => { PREDICATE => expression } },
      measured_rows: measured_rows(plan, by_id)
    )
    predicate = report.fetch("predicates").fetch(PREDICATE)
    comparison = predicate.fetch("expressions").fetch("candidate")

    assert_equal "identified", report.dig("summary", "causal_identification", "status"), report.dig("summary", "causal_identification").inspect
    assert_equal %w[actor_role same_actor same_department], predicate.fetch("causal_knobs")
    assert_equal "matches_causal_knobs", comparison.fetch("verdict")
    assert_equal true, comparison.fetch("agrees_with_interventions")
    assert_equal 0, comparison.dig("measured", "mismatches")
    assert_operator predicate.dig("interactions", "detected"), :>, 0
    detected_pairs = predicate.dig("interactions", "pairs").select { _1.fetch("status") == "interaction_detected" }.map { _1.fetch("knobs").sort }
    assert_includes detected_pairs, %w[actor_role same_actor]
    interaction = predicate.dig("interactions", "pairs").find { _1.fetch("status") == "interaction_detected" }
    refute_equal interaction.fetch("additive_prediction"), interaction.fetch("actual_combined_result")
  end

  def test_unrecorded_isolation_keeps_flips_observational_not_causal
    plan = Plan.build(catalog: Catalog.new(catalog_definition), facts_by_predicate: { PREDICATE => facts })
    execution, = execute_plan(plan)
    execution.delete("isolation")
    expression = "not(same_actor) and (actor_role == \"admin\" or (actor_role == \"manager\" and same_department))"
    report = Analysis.analyze(
      plan:, execution:, catalog: Catalog.new(catalog_definition),
      facts_by_predicate: { PREDICATE => facts },
      expressions_by_kind: { "candidate" => { PREDICATE => expression } }
    )
    predicate = report.fetch("predicates").fetch(PREDICATE)
    assert_equal "unidentified", report.dig("summary", "causal_identification", "status")
    assert_empty predicate.fetch("causal_knobs")
    refute_empty predicate.fetch("observed_flip_knobs")
    assert_equal "not_causally_identified", predicate.dig("expressions", "candidate", "verdict")
  end
end
