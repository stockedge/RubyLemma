# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/policy_expression_distinguisher"
require_relative "../lib/rails_formal/policy_expression_synthesizer"
require_relative "../lib/rails_formal/policy_witness_concretizer"
require_relative "support/rails_leave_policy_probe_client"

# #24 End-to-end loop against the real Rails application and a real relational
# database: Z3 witness -> DB/FactoryBot feasibility adapter -> state
# construction -> HTTP execution -> observation -> resynthesis -> regression
# fixture. The model is a small declared abstraction; the execution is real.
class PolicyWitnessConcretizerRailsTest < Minitest::Test
  Concretizer = RailsFormal::PolicyWitnessConcretizer
  Distinguisher = RailsFormal::PolicyExpressionDistinguisher
  Synthesizer = RailsFormal::PolicyExpressionSynthesizer
  Client = RailsLeavePolicyProbeClient

  OBSERVATION_SCENARIOS = [
    { "id" => "obs-manager-same", "action" => "approve", "actor_role" => "manager", "same_department" => true, "same_actor" => false },
    { "id" => "obs-manager-other", "action" => "approve", "actor_role" => "manager", "same_department" => false, "same_actor" => false },
    { "id" => "obs-member-same", "action" => "approve", "actor_role" => "member", "same_department" => true, "same_actor" => false },
    { "id" => "obs-self-member", "action" => "approve", "actor_role" => "member", "same_department" => true, "same_actor" => true }
  ].freeze

  PAIR = {
    "policy" => "LeavePolicy", "predicate" => "approve?", "pair" => "manager-only vs admin-branch",
    "left" => "not(same_actor) and actor_role == \"manager\" and same_department",
    "right" => "not(same_actor) and ((actor_role == \"manager\" and same_department) or (actor_role == \"admin\" and not(same_department)))"
  }.freeze

  SCHEMA = {
    "models" => {
      "EmployeeRecord" => {
        "attributes" => {
          "role_kind" => { "type" => "string", "enum" => %w[admin manager member], "nullable" => false }
        }
      }
    },
    "witness_map" => {
      "actor_role" => { "model" => "EmployeeRecord", "attribute" => "role_kind", "factory" => "employees" }
    },
    "derived" => %w[same_actor same_department]
  }.freeze

  def setup
    skip "Rails fixture is unavailable" unless Client.available?

    @probe = Client.run(OBSERVATION_SCENARIOS)
  rescue RuntimeError => error
    skip "real Rails database is unavailable: #{error.message.lines.first}" if error.message.match?(/sqlite3|LoadError|cannot load such file/i)

    raise
  end

  def skip_if_no_z3
    executable = ENV["Z3_BIN"] || "z3"
    skip "z3 is not installed" unless system(executable, "--version", out: File::NULL, err: File::NULL)
  end

  def facts_from(probe)
    assert_equal "ok", probe.fetch("status")
    assert_equal "valid", probe.dig("isolation", "validity")
    rows = probe.fetch("scenarios").map do |scenario|
      assert_includes [200, 403], scenario.fetch("http_status")
      variables = scenario.fetch("variables")
      assert_equal (scenario.fetch("http_status") == 200).to_s, variables.fetch("allowed")
      literals = variables.merge("actor_role" => JSON.generate(variables.fetch("actor_role")))
      { "values" => literals, "result" => variables.fetch("allowed") == "true", "example" => scenario.fetch("id") }
    end
    {
      "variables" => [
        { "name" => "actor_role", "type" => "str" },
        { "name" => "same_department", "type" => "bool" },
        { "name" => "same_actor", "type" => "bool" }
      ],
      "rows" => rows,
      "insufficient_observation_groups" => []
    }
  end

  def test_generate_candidates_from_observations_and_replay_the_discovered_gap
    skip_if_no_z3
    facts = facts_from(@probe)
    expression = RailsFormal::PolicyExpression
    left = Synthesizer.synthesize(facts).fetch("expression")
    roles = SCHEMA.dig("models", "EmployeeRecord", "attributes", "role_kind", "enum")
    unseen = roles - facts.fetch("rows").map { |row| JSON.parse(row.dig("values", "actor_role")) }
    assert_equal 1, unseen.size
    # Extend the learned rule at one unobserved, constructible role boundary.
    right = "(#{left}) or (actor_role == #{JSON.generate(unseen.first)} and not(same_actor) and not(same_department))"
    pair = { "policy" => "LeavePolicy", "predicate" => "approve?", "pair" => "unseen role",
             "left" => left, "right" => right }
    [left, right].each do |source|
      facts.fetch("rows").each do |row|
        assert_equal row.fetch("result"), expression.evaluate_row(expression.parse(source), row.fetch("values"))
      end
    end
    Dir.mktmpdir("learned-rails-gap") do |directory|
      executor = lambda do |witness, _, plan:|
        role = plan.fetch("constructions").find { |entry| entry.fetch("attribute") == "role_kind" }.fetch("value")
        scenario = witness.slice("same_actor", "same_department").merge(
          "id" => "generated-gap", "action" => "approve", "actor_role" => role
        )
        observed = facts_from(Client.run([scenario])).fetch("rows").fetch(0)
        { "status" => "observed", "row_values" => observed.fetch("values"),
          "result" => observed.fetch("result"), "trace" => scenario }
      end
      report = Concretizer::ResynthesisLoop.new(
        facts:, pairs: [pair], adapter: Concretizer::FactoryBotAdapter.new(SCHEMA),
        archive: Concretizer::RegressionArchive.new(directory), executor:,
        smt_provider: ->(rows, p) { Distinguisher.distinguish(rows, p.fetch("left"), p.fetch("right")) },
        synthesizer: ->(rows) { Synthesizer.synthesize(rows) }
      ).run(max_rounds: 1)
      result = report.fetch("pairs").fetch(0)
      assert_equal "real_counterexample", result.fetch("classification"), result.inspect
      assert_equal facts.fetch("rows").size + 1, report.fetch("observation_count")
      learned = expression.parse(result.fetch("resynthesis").fetch("expression"))
      report.fetch("observations").each do |row|
        assert_equal row.fetch("result"), expression.evaluate_row(learned, row.fetch("values"))
      end
      paths = Dir.glob(File.join(directory, "*.json"))
      assert_equal 1, paths.length
      archived = JSON.parse(File.read(paths.first))
      replay = facts_from(Client.run([archived.fetch("trace")])).fetch("rows").fetch(0)
      assert_equal archived.fetch("row_values"), replay.fetch("values")
      assert_equal archived.fetch("expected_result"), replay.fetch("result")
      refute_equal replay.fetch("result"), expression.evaluate_row(expression.parse(left), replay.fetch("values"))
      if (path = ENV["RAILS_WITNESS_EVIDENCE"])
        evidence = { "candidates" => pair, "observations" => report.fetch("observations"),
                     "regression" => archived, "resynthesis" => result.fetch("resynthesis"), "replay" => replay }
        File.write(path, JSON.pretty_generate(evidence) + "\n")
      end
    end
  end

  def test_smt_witness_is_concretized_executed_and_archived_against_real_rails
    skip_if_no_z3
    facts = facts_from(@probe)
    pair = PAIR.dup
    pair["witness"] = Distinguisher.distinguish(facts, pair.fetch("left"), pair.fetch("right"),
                                                integer_domain: :observed_with_boundaries).fetch("witness")
    assert_equal "distinguishable", Distinguisher.distinguish(facts, pair.fetch("left"), pair.fetch("right")).fetch("status")

    adapter = Concretizer::FactoryBotAdapter.new(SCHEMA)
    feasibility = adapter.plan(pair.fetch("witness"), facts)
    assert_equal "feasible", feasibility.fetch("status")
    assert_equal "admin", feasibility.fetch("resolved_unseen_values").first.fetch("value")

    Dir.mktmpdir("rails_witness_regressions") do |directory|
      archive = Concretizer::RegressionArchive.new(File.join(directory, "regressions"))
      executor = lambda do |witness, _pair, plan: nil|
        role = plan&.dig("resolved_unseen_values")&.first&.fetch("value") || witness["actor_role"]
        role = "admin" if role == Concretizer::UNSEEN_STRING_MARKER
        scenario = {
          "id" => "witness-execution", "action" => "approve", "actor_role" => role,
          "same_department" => witness.fetch("same_department"), "same_actor" => witness.fetch("same_actor")
        }
        observation = Client.run([scenario]).fetch("scenarios").first
        variables = observation.fetch("variables")
        {
          "status" => "observed",
          "row_values" => variables.merge("actor_role" => JSON.generate(variables.fetch("actor_role"))),
          "result" => variables.fetch("allowed") == "true"
        }
      end
      loop = Concretizer::ResynthesisLoop.new(
        facts: facts, pairs: [pair], adapter: adapter, archive: archive, executor: executor,
        smt_provider: ->(current_facts, current_pair) {
          Distinguisher.distinguish(current_facts, current_pair.fetch("left"), current_pair.fetch("right"),
                                    integer_domain: :observed_with_boundaries)
        },
        synthesizer: ->(current_facts) { Synthesizer.synthesize(current_facts) }
      )
      report = loop.run(max_rounds: 1)
      result = report.fetch("pairs").first

      assert_equal "real_counterexample", result.fetch("classification"), result.inspect
      assert_equal true, result.fetch("counterexample_claimed")
      assert_equal true, result.fetch("new_defect")
      assert_operator report.fetch("observations").length, :>, @probe.fetch("scenarios").length
      saved = Dir.glob(File.join(directory, "regressions", "*.json"))
      assert_equal 1, saved.length
      record = JSON.parse(File.read(saved.first))
      assert_equal "LeavePolicy", record.fetch("policy")
      assert_equal "\"admin\"", record.fetch("row_values").fetch("actor_role")
      assert_equal "true", record.fetch("expected_result").to_s
      refute_equal pair.fetch("left"), result.fetch("expression")
    end
  end

  # A solver timeout or an unrealizable witness must never be counted as a
  # counterexample. This exercises the same loop without executing Rails.
  def test_timeout_and_unrealizable_are_not_real_counterexamples
    facts = facts_from(@probe)
    timeout = Concretizer::ResynthesisLoop.new(
      facts: facts, pairs: [PAIR.dup],
      smt_provider: ->(*) { { "status" => "solver_unavailable", "reason" => "z3 missing" } },
      executor: ->(*) { raise "must not run" }
    ).run.fetch("pairs").first
    assert_equal "solver_unavailable", timeout.fetch("classification")
    assert_equal false, timeout.fetch("counterexample_claimed")

    unrealizable = Concretizer::ResynthesisLoop.new(
      facts: facts, pairs: [PAIR.dup],
      smt_provider: ->(*) { { "status" => "distinguishable", "witness" => { "actor_role" => "admin", "same_department" => false, "same_actor" => false } } },
      executor: ->(*) { raise "must not run" },
      adapter: Concretizer::FactoryBotAdapter.new(SCHEMA.merge(
        "models" => SCHEMA.fetch("models").merge(
          "EmployeeRecord" => { "attributes" => { "role_kind" => { "type" => "string", "enum" => %w[manager member], "nullable" => false } } }
        )
      ))
    ).run.fetch("pairs").first
    assert_equal "unrealizable_proved", unrealizable.fetch("classification")
    assert_equal false, unrealizable.fetch("counterexample_claimed")
  end
end
