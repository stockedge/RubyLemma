# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/policy_witness_concretizer"
require_relative "../tools/concretize_policy_witnesses"

class PolicyWitnessConcretizerTest < Minitest::Test
  Concretizer = RailsFormal::PolicyWitnessConcretizer
  Tool = ConcretizePolicyWitnesses

  # rspec_policy_observer.rb が書く観測の形。role_row は SQL で読んだロール行（無ければ行数 0）。
  def observation(role:, owner_is_viewer:, result:, predicate: "view?")
    role_rows = role ? [{ "id" => "uuid-9", "role" => role }] : []
    {
      "policy" => "DocumentPolicy", "predicate" => predicate,
      "inputs" => { "tenant_user" => { "status" => "active" }, "record" => { "owner_is_viewer" => owner_is_viewer }, "arguments" => [] },
      "call_tree" => [],
      "sql_reads" => [{ "name" => "Role Load", "tables" => ["roles"], "signature" => "abc123", "binds" => [], "row_count" => role_rows.length, "rows" => role_rows }],
      "result" => result
    }
  end

  def pool_observations
    [observation(role: nil, owner_is_viewer: false, result: false), observation(role: "admin", owner_is_viewer: false, result: true),
     observation(role: nil, owner_is_viewer: true, result: true)]
  end

  def facts_from(observations)
    Dir.mktmpdir do |directory|
      path = File.join(directory, "pool.jsonl")
      File.write(path, observations.each_with_index.map { |entry, index| JSON.generate("example" => { "location" => "pool:#{index}" }, "observations" => [entry]) }.join("\n"))
      PolicyObservationsToQuint.build_facts(path, policy: "DocumentPolicy", predicate: "view?", oracle_min_depth: 99)
    end
  end

  def test_rebuilt_row_matches_the_fact_table_row_of_the_same_observation
    observations = pool_observations
    facts = facts_from(observations)

    rebuilt = observations.map { [Concretizer.observed_row_values(_1, facts), _1.fetch("result")] }

    assert_equal facts.fetch("rows").map { [_1.fetch("values"), _1.fetch("result")] }, rebuilt
  end

  def test_a_variable_absent_from_the_new_observation_takes_the_default_and_is_marked_nil
    facts = facts_from(pool_observations)
    row = Concretizer.observed_row_values(observation(role: nil, owner_is_viewer: false, result: false), facts)

    assert_equal "0", row.fetch("sql_roles_abc123_row_count")
    assert_equal "Set()", row.fetch("sql_roles_abc123_role")
    assert_equal "true", row.fetch("sql_roles_abc123_role_is_nil")
  end

  def test_an_observation_whose_kind_differs_from_the_fact_table_stops_instead_of_being_coerced
    facts = facts_from(pool_observations)
    wrong = observation(role: nil, owner_is_viewer: false, result: false)
    wrong["inputs"]["record"]["owner_is_viewer"] = "yes"

    error = assert_raises(Concretizer::Error) { Concretizer.observed_row_values(wrong, facts) }
    assert_match(/record_owner_is_viewer.*kind str does not match.*bool/, error.message)
  end

  def pair_of(left, right, witness = {})
    { "policy" => "DocumentPolicy", "predicate" => "view?", "pair" => "a vs b", "left" => left, "right" => right, "witness" => witness }
  end

  # role=admin なら実結果は true。left（owner だけ）は false と予測するので反証される。
  def test_the_expression_that_disagrees_with_the_real_result_is_reported_as_falsified
    facts = facts_from(pool_observations)
    pair = pair_of("sql_roles_abc123_row_count > 0", "record_owner_is_viewer")
    admin_not_owner = observation(role: "admin", owner_is_viewer: false, result: true)

    judgement = Concretizer.judge_attempt(pair, admin_not_owner, facts)

    assert judgement.fetch("distinguishes")
    assert_equal ["right"], judgement.fetch("falsified_expressions")
  end

  def test_both_expressions_are_falsified_when_they_agree_with_each_other_but_not_with_the_result
    facts = facts_from(pool_observations)
    pair = pair_of("record_owner_is_viewer", "record_owner_is_viewer and not(record_owner_is_viewer) or record_owner_is_viewer")

    judgement = Concretizer.judge_attempt(pair, observation(role: nil, owner_is_viewer: true, result: false), facts)

    refute judgement.fetch("distinguishes")
    assert_equal %w[left right], judgement.fetch("falsified_expressions")
  end

  def attempt_with(distinguishes:, actual:, left:, right:, id: "p00-a1", mismatched: {})
    { "attempt_id" => id, "outcome" => "observed",
      "judgement" => { "distinguishes" => distinguishes, "actual_result" => actual, "left_prediction" => left, "right_prediction" => right,
                       "falsified_expressions" => [("left" if left != actual), ("right" if right != actual)].compact,
                       "witness_comparison" => { "mismatched" => mismatched } } }
  end

  def test_conclusion_names_the_side_that_the_real_result_contradicts
    left_wrong = Concretizer.conclude(pair_of("a", "b"), planning_notes: [], attempts: [attempt_with(distinguishes: true, actual: true, left: false, right: true)])
    right_wrong = Concretizer.conclude(pair_of("a", "b"), planning_notes: [], attempts: [attempt_with(distinguishes: true, actual: false, left: false, right: true)])

    assert_equal "constructed_and_falsified_left", left_wrong.fetch("conclusion")
    assert_equal "constructed_and_falsified_right", right_wrong.fetch("conclusion")
  end

  def test_a_distinguishing_attempt_that_misses_some_witness_variables_is_flagged_as_not_exact
    attempt = attempt_with(distinguishes: true, actual: false, left: true, right: false, mismatched: { "x" => { "witness" => 1, "observed" => 0 } })

    conclusion = Concretizer.conclude(pair_of("a", "b"), planning_notes: [], attempts: [attempt])

    assert_equal false, conclusion.fetch("witness_reproduced_exactly")
  end

  def test_the_first_distinguishing_attempt_decides_even_when_an_earlier_one_did_not_distinguish
    attempts = [attempt_with(distinguishes: false, actual: true, left: true, right: true, id: "p00-a1"),
                attempt_with(distinguishes: true, actual: true, left: false, right: true, id: "p00-a2")]

    conclusion = Concretizer.conclude(pair_of("a", "b"), planning_notes: [], attempts:)

    assert_equal "p00-a2", conclusion.fetch("deciding_attempt")
  end

  # 採用された試行が left を反証していても、別の試行で right も反証されていれば、結論の側だけでは分からないので全試行分を残す。
  def test_the_other_expression_falsified_in_a_non_deciding_attempt_is_still_recorded
    attempts = [attempt_with(distinguishes: false, actual: false, left: true, right: true, id: "p00-a1"),
                attempt_with(distinguishes: true, actual: true, left: false, right: true, id: "p00-a2")]

    conclusion = Concretizer.conclude(pair_of("a", "b"), planning_notes: [], attempts:)

    assert_equal "constructed_and_falsified_left", conclusion.fetch("conclusion")
    assert_equal({ "left" => %w[p00-a1 p00-a2], "right" => ["p00-a1"] }, conclusion.fetch("falsified_in_attempts"))
  end

  def test_built_states_that_never_distinguish_are_not_reported_as_infeasible
    attempt = attempt_with(distinguishes: false, actual: false, left: true, right: true)

    conclusion = Concretizer.conclude(pair_of("a", "b"), planning_notes: [], attempts: [attempt])

    assert_equal "constructed_but_not_distinguishing", conclusion.fetch("conclusion")
    assert_equal ["p00-a1"], conclusion.fetch("attempts_where_both_expressions_were_falsified")
  end

  def test_nothing_observed_is_unresolved_with_every_reason_kept
    attempts = [{ "attempt_id" => "p00-a1", "outcome" => "unresolved", "reason" => "build failed: ActiveRecord::RecordInvalid: invalid" }]
    notes = [{ "severity" => "blocking", "message" => "no knob controls the variable" }, { "severity" => "info", "message" => "ignored" }]

    conclusion = Concretizer.conclude(pair_of("a", "b"), planning_notes: notes, attempts:)

    assert_equal "unresolved", conclusion.fetch("conclusion")
    assert_equal ["no knob controls the variable", "p00-a1: build failed: ActiveRecord::RecordInvalid: invalid"], conclusion.fetch("unresolved_reasons")
  end

  def test_unresolved_without_any_reason_is_a_bug_and_stops
    assert_raises(Concretizer::Error) { Concretizer.conclude(pair_of("a", "b"), planning_notes: [], attempts: []) }
  end

  def test_witness_comparison_separates_matches_mismatches_and_unseen_strings
    facts = facts_from(pool_observations)
    row = Concretizer.observed_row_values(observation(role: "admin", owner_is_viewer: false, result: true), facts)
    witness = { "record_owner_is_viewer" => false, "sql_roles_abc123_row_count" => 3, "sql_roles_abc123_role" => { "non_empty" => true, "contains" => [] }, "not_a_variable" => 1 }

    comparison = Concretizer.compare_with_witness(witness, row, facts)

    assert_equal %w[record_owner_is_viewer sql_roles_abc123_role], comparison.fetch("matched")
    assert_equal({ "sql_roles_abc123_row_count" => { "witness" => 3, "observed" => 1 } }, comparison.fetch("mismatched"))
    assert_equal ["not_a_variable"], comparison.fetch("not_comparable")
  end

  def test_summary_counts_every_conclusion_kind_including_empty_ones
    summary = Concretizer.summarize([{ "conclusion" => "unresolved" }, { "conclusion" => "constructed_and_falsified_left" }])

    assert_equal({ "constructed_and_falsified_left" => 1, "constructed_and_falsified_right" => 0, "constructed_but_not_distinguishing" => 0,
                   "unrealizable_proved" => 0, "timeout" => 0, "unresolved" => 1, "total" => 2 }, summary)
  end

  def test_conclude_distinguishes_unrealizable_and_timeout_attempts
    unrealizable = Concretizer.conclude(pair_of("a", "b"), planning_notes: [],
                                        attempts: [{ "attempt_id" => "p00-a1", "outcome" => "unrealizable_proved", "reason" => "enum constraint" }])
    assert_equal "unrealizable_proved", unrealizable.fetch("conclusion")
    assert_equal "unrealizable_proved", unrealizable.fetch("classification")
    refute unrealizable.key?("witness_reproduced_exactly")

    timed_out = Concretizer.conclude(pair_of("a", "b"), planning_notes: [],
                                     attempts: [{ "attempt_id" => "p00-a1", "outcome" => "timeout", "reason" => "execution timeout" }])
    assert_equal "timeout", timed_out.fetch("conclusion")
    assert_equal "timeout", timed_out.fetch("classification")
  end

  # 正常系: 観測の description から attempt= を拾い、再構成した行で式を評価して結論まで進む。
  def test_judge_follows_an_observed_attempt_through_to_the_conclusion
    pool = pool_observations
    facts = facts_from(pool)
    Dir.mktmpdir do |directory|
      path = ->(name) { File.join(directory, name) }
      Dir.mkdir(path.("facts"))
      File.write(path.("facts/DocumentPolicy__view.json"), JSON.generate(facts))
      pairs = [{ "policy" => "DocumentPolicy", "predicate" => "view?", "pair" => "a vs b", "left" => "record_owner_is_viewer", "right" => "sql_roles_abc123_row_count > 0",
                 "status" => "distinguishable", "witness" => { "record_owner_is_viewer" => false, "sql_roles_abc123_row_count" => 1 } }]
      File.write(path.("pairs.json"), JSON.generate(pairs))
      plan = [{ "pair_index" => 0, "policy" => "DocumentPolicy", "predicate" => "view?", "pair" => "a vs b", "notes" => [],
                "attempts" => [{ "attempt_id" => "p00-a1", "knobs" => { "role" => "admin" }, "why" => "test" }] }]
      File.write(path.("plan.json"), JSON.generate(plan))
      record = { "example" => { "location" => "spec:1", "description" => "witness attempt=p00-a1 DocumentPolicy#view?", "status" => "passed" },
                 "observations" => [observation(role: "admin", owner_is_viewer: false, result: true)] }
      File.write(path.("observations.jsonl"), JSON.generate(record))
      File.write(path.("log.jsonl"), JSON.generate("attempt_id" => "p00-a1", "phase" => "observed", "constructed_state" => { "role" => "admin" }))

      conclusion = Tool.judge(pairs_path: path.("pairs.json"), plan_path: path.("plan.json"), observations_path: path.("observations.jsonl"),
                              attempt_log_path: path.("log.jsonl"), facts_directory: path.("facts")).first

      assert_equal "constructed_and_falsified_left", conclusion.fetch("conclusion")
      assert_equal true, conclusion.fetch("witness_reproduced_exactly")
      assert_equal({ "role" => "admin" }, conclusion.dig("attempts", 0, "constructed_state"))
    end
  end

  # ツール全体: 計画 → 観測と試行ログ → 判定。ログに「構築失敗」とあれば unresolved、無い試行は実行漏れとして止まる。
  def test_judge_marks_a_failed_build_unresolved_and_stops_on_an_attempt_that_was_never_run
    facts = facts_from(pool_observations)
    Dir.mktmpdir do |directory|
      path = ->(name) { File.join(directory, name) }
      Dir.mkdir(path.("facts"))
      File.write(path.("facts/DocumentPolicy__view.json"), JSON.generate(facts))
      pairs = [{ "policy" => "DocumentPolicy", "predicate" => "view?", "pair" => "a vs b", "left" => "record_owner_is_viewer", "right" => "sql_roles_abc123_row_count > 0",
                 "status" => "distinguishable", "witness" => {} }]
      File.write(path.("pairs.json"), JSON.generate(pairs))
      attempt = { "attempt_id" => "p00-a1", "knobs" => {}, "why" => "test" }
      plan = [{ "pair_index" => 0, "policy" => "DocumentPolicy", "predicate" => "view?", "pair" => "a vs b", "notes" => [], "attempts" => [attempt] }]
      File.write(path.("plan.json"), JSON.generate(plan))
      File.write(path.("observations.jsonl"), "")
      judge = ->(log_lines) do
        File.write(path.("log.jsonl"), log_lines)
        Tool.judge(pairs_path: path.("pairs.json"), plan_path: path.("plan.json"), observations_path: path.("observations.jsonl"),
                   attempt_log_path: path.("log.jsonl"), facts_directory: path.("facts"))
      end

      conclusions = judge.call(JSON.generate("attempt_id" => "p00-a1", "phase" => "build", "error" => "RuntimeError: boom"))
      assert_equal "unresolved", conclusions.first.fetch("conclusion")
      assert_match(/build failed: RuntimeError: boom/, conclusions.first.fetch("unresolved_reasons").join)

      assert_raises(Tool::Error) { judge.call("") }
    end
  end

  def factory_schema
    {
      "models" => {
        "Document" => { "attributes" => { "owner_is_viewer" => { "type" => "bool", "nullable" => false } } },
        "Role" => { "attributes" => { "name" => { "type" => "string", "enum" => %w[admin viewer], "unique" => true, "nullable" => false } } },
        "Policy" => { "attributes" => { "used" => { "type" => "int", "range" => { "min" => 0, "max" => 30 } } } }
      },
      "witness_map" => {
        "record_owner_is_viewer" => { "model" => "Document", "attribute" => "owner_is_viewer", "factory" => "documents" },
        "sql_roles_abc123_role" => { "model" => "Role", "attribute" => "name", "factory" => "roles" },
        "used" => { "model" => "Policy", "attribute" => "used", "factory" => "policies" }
      }
    }
  end

  def adapter_facts
    facts = facts_from(pool_observations)
    facts["variables"] << { "name" => "used", "type" => "int" }
    facts
  end

  def test_factory_bot_adapter_turns_a_feasible_witness_into_constructions
    plan = Concretizer::FactoryBotAdapter.new(factory_schema).plan(
      { "record_owner_is_viewer" => false, "sql_roles_abc123_role" => { "non_empty" => true, "contains" => ["admin"] }, "used" => 3 },
      adapter_facts
    )
    assert_equal "feasible", plan.fetch("status")
    assert_equal 3, plan.fetch("constructions").length
    assert_includes plan.fetch("factory_calls"), "roles.create!(name: \"admin\")"
  end

  def test_factory_bot_adapter_proves_unrealizable_only_from_declared_db_constraints
    enum = Concretizer::FactoryBotAdapter.new(factory_schema).plan(
      { "sql_roles_abc123_role" => { "non_empty" => true, "contains" => ["superuser"] } }, adapter_facts
    )
    assert_equal "unrealizable", enum.fetch("status")
    assert_includes enum.fetch("reason"), "DB enum"

    range = Concretizer::FactoryBotAdapter.new(factory_schema).plan({ "used" => 99 }, adapter_facts)
    assert_equal "unrealizable", range.fetch("status")
    assert_includes range.fetch("reason"), "upper bound"

    duplicate = Concretizer::FactoryBotAdapter.new(factory_schema).plan(
      { "sql_roles_abc123_role" => { "non_empty" => true, "contains" => %w[admin admin] } }, adapter_facts
    )
    assert_equal "unrealizable", duplicate.fetch("status")
    assert_includes duplicate.fetch("reason"), "unique constraint"
  end

  def test_factory_bot_adapter_keeps_unmapped_or_unseen_values_unresolved
    unmapped = Concretizer::FactoryBotAdapter.new(factory_schema).plan({ "mystery" => 1 }, adapter_facts)
    assert_equal "unresolved", unmapped.fetch("status")
    assert_includes unmapped.fetch("reason"), "no FactoryBot mapping"

    unseen = Concretizer::FactoryBotAdapter.new(factory_schema).plan(
      { "record_owner_is_viewer" => Concretizer::UNSEEN_STRING_MARKER }, adapter_facts
    )
    assert_equal "unresolved", unseen.fetch("status")
    assert_match(/not observed|no enum/, unseen.fetch("reason"))
  end

  # #24 An unobserved string can name the single enum value that the observed
  # rows did not contain. That is a real resolution, not a guess; ambiguity and
  # a missing enum stay unresolved.
  def test_factory_bot_adapter_resolves_a_unique_unobserved_enum_value
    witness = { "sql_roles_abc123_role" => { "non_empty" => true, "contains" => ["<value not seen in observations>"] } }
    plan = Concretizer::FactoryBotAdapter.new(factory_schema).plan(witness, adapter_facts)
    assert_equal "feasible", plan.fetch("status")
    assert_equal [{ "variable" => "sql_roles_abc123_role", "value" => "viewer", "basis" => "unique_unobserved_enum_value" }],
                 plan.fetch("resolved_unseen_values")
    assert_includes plan.fetch("factory_calls"), "roles.create!(name: \"viewer\")"

    ambiguous_schema = factory_schema.merge("models" => factory_schema.fetch("models").merge(
      "Role" => { "attributes" => { "name" => { "type" => "string", "enum" => %w[admin viewer superuser], "nullable" => false } } }
    ))
    ambiguous = Concretizer::FactoryBotAdapter.new(ambiguous_schema).plan(witness, adapter_facts)
    assert_equal "unresolved", ambiguous.fetch("status")
    assert_match(/ambiguous/, ambiguous.fetch("reason"))
  end

  def loop_pair
    { "policy" => "DocumentPolicy", "predicate" => "view?", "pair" => "owner vs sql",
      "left" => "record_owner_is_viewer", "right" => "sql_roles_abc123_row_count > 0" }
  end

  def loop_row_values
    { "record_owner_is_viewer" => "true", "sql_roles_abc123_row_count" => "0",
      "sql_roles_abc123_role" => "Set()", "sql_roles_abc123_role_is_nil" => "true" }
  end

  def test_resynthesis_loop_reports_a_real_counterexample_only_after_an_observed_run_and_archives_it
    Dir.mktmpdir do |directory|
      archive = Concretizer::RegressionArchive.new(File.join(directory, "regressions"))
      witness = { "record_owner_is_viewer" => true, "sql_roles_abc123_row_count" => 0 }
      smt = ->(_facts, _pair) { { "status" => "distinguishable", "witness" => witness } }
      facts = facts_from(pool_observations)
      row_values = Concretizer.observed_row_values(observation(role: "admin", owner_is_viewer: true, result: true), facts)
      executor = ->(_witness, _pair, plan: nil) { { "status" => "observed", "row_values" => row_values, "result" => false } }
      loop = Concretizer::ResynthesisLoop.new(
        facts:, pairs: [pair_of("record_owner_is_viewer", "not(record_owner_is_viewer)")], smt_provider: smt, executor:, archive:
      )
      report = loop.run(max_rounds: 1)
      result = report.fetch("pairs").first

      assert_equal "real_counterexample", result.fetch("classification")
      assert_equal true, result.fetch("counterexample_claimed")
      assert_equal true, result.fetch("new_defect")
      assert_equal "left", result.dig("attempts", 0, "judgement", "falsified_expressions").first
      assert_equal 1, Dir.glob(File.join(directory, "regressions", "*.json")).length
      saved = JSON.parse(File.read(Dir.glob(File.join(directory, "regressions", "*.json")).first))
      assert_equal false, saved.fetch("expected_result")
      assert_equal "DocumentPolicy", saved.fetch("policy")
    end
  end

  def test_missing_or_malformed_solver_evidence_cannot_establish_equivalence_or_trigger_execution
    [nil, {}, false, { "status" => "sat" }, { "status" => "distinguishable", "witness" => nil }].each do |response|
      result = Concretizer::ResynthesisLoop.new(
        facts: facts_from(pool_observations), pairs: [loop_pair], smt_provider: ->(*) { response },
        executor: ->(*) { flunk "invalid solver output reached executor" }
      ).run.fetch("pairs").first
      assert_equal "unresolved", result.fetch("classification")
      assert_equal "invalid_solver_response", result.fetch("stop_reason")
    end
  end

  def test_executor_rejection_is_not_a_proof_of_unrealizability
    result = Concretizer::ResynthesisLoop.new(
      facts: facts_from(pool_observations), pairs: [loop_pair],
      smt_provider: ->(*) { { "status" => "distinguishable", "witness" => {} } },
      executor: ->(*) { { "status" => "unrealizable", "reason" => "factory failed" } }
    ).run.fetch("pairs").first
    assert_equal "unresolved", result.fetch("classification")
    assert_equal "unverified_unrealizable", result.fetch("stop_reason")
    refute result.fetch("counterexample_claimed")
  end

  def test_resynthesis_loop_keeps_timeout_and_unrealizable_separate_and_never_claims_a_counterexample
    facts = facts_from(pool_observations)
    unavailable = Concretizer::ResynthesisLoop.new(
      facts:, pairs: [loop_pair], smt_provider: ->(_facts, _pair) { { "status" => "solver_unavailable", "reason" => "z3 missing" } },
      executor: ->(*) { raise "must not run" }
    ).run.fetch("pairs").first
    assert_equal "solver_unavailable", unavailable.fetch("classification")
    assert_equal false, unavailable.fetch("counterexample_claimed")
    assert_equal "solver_unavailable", unavailable.fetch("stop_reason")

    timeout = Concretizer::ResynthesisLoop.new(
      facts:, pairs: [loop_pair], smt_provider: ->(_facts, _pair) { { "status" => "timeout", "reason" => "tlimit" } },
      executor: ->(*) { raise "must not run" }
    ).run.fetch("pairs").first
    assert_equal "timeout", timeout.fetch("classification")
    assert_equal false, timeout.fetch("counterexample_claimed")

    adapter = Concretizer::FactoryBotAdapter.new(factory_schema)
    unrealizable = Concretizer::ResynthesisLoop.new(
      facts: adapter_facts, pairs: [loop_pair],
      smt_provider: ->(_facts, _pair) { { "status" => "distinguishable", "witness" => { "sql_roles_abc123_role" => { "non_empty" => true, "contains" => ["superuser"] } } } },
      executor: ->(*) { raise "must not run" }, adapter:
    ).run.fetch("pairs").first
    assert_equal "unrealizable_proved", unrealizable.fetch("classification")
    assert_equal false, unrealizable.fetch("counterexample_claimed")
  end

  def test_a_false_observation_conflict_is_not_added_and_never_claimed_as_a_counterexample
    facts = facts_from(pool_observations)
    existing_row = Concretizer.observed_row_values(observation(role: "admin", owner_is_viewer: false, result: true), facts)
    loop = Concretizer::ResynthesisLoop.new(
      facts:, pairs: [loop_pair],
      smt_provider: ->(_facts, _pair) { { "status" => "distinguishable", "witness" => { "sql_roles_abc123_row_count" => 1 } } },
      executor: ->(_witness, _pair, plan: nil) { { "status" => "observed", "row_values" => existing_row, "result" => false } }
    )
    report = loop.run(max_rounds: 1)
    result = report.fetch("pairs").first

    assert_equal "unresolved", result.fetch("classification")
    assert_equal "conflicting_observation", result.fetch("stop_reason")
    assert_match(/false observation/, result.fetch("reason"))
    assert_equal false, result.fetch("counterexample_claimed")
    assert_equal facts.fetch("rows").length, report.fetch("observations").length
  end

  def test_an_executor_exception_is_unresolved_not_a_counterexample
    facts = facts_from(pool_observations)
    result = Concretizer::ResynthesisLoop.new(
      facts:, pairs: [loop_pair],
      smt_provider: ->(_facts, _pair) { { "status" => "distinguishable", "witness" => {} } },
      executor: ->(*) { raise IOError, "oracle crashed" }
    ).run.fetch("pairs").first

    assert_equal "unresolved", result.fetch("classification")
    assert_equal "execution_exception", result.fetch("stop_reason")
    assert_match(/IOError: oracle crashed/, result.fetch("reason"))
    assert_equal false, result.fetch("counterexample_claimed")
  end

  def test_an_unverified_sat_witness_is_not_executed_and_not_claimed
    facts = facts_from(pool_observations)
    result = Concretizer::ResynthesisLoop.new(
      facts:, pairs: [loop_pair],
      smt_provider: ->(_facts, _pair) { { "status" => "distinguishable_unverified", "reason" => "witness has a set with unnamed elements" } },
      executor: ->(*) { raise "must not run" }
    ).run.fetch("pairs").first

    assert_equal "unresolved", result.fetch("classification")
    assert_equal "witness_not_verified", result.fetch("stop_reason")
    assert_equal false, result.fetch("counterexample_claimed")
  end

  def test_resynthesis_loop_does_not_call_an_unobserved_or_failed_run_a_counterexample
    facts = facts_from(pool_observations)
    result = Concretizer::ResynthesisLoop.new(
      facts:, pairs: [loop_pair], smt_provider: ->(_facts, _pair) { { "status" => "distinguishable", "witness" => {} } },
      executor: ->(_witness, _pair, plan: nil) { { "status" => "error", "reason" => "state construction failed" } }
    ).run.fetch("pairs").first
    assert_equal "unresolved", result.fetch("classification")
    assert_equal false, result.fetch("counterexample_claimed")
    assert_equal "state construction failed", result.fetch("reason")
  end
end
