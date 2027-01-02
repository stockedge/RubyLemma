# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "open3"
require "tmpdir"
require "timeout"
require "rbconfig"
require_relative "../lib/rails_formal/ml50_ir/common"
require_relative "../lib/rails_formal/ml50_ir/effect_state"
require_relative "../lib/rails_formal/ml50_ir/relational"
require_relative "../lib/rails_formal/ml50_ir/concurrency"

class Ml50IrTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  FIXTURES = File.join(ROOT, "test/fixtures/ml50")
  Common = RailsFormal::Ml50Ir::Common

  def fixture(name)
    JSON.parse(File.read(File.join(FIXTURES, name), encoding: "utf-8"))
  end

  def postgres_dsn
    ENV["ML50_POSTGRES_DSN"] || ENV["RAILS_FORMAL_POSTGRES_DSN"]
  end

  # -- Effect/State IR (#97) -------------------------------------------------

  def test_effect_program_trace_frame_and_refinement_pass
    program = fixture("effect_program.json")
    check = RailsFormal::Ml50Ir::EffectState::Interpreter.new(program, max_steps: 100).check(
      expected_effects: program.fetch("expected_effects"),
      abstract_trace: program.fetch("abstract_trace")
    )
    assert_equal "passed", check.fetch("status")
    assert_equal "committed", check.dig("result", "classification")
    assert_equal 5, check.dig("result", "store", "leave_used")
    assert_equal 1, check.dig("result", "store", "audit_rows")
    checks = check.fetch("checks").to_h { |row| [row.fetch("name"), row] }
    assert_equal "passed", checks.fetch("pure_call_frame_preservation").fetch("status")
    assert_equal "passed", checks.fetch("effect_order").fetch("status")
    assert_equal "passed", checks.fetch("transaction_safety").fetch("status")
    assert_equal "passed", checks.fetch("failure_classification").fetch("status")
    assert_equal "passed", checks.fetch("trace_refinement").fetch("status")
    assert_equal "passed", checks.fetch("bounded_execution").fetch("status")
  end

  def test_effect_trace_mismatch_is_failed_not_passed
    program = fixture("effect_program.json")
    wrong_abstract = program.fetch("abstract_trace").reject { |label| label == "transaction.commit" }
    check = RailsFormal::Ml50Ir::EffectState::Interpreter.new(program, max_steps: 100).check(
      expected_effects: program.fetch("expected_effects"),
      abstract_trace: wrong_abstract
    )
    assert_equal "failed", check.fetch("status")
    refinement = check.fetch("checks").find { |row| row.fetch("name") == "trace_refinement" }
    assert_equal "failed", refinement.fetch("status")
    assert_equal "transaction.commit", refinement.dig("first_mismatch", "observed")
  end

  def test_effect_rollback_partial_external_and_unknown_are_distinct
    cases = fixture("effect_failure_cases.json").fetch("cases")
    results = cases.to_h do |entry|
      [entry.fetch("name"),
       RailsFormal::Ml50Ir::EffectState::Interpreter.new(entry.fetch("program"), max_steps: 50).run]
    end
    assert_equal "rolled_back", results.fetch("rollback_body_failure").fetch("classification")
    assert_equal 3, results.fetch("rollback_body_failure").dig("store", "leave_used")
    assert_includes results.fetch("rollback_body_failure").fetch("events").map { |row| row["label"] },
                    "transaction.rollback"

    assert_equal "partially_committed", results.fetch("partial_autocommit_failure").fetch("classification")
    assert_equal 4, results.fetch("partial_autocommit_failure").dig("store", "leave_used")

    assert_equal "unknown", results.fetch("unknown_commit_ack").fetch("classification")
    assert_includes results.fetch("unknown_commit_ack").fetch("events").map { |row| row["label"] },
                    "transaction.commit.attempt"
    refute_includes results.fetch("unknown_commit_ack").fetch("events").map { |row| row["label"] },
                    "transaction.commit"

    outside = RailsFormal::Ml50Ir::EffectState::Interpreter.new(
      cases.find { |entry| entry.fetch("name") == "outside_transaction_write" }.fetch("program"),
      max_steps: 50
    ).check
    assert_equal "failed", outside.fetch("status")
    assert_equal "failed", outside.fetch("checks").find { |row| row.fetch("name") == "transaction_safety" }.fetch("status")
  end

  def test_effect_zero_fuel_and_step_bound_are_unknown_not_pass
    program = fixture("effect_program.json")
    result = RailsFormal::Ml50Ir::EffectState::Interpreter.new(program, max_steps: 1).run
    assert_equal "out_of_fuel", result.fetch("status")
    check = RailsFormal::Ml50Ir::EffectState::Interpreter.new(program, max_steps: 1).check
    assert_equal "unknown", check.fetch("status")
    refute_equal "passed", check.fetch("status")
  end

  def test_itf_replay_accepts_matching_trace_and_rejects_mismatch
    program = fixture("effect_program.json")
    map = { "read_balance" => "read_balance", "write_leave" => "write_leave",
            "write_audit" => "write_audit" }
    positive = RailsFormal::Ml50Ir::EffectState::ItfReplay.new(
      fixture("effect_counterexample.itf.json"), program, action_map: map
    ).replay
    assert_equal "passed", positive.fetch("status")
    assert_equal positive.fetch("expected_labels"), positive.fetch("observed_labels")

    negative = RailsFormal::Ml50Ir::EffectState::ItfReplay.new(
      fixture("effect_counterexample_mismatch.itf.json"), program,
      action_map: { "read_balance" => "read_balance", "write_leave" => "write_leave" }
    ).replay
    assert_equal "failed", negative.fetch("status")
    refute_equal negative.fetch("expected_labels"), negative.fetch("observed_labels")
    assert_includes negative.fetch("expected_labels"), "db.execute:UNEXPECTED"
  end

  def test_quint_status_blocks_when_unavailable_and_never_claims_pass
    status = RailsFormal::Ml50Ir::EffectState::QuintRunner.new.status(
      model_path: File.join(ROOT, "rails_example/quint/ml50_effect_state.qnt"),
      max_steps: 8
    )
    assert_includes %w[passed blocked_external failed], status.fetch("status")
    if status.fetch("status") == "blocked_external"
      refute_empty status.fetch("reason")
      refute_equal "passed", status.fetch("status")
    else
      assert_equal "quint", status.fetch("tool")
      refute_empty status.fetch("version")
    end
  end

  # -- Relational IR (#98) ---------------------------------------------------

  def test_relational_evaluator_has_bag_null_and_three_valued_semantics
    report = RailsFormal::Ml50Ir::Relational::Evaluator.new(fixture("relational_queries.json")).evaluate_report
    assert_equal "passed", report.fetch("status")
    queries = report.fetch("queries").to_h { |row| [row.fetch("name"), row] }
    assert_equal [["alpha"], ["alpha"], ["beta"], [nil]], queries.fetch("duplicate_bag_preserved").fetch("rows")
    evaluator = RailsFormal::Ml50Ir::Relational::Evaluator.new(fixture("relational_queries.json"))
    assert_equal evaluator.canonical_bag([["alpha"], ["beta"], [nil]]),
                 evaluator.canonical_bag(queries.fetch("distinct_bag_removes_duplicates").fetch("rows"))
    assert_equal [[2]], queries.fetch("three_valued_not_equals").fetch("rows")
    assert_equal [[0]], queries.fetch("null_equality_is_unknown").fetch("rows")
    assert_equal [[3, 6, 2.0, 1, 3]], queries.fetch("aggregate_no_group").fetch("rows")
    assert_equal [[3, 4]], queries.fetch("aggregate_count_ignores_null").fetch("rows")
  end

  def test_unsupported_sql_fails_closed_without_rows
    fixture_doc = fixture("relational_queries.json")
    parser = RailsFormal::Ml50Ir::Relational::Evaluator.new(fixture_doc)
    fixture_doc.fetch("unsupported_sql").each do |sql|
      error = assert_raises(RailsFormal::Ml50Ir::Unsupported) { parser.evaluate(sql) }
      refute_empty error.reason.to_s
    end
    report = parser.evaluate_report
    assert_equal "passed", report.fetch("status")
    assert_empty report.fetch("unsupported")
  end

  def test_sqlite_differential_runs_real_backend
    backend = RailsFormal::Ml50Ir::Relational::SqliteBackend.new
    skip "node:sqlite is unavailable" unless backend.available?

    fixture_doc = fixture("relational_queries.json")
    report = backend.run(fixture_doc)
    assert_equal "passed", report.fetch("status"), report.inspect[0, 2000]
    assert_equal "sqlite", report.fetch("backend")
    refute_empty report.fetch("version")
    assert report.fetch("queries").all? { |row| row["status"] == "passed" }
    assert report.fetch("constraints").all? { |row| row["error"] }
    evaluator = RailsFormal::Ml50Ir::Relational::Evaluator.new(fixture_doc)
    report.fetch("queries").each do |query|
      fixture_query = fixture_doc.fetch("queries").find { |row| row.fetch("name") == query.fetch("name") }
      expected = evaluator.evaluate(fixture_query.fetch("sql"))
      assert evaluator.compare_rows(query.fetch("rows"), expected.fetch("rows"),
                                    ordered: fixture_query.fetch("ordered", true)), query.fetch("name")
    end
  end

  def test_postgres_differential_and_isolation_when_configured
    skip "PostgreSQL DSN is not set" if postgres_dsn.to_s.empty?
    backend = RailsFormal::Ml50Ir::Relational::PostgresBackend.new(dsn: postgres_dsn)
    skip "PostgreSQL is unreachable" unless backend.available?

    fixture_doc = fixture("relational_queries.json")
    report = backend.run(fixture_doc)
    assert_equal "passed", report.fetch("status"), report.inspect[0, 2000]
    assert_equal "postgresql", report.fetch("backend")
    assert_match(/\A\d+\./, report.fetch("version"))
    assert report.fetch("queries").all? { |row| row["status"] == "passed" }
    assert report.fetch("constraints").all? { |row| row["error"] }
    sqlstates = report.fetch("constraints").to_h { |row| [row.fetch("name"), row["sqlstate"]] }
    assert_equal "23505", sqlstates.fetch("primary_key_duplicate")
    assert_equal "23503", sqlstates.fetch("foreign_key_violation")

    isolation = backend.isolation_report
    assert_equal "passed", isolation.fetch("status"), isolation.inspect
    assert_equal true, isolation.dig("read_committed", "before") != isolation.dig("read_committed", "after")
    assert_equal true, isolation.dig("repeatable_read", "before") == isolation.dig("repeatable_read", "after")
  end

  def test_timeout_is_reported_as_timeout_not_pass
    report = Common.within_timeout(0.01) do
      sleep 0.2
      :completed
    end
    assert_equal "timeout", report.fetch("status")
    refute_equal "passed", report.fetch("status")
    refute_empty report.fetch("reason")
  end

  def test_relational_empty_domain_is_not_pass
    empty = {
      "schema_version" => 1,
      "kind" => "ml50_relational_fixture",
      "tables" => {},
      "schema" => [],
      "queries" => []
    }
    report = RailsFormal::Ml50Ir::Relational::Evaluator.new(empty).evaluate_report
    assert_equal "empty_domain", report.fetch("status")
    refute_equal "passed", report.fetch("status")
  end

  # -- Concurrency IR (#100) -------------------------------------------------

  def concurrency_case(name)
    fixture("concurrency_cases.json").fetch("cases").find { |row| row.fetch("name") == name }
  end

  def test_concurrency_lost_update_counterexample_replays
    entry = concurrency_case("lost_update")
    machine = RailsFormal::Ml50Ir::Concurrency::Machine.new(entry.fetch("program"))
    report = machine.explore
    assert_equal "property_violation", report.fetch("classification")
    assert_equal "failed", report.dig("safety", "status")
    counterexample = report.dig("safety", "counterexample")
    refute_nil counterexample
    refute_empty counterexample.fetch("schedule")
    replay = machine.replay(counterexample.fetch("schedule"))
    assert_equal "replayed", replay.fetch("status")
    assert_equal counterexample.fetch("violation"), replay.fetch("property_violation")
    assert_equal 1, replay.dig("final_state", "vars", "x")
  end

  def test_concurrency_mutex_is_safe_bounded
    entry = concurrency_case("mutex_protected")
    report = RailsFormal::Ml50Ir::Concurrency::Machine.new(entry.fetch("program")).explore
    assert_equal "safe_bounded", report.fetch("classification")
    assert_equal "passed_bounded", report.dig("safety", "status")
    assert_nil report.dig("safety", "counterexample")
    assert_equal 2, report.dig("bounds", "complete_schedules")
  end

  def test_concurrency_deadlock_and_ordering_violation_are_counterexamples
    deadlock = RailsFormal::Ml50Ir::Concurrency::Machine.new(
      concurrency_case("opposite_order_deadlock").fetch("program")
    ).explore
    assert_equal "deadlock", deadlock.fetch("classification")
    refute_nil deadlock.dig("safety", "deadlock")
    refute_empty deadlock.dig("safety", "deadlock", "schedule")

    ordering = RailsFormal::Ml50Ir::Concurrency::Machine.new(
      concurrency_case("ordering_assumption_violation").fetch("program")
    ).explore
    assert_equal "property_violation", ordering.fetch("classification")
    assert_equal 0, ordering.dig("safety", "counterexample", "final_state", "vars", "observed")
  end

  def test_concurrency_race_candidates_are_reported
    report = RailsFormal::Ml50Ir::Concurrency::Machine.new(
      concurrency_case("lost_update").fetch("program")
    ).explore
    refute_empty report.dig("safety", "race_candidates")
    candidate = report.dig("safety", "race_candidates").first
    assert_equal "potential_conflict_without_common_lock", candidate.fetch("classification")
    assert_includes candidate.fetch("accesses"), "write"
  end

  def test_concurrency_bound_exhaustion_is_unknown_not_pass
    entry = concurrency_case("lost_update")
    report = RailsFormal::Ml50Ir::Concurrency::Machine.new(
      entry.fetch("program"), max_states: 1
    ).explore
    assert_equal "unknown", report.fetch("status")
    assert_equal "unknown", report.fetch("classification")
    assert_equal true, report.dig("bounds", "states_truncated")
    assert_equal "unknown", report.dig("safety", "status")
  end

  def test_concurrency_empty_domain_and_relaxed_memory_are_not_pass
    empty = RailsFormal::Ml50Ir::Concurrency::Machine.new(
      concurrency_case("empty_threads").fetch("program")
    ).explore
    assert_equal "empty_domain", empty.fetch("status")
    refute_equal "passed", empty.fetch("status")

    relaxed = RailsFormal::Ml50Ir::Concurrency::Machine.new(
      concurrency_case("relaxed_memory_unknown").fetch("program")
    ).explore
    assert_equal "unknown", relaxed.fetch("status")
    assert_equal false, relaxed.dig("profile", "supported")
  end

  def test_real_ruby_concurrency_probe_observes_lost_update_and_mutex_serialization
    report = RailsFormal::Ml50Ir::Concurrency::RealProbe.run(iterations: 5, timeout: 10)
    assert_equal "passed", report.fetch("status"), report.inspect[0, 2000]
    assert_equal 5, report.dig("unsynchronized", "lost_update_count")
    assert_equal 5, report.dig("mutex", "serialized_count")
    assert_equal true, report.fetch("interleaving_observed")
    assert_equal "mri_gvl_cooperative_threads", report.fetch("profile")
    refute_empty report.fetch("not_evidence_for")
  end

  # -- Lean and evidence gates ----------------------------------------------

  def test_lean_ml50_modules_build_and_theorems_exist
    modules = %w[Rails.ML50.EffectState Rails.ML50.Relational Rails.ML50.Concurrency]
    out, err, status = Open3.capture3("lake", "build", *modules, chdir: ROOT)
    assert status.success?, "lake build failed:\n#{out}\n#{err}"

    theorems = [
      "Rails.ML50.EffectState.approval_trace_order",
      "Rails.ML50.EffectState.approval_trace_transaction_safe",
      "Rails.ML50.EffectState.zero_fuel_is_out_of_fuel",
      "Rails.ML50.EffectState.pure_call_frame_preserved",
      "Rails.ML50.EffectState.approval_trace_refines_abstract",
      "Rails.ML50.Relational.three_valued_partition",
      "Rails.ML50.Relational.keep_length_le",
      "Rails.ML50.Relational.order_sort_is_bag_permutation",
      "Rails.ML50.Relational.SqlValue.null_eq_null_unknown",
      "Rails.ML50.Relational.duplicate_rows_preserved",
      "Rails.ML50.Relational.fixture_not_equals_a_count",
      "Rails.ML50.Relational.fixture_join_count",
      "Rails.ML50.Relational.fixture_join_rows",
      "Rails.ML50.Concurrency.lost_update_counterexample",
      "Rails.ML50.Concurrency.serial_schedule_preserves_both_increments",
      "Rails.ML50.Concurrency.mutex_schedule_preserves_both_increments",
      "Rails.ML50.Concurrency.second_lock_blocked",
      "Rails.ML50.Concurrency.safe_but_not_live",
      "Rails.ML50.Concurrency.read_write_conflict_detected"
    ]
    Dir.mktmpdir("ml50-lean-check") do |dir|
      file = File.join(dir, "check.lean")
      imports = modules.map { |mod| "import #{mod}\n" }.join
      File.write(file, imports + theorems.map { |name| "#check #{name}\n" }.join)
      stdout, stderr, process = Open3.capture3("lake", "env", "lean", file, chdir: ROOT)
      assert process.success?, "Lean check failed:\n#{stdout}\n#{stderr}"
    end
  end

  def test_ml50_lean_sources_have_no_sorry_or_axioms
    files = Dir.glob(File.join(ROOT, "Rails/ML50/*.lean"))
    refute_empty files
    files.each do |path|
      text = File.read(path, encoding: "utf-8")
      refute_match(/\bsorry\b/, text, path)
      refute_match(/\badmit\b/, text, path)
      refute_match(/^\s*axiom\b/m, text, path)
    end
  end

  def runner_evidence(env = {})
    Dir.mktmpdir("ml50-runner") do |dir|
      output = File.join(dir, "evidence.json")
      stdout, stderr, status = Open3.capture3(
        env, RbConfig.ruby, File.join(ROOT, "tools/ml50_ir_check.rb"),
        "--skip-lean", "--no-postgres", "--output", output,
        chdir: ROOT
      )
      assert status.success?, "#{stdout}\n#{stderr}"
      JSON.parse(File.read(output))
    end
  end

  def test_installed_quint_evidence_is_distinct_from_missing_postgres
    skip "Quint executable unavailable" unless RailsFormal::Ml50Ir::EffectState::QuintRunner.new.available?

    evidence = runner_evidence
    quint = evidence.fetch("effect_state").fetch("quint")
    assert_equal "passed", quint.fetch("status"), quint.inspect
    %w[typecheck verify].each do |step|
      assert_equal 0, quint.fetch(step).fetch("exit")
    end
    refute_includes evidence.fetch("external_blocks"), "quint"
    assert_includes evidence.fetch("external_blocks"), "postgresql"
    refute_equal "passed", evidence.fetch("status")
  end

  def test_ml50_runner_fails_closed_but_local_criteria_pass
    Dir.mktmpdir("ml50-no-quint") do |dir|
      evidence = runner_evidence("QUINT_BIN" => File.join(dir, "missing-quint"))
      assert_equal "blocked_external", evidence.fetch("effect_state").fetch("quint").fetch("status")
      assert_includes evidence.fetch("external_blocks"), "postgresql"
      assert_equal [97, 98, 100], evidence.fetch("issue_batch")
      assert_equal "passed", evidence.dig("criteria", "ML50-IR-12-EFFECT")
      assert_equal "passed", evidence.dig("criteria", "ML50-IR-13-RELATIONAL")
      assert_equal "passed", evidence.dig("criteria", "ML50-IR-15-CONCURRENCY")
      refute_equal "passed", evidence.fetch("status"), "the absent Quint/PostgreSQL evidence must not be promoted to a full pass"
      assert_includes evidence.fetch("external_blocks"), "quint"
      assert_equal false, evidence.dig("relational", "differential", "cross_backend_inference")
      assert_equal false, evidence.dig("boundaries").empty?
    end
  end
end
