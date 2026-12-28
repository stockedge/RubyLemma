# frozen_string_literal: true
require "minitest/autorun"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require "fileutils"
require "sqlite3"
require_relative "../lib/rails_formal/frontier_rails_eval"

class FrontierRailsEvalTest < Minitest::Test
  SCENARIOS = %w[
    has_many_through_composition_eval
    polymorphic_association_disjoint_eval
    chained_scopes_and_custom_having_sql_eval
    honest_external_eval_gate_check
    unseen_rails_app_without_spec_fail_closed
  ].freeze

  TOOL = File.expand_path("../tools/frontier_rails_eval.rb", __dir__)

  def assert_honest_boundaries(report)
    assert_equal "not_run", report["live_ai_comparison"]
    assert_equal "not_run", report["human_understanding_evaluation"]
    assert_equal "unknown", report["arbitrary_unseen_rails_app_without_spec"]
    assert_equal false, report["normative_approved"]
    assert_equal "not_run", report.dig("unknowns", "live_ai_comparison")
    assert_equal "not_run", report.dig("unknowns", "human_understanding_evaluation")
    assert_equal "unknown", report.dig("unknowns", "arbitrary_unseen_rails_app_without_spec")
    assert_equal false, report.dig("unknowns", "normative_approved")
    assert_equal false, report["measured"]
    assert_equal false, report["proved"]
    assert_equal false, report.dig("eval_gate", "measured")
    assert_equal false, report.dig("eval_gate", "proved")
    assert_equal "not_run", report.dig("eval_gate", "status")
    assert_equal "unknown", report.dig("eval_gate", "verdict")
  end

  def assert_live_rails_runtime(report)
    assert_equal "activerecord", report["runtime"]
    assert_equal "8.0.5.2", report["active_record_version"]
    assert_equal "2.6.0", report["sqlite3_version"]
    assert_equal "wal", report["journal_mode"]
    assert_equal true, report["wal_enabled"]
    assert_equal %w[User Membership Project Order Invoice Comment].sort, report["models"].sort
    assert_equal "ActiveSupport::Notifications", report.dig("sql_capture", "notifications_api")
    assert_equal true, report.dig("sql_capture", "subscribed")
    assert_equal false, report.dig("sql_capture", "sql_text_stored")
    assert_equal false, report["sql_text_stored"]
    refute_includes JSON.generate(report), "INNER JOIN \"memberships\""
    refute_includes JSON.generate(report), "GROUP BY user_id"
  end

  def run_cli(spec, raw: nil)
    Dir.mktmpdir do |dir|
      spec_path = File.join(dir, "scenario.json")
      out_dir = File.join(dir, "out")
      File.binwrite(spec_path, raw || JSON.generate(spec))
      out, err, status = Open3.capture3(RbConfig.ruby, TOOL, spec_path, out_dir)
      report_path = File.join(out_dir, "report.json")
      report = File.file?(report_path) ? JSON.parse(File.binread(report_path)) : nil
      lean_path = File.join(out_dir, "frontier_rails_eval.lean")
      yield status.exitstatus, report, lean_path, out, err, out_dir
    end
  end

  def test_has_many_through_composition_eval
    run_cli({ "scenario" => "has_many_through_composition_eval" }) do |code, report, lean_path, out, err, _out_dir|
      assert_equal 0, code, out + err
      assert report, "report.json missing"
      assert_equal "checked", report["status"], report.inspect
      assert_equal true, report["checked"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_equal true, report["executed"]
      assert_equal true, report["active_record_used"]
      assert_nil report["fail_closed_reason"]
      assert_equal true, report["dataset_seeded"]
      assert_equal({ "1" => [1, 2], "2" => [2], "3" => [] }, report["through_by_user"])
      assert_equal true, report["through_composition_matches"]
      assert_operator report.dig("notification_counts", "sql"), :>, 0
      assert_operator report.dig("notification_counts", "insert"), :>, 0
      assert_operator report.dig("notification_counts", "through_selects"), :>, 0
      assert_equal true, report.dig("sql_capture", "through_query_observed")
      assert_live_rails_runtime(report)
      assert_honest_boundaries(report)
      lean = File.read(lean_path)
      assert_includes lean, "has_many_through_join_composition_sound"
      assert_includes lean, "concreteHasManyThroughSound"
      refute_includes lean, "sorry"
      refute_includes lean, "native_decide"
    end
  end

  def test_polymorphic_association_disjoint_eval
    run_cli({ "scenario" => "polymorphic_association_disjoint_eval" }) do |code, report, lean_path, out, err, _out_dir|
      assert_equal 0, code, out + err
      assert report, "report.json missing"
      assert_equal "checked", report["status"], report.inspect
      assert_equal true, report["checked"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_equal [1, 2], report["order_comment_ids"]
      assert_equal [3], report["invoice_comment_ids"]
      assert_equal true, report["same_numeric_id"]
      assert_equal false, report["cross_type_leakage"]
      assert_equal true, report["polymorphic_disjoint"]
      assert_operator report.dig("notification_counts", "polymorphic_selects"), :>, 0
      assert_equal true, report.dig("sql_capture", "polymorphic_query_observed")
      assert_live_rails_runtime(report)
      assert_honest_boundaries(report)
      lean = File.read(lean_path)
      assert_includes lean, "polymorphic_type_disjoint_no_id_collision"
      assert_includes lean, "concretePolymorphicDisjoint"
      assert_includes lean, "concreteSameNumericId"
    end
  end

  def test_chained_scopes_and_custom_having_sql_eval
    run_cli({ "scenario" => "chained_scopes_and_custom_having_sql_eval" }) do |code, report, lean_path, out, err, _out_dir|
      assert_equal 0, code, out + err
      assert report, "report.json missing"
      assert_equal "checked", report["status"], report.inspect
      assert_equal true, report["checked"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_equal [2, 4], report["chained_scope_ids"]
      assert_equal true, report["chained_scopes_match"]
      assert_equal 500, report["having_threshold"]
      assert_equal true, report["having_sql_matches"]
      assert_equal true, report["custom_having_sql_matches"]
      assert_equal(
        [{ "group_key" => 1, "group_sum" => 1000 },
         { "group_key" => 2, "group_sum" => 600 }],
        report["having_groups"]
      )
      assert_operator report.dig("notification_counts", "chained_scope_selects"), :>, 0
      assert_operator report.dig("notification_counts", "group_by_having_selects"), :>, 0
      assert_equal true, report.dig("sql_capture", "chained_scope_query_observed")
      assert_equal true, report.dig("sql_capture", "group_by_having_observed")
      assert_live_rails_runtime(report)
      assert_honest_boundaries(report)
      lean = File.read(lean_path)
      assert_includes lean, "chained_scopes_eq_conjunction"
      assert_includes lean, "group_having_threshold_sound"
      assert_includes lean, "concreteChainedScopesGeneral"
      assert_includes lean, "concreteGroupHavingSound"
    end
  end

  def test_honest_external_eval_gate_check
    run_cli({ "scenario" => "honest_external_eval_gate_check" }) do |code, report, lean_path, out, err, _out_dir|
      assert_equal 0, code, out + err
      assert report, "report.json missing"
      assert_equal "checked", report["status"], report.inspect
      assert_equal true, report["checked"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_match(/\A[0-9a-f]{64}\z/, report["benchmark_digest"])
      assert_equal RailsFormal::FrontierRailsEval::BENCHMARK_DIGEST, report["benchmark_digest"]
      assert_equal "SHA256", report["benchmark_digest_algorithm"]
      assert_equal "not_run", report["live_ai_comparison"]
      assert_equal "not_run", report["human_understanding_evaluation"]
      assert_equal false, report["measured"]
      assert_equal false, report["proved"]
      assert_equal false, report["normative_approved"]
      assert_equal false, report.dig("eval_gate", "has_live_ai_run")
      assert_equal false, report.dig("eval_gate", "has_human_study")
      assert_equal "not_run", report.dig("eval_gate", "live_ai_comparison")
      assert_equal "not_run", report.dig("eval_gate", "human_understanding_evaluation")
      assert_equal false, report.dig("eval_gate", "measured")
      assert_equal false, report.dig("eval_gate", "proved")
      assert_equal "unknown", report.dig("eval_gate", "verdict")
      assert_equal "unknown", report["arbitrary_unseen_rails_app_without_spec"]
      assert_live_rails_runtime(report)
      assert_honest_boundaries(report)
      lean = File.read(lean_path)
      assert_includes lean, "unrun_ai_or_human_eval_cannot_claim_measured"
      assert_includes lean, "concreteHonestEvalGate"
      assert_includes lean, "EvalGateStatus.notRun"
    end
  end

  def test_unseen_rails_app_without_spec_fail_closed
    run_cli({ "scenario" => "unseen_rails_app_without_spec_fail_closed" }) do |code, report, lean_path, out, err, _out_dir|
      assert_equal 1, code, out + err
      assert report, "report.json missing"
      assert_equal "unknown", report["status"], report.inspect
      assert_equal false, report["checked"]
      assert_equal false, report["refuted"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_equal true, report["fail_closed"]
      assert_equal false, report["has_explicit_spec"]
      assert_equal "has_explicit_spec_false", report["fail_closed_reason"]
      assert_equal false, report["executed"]
      assert_equal false, report["active_record_used"]
      assert_equal "wal", report["journal_mode"]
      assert_equal true, report["wal_enabled"]
      assert_equal false, report["dataset_seeded"]
      refute report["tables_present"].empty?
      assert_live_rails_runtime(report)
      assert_honest_boundaries(report)
      lean = File.read(lean_path)
      assert_includes lean, "unseen_rails_app_without_spec_remains_unknown"
      assert_includes lean, "concreteUnseenFailClosed"
      assert_includes lean, "EvalVerdict.unknown"
    end
  end

  def test_all_scenarios_live_wal_and_always_emit_unknown_boundaries
    SCENARIOS.each do |scenario|
      Dir.mktmpdir do |dir|
        report = RailsFormal::FrontierRailsEval.run({ "scenario" => scenario }, dir)
        assert_equal scenario, report["scenario"]
        assert_equal "wal", report["journal_mode"], scenario
        assert_equal true, report["wal_enabled"], scenario
        assert_equal "proved", report.dig("certificate", "status"), report.inspect
        assert_live_rails_runtime(report)
        assert_honest_boundaries(report)
        if scenario == "unseen_rails_app_without_spec_fail_closed"
          assert_equal "unknown", report["status"]
        else
          assert_equal "checked", report["status"]
        end
      end
    end
  end

  def test_explicit_spec_false_on_fixed_scenario_fails_closed_unknown
    Dir.mktmpdir do |dir|
      report = RailsFormal::FrontierRailsEval.run(
        { "scenario" => "has_many_through_composition_eval", "has_explicit_spec" => false },
        dir
      )
      assert_equal "unknown", report["status"]
      assert_equal false, report["checked"]
      assert_equal true, report["fail_closed"]
      assert_equal "has_explicit_spec_false", report["fail_closed_reason"]
      assert_equal false, report["executed"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_honest_boundaries(report)
    end
  end

  def test_tampered_lean_certificates_are_rejected
    tamper_cases = [
      ["has_many_through_composition_eval", ->(r) { r["through_by_user"]["1"] = [1] }],
      ["polymorphic_association_disjoint_eval", ->(r) { r["order_comment_ids"] = [1, 2, 3] }],
      ["chained_scopes_and_custom_having_sql_eval", ->(r) { r["having_groups"][0]["group_sum"] = 999 }],
      ["honest_external_eval_gate_check", ->(r) { r["live_ai_comparison"] = "completed" }],
      ["honest_external_eval_gate_check", ->(r) { r["measured"] = true }],
      ["honest_external_eval_gate_check", ->(r) { r["benchmark_digest"] = "0" * 64 }],
      ["unseen_rails_app_without_spec_fail_closed", ->(r) { r["has_explicit_spec"] = true }]
    ]

    tamper_cases.each_with_index do |(scenario, mutate), index|
      Dir.mktmpdir do |dir|
        report = RailsFormal::FrontierRailsEval.run({ "scenario" => scenario }, dir)
        assert_equal "proved", report.dig("certificate", "status"), report.inspect
        tampered = JSON.parse(JSON.generate(report))
        mutate.call(tampered)
        cert = RailsFormal::GenAudit.verify(
          dir,
          "tampered_frontier_#{index}.lean",
          RailsFormal::FrontierRailsEval.lean(tampered)
        )
        assert_equal "unknown", cert["status"], "#{scenario} tamper #{index}: #{cert.inspect}"
      end
    end
  end

  def test_cli_bad_arguments_and_invalid_specs_exit_two_without_creating_output
    _out, _err, status = Open3.capture3(RbConfig.ruby, TOOL)
    assert_equal 2, status.exitstatus
    _out, _err, status = Open3.capture3(RbConfig.ruby, TOOL, "only_one_argument")
    assert_equal 2, status.exitstatus

    Dir.mktmpdir do |dir|
      missing = File.join(dir, "missing.json")
      out_dir = File.join(dir, "missing_out")
      _o, _e, st = Open3.capture3(RbConfig.ruby, TOOL, missing, out_dir)
      assert_equal 2, st.exitstatus
      refute Dir.exist?(out_dir)

      malformed = File.join(dir, "malformed.json")
      File.binwrite(malformed, "{not json")
      malformed_out = File.join(dir, "malformed_out")
      _o, _e, st = Open3.capture3(RbConfig.ruby, TOOL, malformed, malformed_out)
      assert_equal 2, st.exitstatus
      refute Dir.exist?(malformed_out)

      bad_specs = [
        { "scenario" => "unsupported_scenario" },
        { "scenario" => "chained_scopes_and_custom_having_sql_eval", "threshold" => 0 },
        { "scenario" => "chained_scopes_and_custom_having_sql_eval", "threshold" => "500" },
        { "scenario" => "has_many_through_composition_eval", "has_explicit_spec" => "no" },
        { "scenario" => "has_many_through_composition_eval", "closed_codebase" => 1 }
      ]
      bad_specs.each_with_index do |spec, index|
        path = File.join(dir, "bad_#{index}.json")
        File.binwrite(path, JSON.generate(spec))
        bad_out = File.join(dir, "bad_out_#{index}")
        _o, _e, st = Open3.capture3(RbConfig.ruby, TOOL, path, bad_out)
        assert_equal 2, st.exitstatus, spec.inspect
        refute Dir.exist?(bad_out)
        assert_raises(ArgumentError) do
          RailsFormal::FrontierRailsEval.parse_spec(spec)
        end
      end
    end
  end
end
