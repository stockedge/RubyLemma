# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/gap_47_oss_benchmark"

# Issue #47 (GAP.47.1 / GAP.47.2 / GAP.47.3): independent real OSS evaluation
# registry, same-target same-budget comparison, synthetic contamination
# rejection, and honest unmeasured/not_run evidence.
class Gap47OssBenchmarkTest < Minitest::Test
  V = RailsFormal::Gap47OssBenchmark
  ROOT = File.expand_path("..", __dir__)
  CLI = File.join(ROOT, "tools", "gap_47_oss_benchmark.rb")
  EVIDENCE = File.join(ROOT, "rails_formal", "evidence", "gap_47_evidence.json")

  def cli(*args)
    Open3.capture3(RbConfig.ruby, CLI, *args)
  end

  def sha40(text)
    Digest::SHA256.hexdigest(text.to_s)[0, 40]
  end

  def real_registry(app_count: 5, defects_per_app: 20, status: "measured", acquisition: true)
    apps = app_count.times.map do |app_index|
      split = app_index.even? ? "development" : "holdout"
      defect_rows = defects_per_app.times.map do |defect_index|
        {
          "id" => "oss_defect_#{app_index}_#{defect_index}",
          "root_cause_id" => "oss_root_#{app_index}_#{defect_index}",
          "defect_class" => %w[authorization calculation approval sync billing concurrency][defect_index % 6],
          "split" => split,
          "provenance" => "real_oss",
          "before_commit" => sha40("before-#{app_index}-#{defect_index}"),
          "after_commit" => sha40("after-#{app_index}-#{defect_index}")
        }
      end
      {
        "id" => "oss_app_#{app_index}",
        "name" => "public/oss-rails-#{app_index}",
        "pinned_commit" => sha40("app-#{app_index}"),
        "split" => split,
        "provenance" => "real_oss",
        "evaluation_period" => { "from" => "2025-01-01", "to" => "2026-01-01" },
        "historical_defects" => defect_rows
      }
    end
    {
      "schema_version" => 1,
      "kind" => V::REGISTRY_KIND,
      "scope" => "real_oss",
      "status" => status,
      "acquisition_performed" => acquisition,
      "evaluation_period" => { "from" => "2025-01-01", "to" => "2026-01-01" },
      "apps" => apps
    }
  end

  def make_target(target_id, app_id, split, truth, commit, extra = {})
    {
      "id" => target_id,
      "app_id" => app_id,
      "commit" => commit,
      "split" => split,
      "provenance" => "real_oss",
      "ground_truth" => truth,
      "root_cause_id" => "root_#{target_id}",
      "defect_class" => "authorization"
    }.merge(extra)
  end

  def build_rows(targets, overrides = {})
    methods = V::METHODS
    targets.flat_map do |target|
      target_id = target["id"]
      truth = target["ground_truth"]
      default_outcome = if truth == "normal"
        "true_negative"
      elsif truth == "defect"
        "missed"
      else
        "unknown"
      end
      methods.map do |method_name|
        outcome = overrides.fetch(target_id, {}).fetch(method_name, default_outcome)
        { "target_id" => target_id, "method" => method_name, "outcome" => outcome }
      end
    end
  end

  def test_default_registry_is_not_run_and_neutral_fixture_does_not_claim_real_oss_target
    default_registry = V.default_external_registry
    report = V.build_report(registry: default_registry)
    assert_equal V::REPORT_KIND, report.fetch("kind")
    assert_equal 47, report.fetch("issue_id")
    assert_equal "not_run", report.fetch("status")
    assert_equal false, report.fetch("real_oss_target_claim")
    external = report.fetch("external_oss")
    assert_equal "not_run", external.fetch("status")
    assert_equal false, external.fetch("acquisition_performed")
    assert_equal 0, external.fetch("app_count")
    assert_equal 0, external.fetch("real_defect_count")
    assert_equal V::OSS_TARGET_APP_COUNT, external.fetch("target_app_count")
    assert_equal V::OSS_TARGET_ITEM_COUNT, external.fetch("target_item_count")
    assert_equal true, external.dig("holdout", "separated")
    assert_equal false, external.dig("holdout", "evaluated")
    assert_equal false, external.fetch("artificial_mutations_mixed")

    assessment = V.target_assessment(
      default_registry,
      neutral_fixture_summary: { "app_count" => 5, "item_count" => 100, "status" => "passed" }
    )
    assert_equal false, assessment.fetch("claimed_real_oss_target")
    assert_equal 0, assessment.fetch("measured_app_count")
    assert_equal 0, assessment.fetch("measured_real_defect_count")
    assert_equal false, assessment.fetch("neutral_fixtures_counted_toward_oss_target")
    assert_equal true, assessment.fetch("neutral_fixture_summary_ignored")
    assert assessment.fetch("reasons").any? { |reason| reason.include?("not performed") }

    fixture_only = V.neutral_fixture_comparison
    assert_equal "neutral_fixture", fixture_only.fetch("scope")
    assert_equal false, fixture_only.fetch("counts_as_real_oss_evidence")
    report_with_fixture = V.build_report(registry: default_registry, neutral_fixture: fixture_only)
    assert_equal false, report_with_fixture.fetch("real_oss_target_claim")
    assert_equal false, report_with_fixture.dig("neutral_fixture", "counts_toward_oss_target")
  end

  def test_registry_validates_commit_pins_holdout_and_rejects_synthetic_contamination
    registry = real_registry
    summary = V.registry_summary(registry)
    assert_equal 5, summary.fetch("app_count")
    assert_equal 100, summary.fetch("real_defect_count")
    assert_equal 100, summary.fetch("item_count")
    assert_equal true, summary.fetch("measured")
    assert_equal true, summary.dig("holdout", "separated")
    assert_equal true, summary.dig("holdout", "disjoint_app_ids")
    assert_equal true, summary.dig("holdout", "root_cause_disjoint")
    assert_operator summary.dig("holdout", "item_count"), :>, 0
    assert summary.fetch("commit_pins").values.all? { |value| value.match?(/\A[0-9a-f]{40}\z/) }
    assessment = V.target_assessment(registry)
    assert_equal true, assessment.fetch("claimed_real_oss_target")
    assert_equal 5, assessment.fetch("measured_app_count")
    assert_equal 100, assessment.fetch("measured_real_defect_count")

    short_pin = real_registry
    short_pin["apps"][0]["pinned_commit"] = "abc123"
    error = assert_raises(V::InvalidInput) { V.validate_registry!(short_pin) }
    assert_includes error.message, "40-hex SHA"

    shared_root = real_registry
    shared_root["apps"][0]["historical_defects"][0]["root_cause_id"] = "same_root_cause"
    shared_root["apps"][1]["historical_defects"][0]["root_cause_id"] = "same_root_cause"
    root_error = assert_raises(V::InvalidInput) { V.validate_registry!(shared_root) }
    assert_includes root_error.message, "root cause"

    synthetic_app = real_registry
    synthetic_app["apps"][0]["provenance"] = "synthetic_mutation"
    assert_raises(V::ContaminationError) { V.validate_registry!(synthetic_app) }

    synthetic_defect = real_registry
    synthetic_defect["apps"][0]["historical_defects"][0]["kind"] = "artificial_mutation"
    assert_raises(V::ContaminationError) { V.validate_registry!(synthetic_defect) }

    mixed_mutations = real_registry
    mixed_mutations["artificial_mutations"] = [{ "id" => "mut_1" }]
    mutation_error = assert_raises(V::ContaminationError) { V.validate_registry!(mixed_mutations) }
    assert_includes mutation_error.message, "artificial mutations"
  end

  def test_comparison_reports_precision_recall_unique_additional_fp_fn_unknown_with_denominators
    commit_a = sha40("comparison-app-a")
    commit_b = sha40("comparison-app-b")
    targets = [
      make_target("t1", "app_a", "development", "defect", commit_a),
      make_target("t2", "app_a", "development", "defect", commit_a),
      make_target("n1", "app_a", "development", "normal", commit_a),
      make_target("t3", "app_b", "holdout", "defect", commit_b),
      make_target("t4", "app_b", "holdout", "defect", commit_b),
      make_target("t5", "app_b", "holdout", "defect", commit_b),
      make_target("n2", "app_b", "holdout", "normal", commit_b)
    ]
    overrides = {
      "t1" => { "static_analysis" => "detected", "rspec" => "detected", "pbt" => "detected", "rails_formal" => "detected" },
      "t2" => { "rspec" => "detected", "rails_formal" => "detected" },
      "n1" => { "ai_review" => "false_positive", "pbt" => "false_positive" },
      "t3" => { "pbt" => "detected", "rails_formal" => "detected" },
      "t4" => { "pbt" => "unknown", "rails_formal" => "detected" },
      "t5" => { "pbt" => "not_run" }
    }
    rows = build_rows(targets, overrides)
    budget = { "cost_units" => 100, "wall_seconds" => 300 }
    report = V.compare(rows: rows, targets: targets, budget: budget, scope: "real_oss")

    assert_equal "real_oss", report.fetch("scope")
    assert_equal true, report.fetch("counts_as_real_oss_evidence")
    assert_equal true, report.fetch("same_target_enforced")
    assert_equal true, report.fetch("same_budget_enforced")
    assert_equal 7, report.fetch("target_count")
    assert_equal 5, report.fetch("defect_target_count")
    assert_equal 2, report.fetch("normal_control_count")
    assert_equal true, report.dig("holdout", "separated")
    assert_equal ["app_b"], report.dig("holdout", "holdout_app_ids")

    static_metrics = report.dig("methods", "static_analysis")
    assert_equal 1, static_metrics.fetch("true_positives")
    assert_equal 0, static_metrics.fetch("false_positives")
    assert_equal 4, static_metrics.fetch("false_negatives")
    assert_equal 2, static_metrics.fetch("true_negatives")
    assert_equal 1.0, static_metrics.fetch("precision")
    assert_equal 1, static_metrics.fetch("precision_denominator")
    assert_equal 5, static_metrics.fetch("recall_denominator")
    assert_in_delta(0.2, static_metrics.fetch("recall"), 0.000001)
    refute_nil static_metrics.fetch("recall_ci95")

    ai_metrics = report.dig("methods", "ai_review")
    assert_equal 1, ai_metrics.fetch("false_positives")
    assert_equal 0.0, ai_metrics.fetch("precision")
    assert_equal 1, ai_metrics.fetch("precision_denominator")
    assert_equal 1, ai_metrics.fetch("false_positive_target_ids").length

    pbt = report.dig("methods", "pbt")
    assert_equal 2, pbt.fetch("true_positives")
    assert_equal 1, pbt.fetch("false_positives")
    assert_equal 1, pbt.fetch("false_negatives")
    assert_equal 1, pbt.fetch("unknown")
    assert_equal 1, pbt.fetch("not_run")
    assert_equal 7, pbt.dig("denominators", "targets")
    assert_equal 3, pbt.dig("denominators", "precision")
    assert_equal 3, pbt.dig("denominators", "recall")
    assert_equal 7, pbt.dig("denominators", "unknown")
    assert_equal 7, pbt.dig("denominators", "not_run")
    assert_in_delta(2.0 / 3.0, pbt.fetch("precision"), 0.000001)
    assert_in_delta(2.0 / 3.0, pbt.fetch("recall"), 0.000001)
    assert_in_delta(1.0 / 7.0, pbt.fetch("unknown_rate"), 0.000001)
    assert_in_delta(1.0 / 7.0, pbt.fetch("not_run_rate"), 0.000001)
    assert_equal ["n1"], pbt.fetch("false_positive_target_ids")
    assert_equal ["t2"], pbt.fetch("missed_target_ids")
    assert_equal ["t4"], pbt.fetch("unknown_target_ids")
    assert_equal ["t5"], pbt.fetch("not_run_target_ids")
    refute_nil pbt.fetch("precision_ci95")
    refute_nil pbt.fetch("recall_ci95")

    lean = report.dig("methods", "lean")
    assert_equal 0, lean.fetch("precision_denominator")
    assert_nil lean.fetch("precision")
    assert_nil lean.fetch("precision_ci95")

    additional = report.fetch("additional_vs_baseline")
    assert_equal ["t3", "t4", "t5"], additional.fetch("baseline_missed_target_ids")
    assert_equal 1, additional.dig("methods", "pbt", "unique_additional_detections")
    assert_equal ["t3"], additional.dig("methods", "pbt", "unique_additional_target_ids")
    assert_equal 2, additional.dig("methods", "rails_formal", "unique_additional_detections")
    assert_equal ["t3", "t4"], additional.dig("methods", "rails_formal", "unique_additional_target_ids")

    assert_equal 2, report.fetch("by_app").length
    app_a_rspec = report.dig("by_app", "app_a", "methods", "rspec")
    assert_equal 2, app_a_rspec.fetch("true_positives")
    assert_equal 1.0, app_a_rspec.fetch("recall")
    refute_nil app_a_rspec.fetch("recall_ci95")
    app_b_pbt = report.dig("by_app", "app_b", "methods", "pbt")
    assert_equal 1, app_b_pbt.fetch("unknown")
    assert_equal 4, app_b_pbt.dig("denominators", "targets")
    assert report.fetch("by_discovery_kind").key?("historical_defect_holdout")
    assert report.fetch("by_discovery_kind").key?("control")
  end

  def test_comparison_requires_same_targets_same_budget_and_holdout_separation
    commit = sha40("same-budget-app")
    targets = [
      make_target("t1", "app_a", "development", "defect", commit),
      make_target("n1", "app_a", "development", "normal", commit)
    ]
    rows = build_rows(targets, "t1" => { "pbt" => "detected" })
    budget = { "cost_units" => 10, "wall_seconds" => 60 }
    report = V.compare(rows: rows, targets: targets, budget: budget, scope: "real_oss")
    assert_equal 1, report.dig("methods", "pbt", "true_positives")

    row_budget_mismatch = rows.map do |row|
      row["target_id"] == "t1" && row["method"] == "pbt" ? row.merge("budget" => { "cost_units" => 11 }) : row
    end
    budget_error = assert_raises(V::InvalidInput) do
      V.compare(rows: row_budget_mismatch, targets: targets, budget: budget, scope: "real_oss")
    end
    assert_includes budget_error.message, "budget differs"

    missing_target_rows = rows.reject { |row| row["target_id"] == "t1" && row["method"] == "pbt" }
    target_error = assert_raises(V::InvalidInput) do
      V.compare(rows: missing_target_rows, targets: targets, budget: budget, scope: "real_oss")
    end
    assert_includes target_error.message, "same-target coverage"

    span_app_targets = [
      make_target("t1", "app_a", "development", "defect", commit),
      make_target("t2", "app_a", "holdout", "defect", commit)
    ]
    span_app_rows = build_rows(span_app_targets)
    span_error = assert_raises(V::InvalidInput) do
      V.compare(rows: span_app_rows, targets: span_app_targets, budget: budget, scope: "real_oss")
    end
    assert_includes span_error.message, "spans development and holdout"

    span_root_targets = [
      make_target("t1", "app_a", "development", "defect", commit),
      make_target("t2", "app_b", "holdout", "defect", sha40("other"), "root_cause_id" => "root_t1")
    ]
    span_root_rows = build_rows(span_root_targets)
    root_error = assert_raises(V::InvalidInput) do
      V.compare(rows: span_root_rows, targets: span_root_targets, budget: budget, scope: "real_oss")
    end
    assert_includes root_error.message, "root cause"

    synthetic_target = targets.map do |target|
      target["id"] == "t1" ? target.merge("provenance" => "synthetic_mutation") : target
    end
    assert_raises(V::ContaminationError) do
      V.compare(rows: rows, targets: synthetic_target, budget: budget, scope: "real_oss")
    end

    synthetic_row = rows.map do |row|
      row["target_id"] == "t1" && row["method"] == "pbt" ? row.merge("provenance" => "artificial_mutation") : row
    end
    assert_raises(V::ContaminationError) do
      V.compare(rows: synthetic_row, targets: targets, budget: budget, scope: "real_oss")
    end

    short_commit_targets = [make_target("t1", "app_a", "development", "defect", "deadbeef")]
    short_rows = build_rows(short_commit_targets)
    assert_raises(V::InvalidInput) do
      V.compare(rows: short_rows, targets: short_commit_targets, budget: budget, scope: "real_oss")
    end

    neutral = V.neutral_fixture_comparison
    assert_equal "neutral_fixture", neutral.fetch("scope")
    assert_equal false, neutral.fetch("counts_as_real_oss_evidence")
    assert_equal 2, neutral.dig("by_app").length
  end

  def test_baseline_not_run_excluded_from_additional_and_pbt_lean_overlap_deduplicated
    commit = sha40("additional-app")
    targets = [
      make_target("t1", "app_a", "holdout", "defect", commit),
      make_target("t2", "app_a", "holdout", "defect", commit),
      make_target("t3", "app_a", "holdout", "defect", commit),
      make_target("t4", "app_a", "holdout", "defect", commit)
    ]
    overrides = {
      "t1" => { "static_analysis" => "detected", "rspec" => "missed", "ai_review" => "missed", "pbt" => "detected" },
      "t2" => { "static_analysis" => "missed", "rspec" => "not_run", "ai_review" => "missed", "pbt" => "detected" },
      "t3" => { "static_analysis" => "missed", "rspec" => "missed", "ai_review" => "missed", "pbt" => "detected", "lean" => "detected" },
      "t4" => { "static_analysis" => "missed", "rspec" => "missed", "ai_review" => "missed", "pbt" => "missed" }
    }
    rows = build_rows(targets, overrides)
    budget = { "cost_units" => 50 }
    report = V.compare(rows: rows, targets: targets, budget: budget, scope: "real_oss")
    additional = report.fetch("additional_vs_baseline")

    assert_equal true, additional.fetch("baseline_methods_complete")
    assert_equal ["t2"], additional.fetch("baseline_incomplete_target_ids")
    assert_equal true, additional.fetch("baseline_excluded_from_additional")
    assert_equal ["t3", "t4"], additional.fetch("baseline_missed_target_ids")
    assert_equal 1, additional.dig("methods", "pbt", "unique_additional_detections")
    assert_equal ["t3"], additional.dig("methods", "pbt", "unique_additional_target_ids")
    assert_equal 1, additional.dig("methods", "lean", "unique_additional_detections")
    assert_equal ["t3"], additional.dig("methods", "lean", "unique_additional_target_ids")
    assert_equal 1, additional.dig("union", "unique_additional_detections")
    assert_equal ["t3"], additional.dig("union", "target_ids")
    assert_equal({ "pbt+lean" => 1 }, additional.fetch("overlap"))
    assert_equal 1, report.dig("methods", "rspec", "not_run")
    assert_equal ["t2"], report.dig("methods", "rspec", "not_run_target_ids")

    no_ai_rows = rows.reject { |row| row["method"] == "ai_review" }
    no_ai_report = V.compare(rows: no_ai_rows, targets: targets, budget: budget, scope: "real_oss")
    no_ai_additional = no_ai_report.fetch("additional_vs_baseline")
    assert_equal false, no_ai_additional.fetch("baseline_methods_complete")
    assert_equal 4, no_ai_additional.fetch("baseline_incomplete_count")
    assert_equal 0, no_ai_additional.dig("union", "unique_additional_detections")
    assert_equal ["static_analysis", "rspec"], no_ai_additional.fetch("baseline_methods_present")
    assert_equal true, no_ai_additional.fetch("baseline_excluded_from_additional")

    zero_overrides = targets.to_h do |target|
      [target["id"], V::METHODS.to_h { |method_name| [method_name, "missed"] }]
    end
    zero_rows = build_rows(targets, zero_overrides)
    zero_report = V.compare(rows: zero_rows, targets: targets, budget: budget, scope: "real_oss")
    zero_additional = zero_report.fetch("additional_vs_baseline")
    assert_equal 0, zero_additional.dig("union", "unique_additional_detections")
    assert_equal 0, zero_additional.dig("methods", "pbt", "unique_additional_detections")
    assert_equal 0, zero_additional.dig("methods", "lean", "unique_additional_detections")

    stopped_overrides = zero_overrides.merge(
      "t3" => V::METHODS.to_h { |method_name| [method_name, "missed"] }.merge("lean" => "not_run", "smt" => "unknown")
    )
    stopped_rows = build_rows(targets, stopped_overrides)
    stopped_report = V.compare(rows: stopped_rows, targets: targets, budget: budget, scope: "real_oss")
    assert_equal 1, stopped_report.dig("methods", "lean", "not_run")
    assert_equal 1, stopped_report.dig("methods", "smt", "unknown")
    assert_equal 4, stopped_report.dig("methods", "lean", "denominators", "not_run")
  end

  def test_cli_help_status_compare_rejects_contamination_and_fixture_never_claims_oss
    stdout, stderr, status = cli("--help")
    assert_equal 0, status.exitstatus, stderr
    assert_includes stdout, "status"
    assert_includes stdout, "registry"
    assert_includes stdout, "compare"
    assert_includes stdout, "--fixture"

    _stdout, stderr, status = cli("unknown-mode")
    assert_equal 2, status.exitstatus
    assert_includes stderr, "unknown mode"

    stdout, stderr, status = cli("status")
    assert_equal 0, status.exitstatus, stderr
    report = JSON.parse(stdout)
    assert_equal V::REPORT_KIND, report.fetch("kind")
    assert_equal 47, report.fetch("issue_id")
    assert_equal "not_run", report.fetch("status")
    assert_equal false, report.fetch("real_oss_target_claim")
    assert_equal false, report.dig("external_oss", "acquisition_performed")
    assert_equal false, report.dig("target_assessment", "neutral_fixtures_counted_toward_oss_target")

    _stdout, _stderr, status = cli("status", "--require-target")
    assert_equal 1, status.exitstatus

    stdout, stderr, status = cli("status", "--neutral-fixtures")
    assert_equal 0, status.exitstatus, stderr
    fixture_report = JSON.parse(stdout)
    assert_equal "not_run", fixture_report.fetch("status")
    assert_equal false, fixture_report.fetch("real_oss_target_claim")
    assert_equal false, fixture_report.dig("neutral_fixture", "counts_as_real_oss_evidence")
    assert_equal false, fixture_report.dig("neutral_fixture", "counts_toward_oss_target")
    assert_equal "neutral_fixture_only", fixture_report.dig("neutral_fixture", "comparison", "status")

    stdout, stderr, status = cli("compare", "--fixture")
    assert_equal 0, status.exitstatus, stderr
    compare_report = JSON.parse(stdout)
    comparison = compare_report.fetch("comparison")
    assert_equal "neutral_fixture", comparison.fetch("scope")
    assert_equal false, comparison.fetch("counts_as_real_oss_evidence")
    assert_equal false, compare_report.fetch("real_oss_target_claim")
    additional = comparison.fetch("additional_vs_baseline")
    assert_equal ["neutral_hold_defect_6"], additional.fetch("baseline_incomplete_target_ids")
    assert_equal 1, additional.dig("overlap", "pbt+lean")
    assert_equal 2, additional.dig("union", "unique_additional_detections")
    assert_equal 2, additional.dig("methods", "rails_formal", "unique_additional_detections")
    assert_equal 1, comparison.dig("methods", "pbt", "false_positives")
    assert_equal 1, comparison.dig("methods", "ai_review", "unknown")

    _stdout, _stderr, status = cli("compare", "--fixture", "--require-target")
    assert_equal 1, status.exitstatus

    Dir.mktmpdir("gap47-cli-") do |dir|
      output = File.join(dir, "status.json")
      stdout, stderr, status = cli("status", "--output", output)
      assert_equal 0, status.exitstatus, stderr
      assert_equal "", stdout
      assert File.file?(output)
      assert_equal "not_run", JSON.parse(File.binread(output)).fetch("status")

      bad_payload = {
        "scope" => "real_oss",
        "budget" => { "cost_units" => 1 },
        "targets" => [make_target("bad_t", "app_a", "holdout", "defect", sha40("bad"), "provenance" => "synthetic_mutation")],
        "rows" => V::METHODS.map { |method_name| { "target_id" => "bad_t", "method" => method_name, "outcome" => "missed" } }
      }
      bad_path = File.join(dir, "bad.json")
      File.write(bad_path, JSON.generate(bad_payload))
      _stdout, stderr, status = cli("compare", "--input", bad_path)
      assert_equal 2, status.exitstatus
      assert_includes stderr, "synthetic"
    end
  end

  def test_evidence_json_supports_not_run_and_executed_states
    evidence = JSON.parse(File.binread(EVIDENCE))
    assert_equal V::EVIDENCE_KIND, evidence.fetch("kind")
    assert_equal 47, evidence.fetch("issue_id")
    assert_equal V::SCHEMA_VERSION, evidence.fetch("schema_version")
    assert_includes evidence.fetch("work_ids"), "GAP.47.1"
    assert_includes evidence.fetch("work_ids"), "GAP.47.2"
    assert_includes evidence.fetch("work_ids"), "GAP.47.3"

    commands = evidence.fetch("commands")
    refute_empty commands
    commands.each do |row|
      refute_empty row.fetch("command").to_s
      if row.fetch("status") == "not_run"
        assert_nil row["exit_code"]
        assert_nil row["executed_at"]
      else
        assert_equal 0, row.fetch("exit_code")
        refute_nil row["executed_at"]
      end
    end

    test_counts = evidence.fetch("test_counts")
    if test_counts.fetch("status") == "not_run"
      assert_operator test_counts.fetch("planned_test_methods"), :>, 0
      assert_equal 0, test_counts.fetch("runs")
      assert_equal 0, test_counts.fetch("passed")
      assert_equal 0, test_counts.fetch("failures")
      assert_equal 0, test_counts.fetch("errors")
      assert_nil test_counts["exit_code"]
    else
      assert_operator test_counts.fetch("runs"), :>, 0
      assert_operator test_counts.fetch("passed"), :>, 0
      assert_equal 0, test_counts.fetch("failures")
      assert_equal 0, test_counts.fetch("errors")
      assert_equal 0, test_counts.fetch("exit_code")
    end

    external = evidence.fetch("external_oss_evaluation")
    if external.fetch("status") == "not_run"
      assert_equal false, external.fetch("acquisition_performed")
      assert_equal 0, external.fetch("app_count")
      assert_equal 0, external.fetch("real_defect_count")
      assert_nil external["evaluation_period"]
    else
      assert_equal true, external.fetch("acquisition_performed")
      assert_operator external.fetch("app_count"), :>=, 5
      assert_operator external.fetch("real_defect_count"), :>=, 100
      refute_nil external["evaluation_period"]
    end
    assert_equal true, external.dig("holdout", "separated")
    assert_equal V::OSS_TARGET_APP_COUNT, external.fetch("target_app_count")
    assert_equal V::OSS_TARGET_ITEM_COUNT, external.fetch("target_item_count")

    assessment = evidence.fetch("target_assessment")
    assert_equal false, assessment.fetch("neutral_fixtures_counted_toward_oss_target")
    if external.fetch("status") == "not_run"
      assert_equal false, assessment.fetch("claimed_real_oss_target")
      assert_equal 0, assessment.fetch("measured_app_count")
      assert_equal 0, assessment.fetch("measured_real_defect_count")
    end

    limitations = evidence.fetch("limitations").join("\n")
    assert_includes limitations.downcase, "not_run"
    assert_includes limitations.downcase, "5"
    assert_includes limitations.downcase, "100"
  end
end
