# frozen_string_literal: true

require "json"
require "minitest/autorun"
require_relative "../lib/rails_formal/gap_47_oss_benchmark"
require_relative "../lib/rails_formal/gap_125_ruby_coverage"

class Gap47RealOssDatasetTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  DATA_DIR = File.join(ROOT, "external_evaluations", "oss_5apps_100defects")
  B = RailsFormal::Gap47OssBenchmark

  def load_json(name)
    JSON.parse(File.read(File.join(DATA_DIR, name), encoding: "utf-8"))
  end

  def test_real_oss_registry_meets_5_apps_100_defects_with_holdout_and_zero_contamination
    registry = load_json("registry.json")
    validated = B.validate_registry!(registry)

    assert_equal "real_oss", validated["scope"]
    assert_equal true, validated["measured"]
    assert_equal 5, validated["app_count"]
    assert_equal 100, validated["real_defect_count"]
    assert_equal 2, validated.dig("app_count_by_split", "development")
    assert_equal 3, validated.dig("app_count_by_split", "holdout")
    assert_equal 40, validated.dig("item_count_by_split", "development")
    assert_equal 60, validated.dig("item_count_by_split", "holdout")
    assert_equal true, validated.dig("holdout", "disjoint_app_ids")
    assert_equal true, validated.dig("holdout", "root_cause_disjoint")
    assert_equal false, validated["artificial_mutations_mixed"]

    ta = B.target_assessment(registry)
    assert_equal true, ta["claimed_real_oss_target"], ta["reasons"].inspect
    assert_equal 5, ta["measured_app_count"]
    assert_equal 100, ta["measured_real_defect_count"]
    assert_equal 60, ta["holdout_item_count"]
    assert_equal false, ta["neutral_fixtures_counted_toward_oss_target"]
  end

  def test_real_oss_comparison_report_is_reproducible_and_honest_about_unexecuted_baselines
    registry = load_json("registry.json")
    compare_input = load_json("compare_input.json")
    committed_report = load_json("report.json")
    attempt_log = load_json("attempt_log.json")

    assert attempt_log["attempt_count"] >= 120

    recomputed = B.build_report(
      registry: registry,
      comparison: B.compare(
        rows: compare_input.fetch("rows"),
        targets: compare_input.fetch("targets"),
        budget: compare_input.fetch("budget"),
        scope: compare_input.fetch("scope")
      )
    )

    assert_equal committed_report.dig("target_assessment", "claimed_real_oss_target"),
                 recomputed.dig("target_assessment", "claimed_real_oss_target")
    assert_equal committed_report.dig("comparison", "methods"),
                 recomputed.dig("comparison", "methods")
    assert_equal 120, recomputed.dig("comparison", "target_count")
    assert_equal 100, recomputed.dig("comparison", "defect_target_count")
    assert_equal 20, recomputed.dig("comparison", "normal_control_count")

    # ai_review was executed via Cloudflare Workers AI; rspec remains honestly not_run -> additional detections must be 0
    assert_equal 120, recomputed.dig("comparison", "methods", "rspec", "not_run")
    assert_equal 0, recomputed.dig("comparison", "methods", "ai_review", "not_run")
    assert recomputed.dig("comparison", "methods", "ai_review", "true_positives") > 0
    assert_equal 120, recomputed.dig("comparison", "additional_vs_baseline", "baseline_incomplete_count")
    assert_equal 0, recomputed.dig("comparison", "additional_vs_baseline", "union", "unique_additional_detections")
  end

  def test_gap_125_dogfood_regression_parenthesized_division_does_not_crash
    cov = RailsFormal::Gap125RubyCoverage.coverage([
      { "path" => "div.rb", "source" => "def f(a, b)\n  x = a / (b + 1)\n  y = a / (0)\n  x + y\nend\n" }
    ])
    assert_equal 1, cov["denominator"]
    assert_equal 0, cov.dig("counts", "rejected")
  end
end
