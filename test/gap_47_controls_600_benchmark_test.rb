# frozen_string_literal: true

require "minitest/autorun"
require "json"

class Gap47Controls600BenchmarkTest < Minitest::Test
  DATA_DIR = File.expand_path("../external_evaluations/oss_5apps_100defects", __dir__)

  def test_600_independent_real_oss_controls_and_700_target_leak_free_benchmark
    controls = JSON.parse(File.read(File.join(DATA_DIR, "controls_600_v1.json"), encoding: "utf-8"))
    eval700 = JSON.parse(File.read(File.join(DATA_DIR, "leak_free_prism_eval_700_v3.json"), encoding: "utf-8"))
    registry = JSON.parse(File.read(File.join(DATA_DIR, "registry.json"), encoding: "utf-8"))

    assert_equal 600, controls["total_controls"]
    assert_equal 5, controls["per_app_counts"].length
    assert_equal 600, controls["controls"].map { |c| c["id"] }.uniq.length

    defect_pairs = {}
    registry.fetch("apps").each do |a|
      Array(a["historical_defects"]).each { |d| defect_pairs[[a["id"], d["file_path"]]] = true }
    end
    controls.fetch("controls").each do |c|
      refute defect_pairs[[c["app_id"], c["file_path"]]], "control overlaps defect file: #{c['app_id']}:#{c['file_path']}"
      assert_match(/\A[0-9a-f]{64}\z/, c["source_sha256"].to_s)
    end

    assert_equal 700, eval700["total_targets"]
    assert_equal 700, eval700["sha256_verified_count"]
    assert_equal "verified_no_leakage_in_inspected_evidence", eval700.dig("input_generation_audit", "status")
    assert_equal true, eval700.dig("input_generation_audit", "safe_confirmed")
    assert_equal 613, eval700.dig("strata", "all", "counts", "unknown")
    assert_equal 17, eval700.dig("strata", "all", "counts", "tp")
    assert_equal 430, eval700.dig("strata", "holdout", "total_targets")
    assert_equal 270, eval700.dig("strata", "train_dev", "total_targets")
    assert_equal true, eval700.dig("holdout_split_validation", "app_disjoint")
    assert_equal %w[chatwoot discourse rubygems_org], eval700.dig("holdout_split_validation", "holdout_app_ids")
    assert_equal %w[lobsters mastodon], eval700.dig("holdout_split_validation", "train_dev_app_ids")
    holdout_apps = eval700["per_target"].select { |r| r["split"] == "holdout" }.map { |r| r["app_id"] }.uniq
    train_apps = eval700["per_target"].select { |r| r["split"] == "train_dev" }.map { |r| r["app_id"] }.uniq
    assert_empty holdout_apps & train_apps
  end
end
