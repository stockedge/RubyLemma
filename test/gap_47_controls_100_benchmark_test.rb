# frozen_string_literal: true

require "minitest/autorun"
require "json"

class Gap47Controls100BenchmarkTest < Minitest::Test
  DATA_DIR = File.expand_path("../external_evaluations/oss_5apps_100defects", __dir__)

  def test_100_independent_real_oss_controls_and_200_target_leak_free_benchmark
    controls = JSON.parse(File.read(File.join(DATA_DIR, "controls_100_v1.json"), encoding: "utf-8"))
    eval200 = JSON.parse(File.read(File.join(DATA_DIR, "leak_free_prism_eval_200_v2.json"), encoding: "utf-8"))
    cmp2 = JSON.parse(File.read(File.join(DATA_DIR, "comparative_benchmark_v2.json"), encoding: "utf-8"))
    registry = JSON.parse(File.read(File.join(DATA_DIR, "registry.json"), encoding: "utf-8"))

    # 100 independent real OSS controls (20 per app across 5 apps)
    assert_equal 100, controls["total_controls"]
    assert_equal 5, controls["per_app_counts"].length
    controls["per_app_counts"].each_value { |n| assert_equal 20, n }
    assert_equal 100, controls["controls"].map { |c| c["id"] }.uniq.length

    # Zero file-path overlap between historical defects and controls within each app
    defect_pairs = {}
    registry.fetch("apps").each do |a|
      Array(a["historical_defects"]).each { |d| defect_pairs[[a["id"], d["file_path"]]] = true }
    end
    controls.fetch("controls").each do |c|
      refute defect_pairs[[c["app_id"], c["file_path"]]], "control overlaps defect file: #{c['app_id']}:#{c['file_path']}"
      assert_match(/\A[0-9a-f]{64}\z/, c["source_sha256"].to_s)
    end

    # 200-target leak-free evaluation integrity (fail-closed: unadjudicated controls/unsupported are unknown)
    assert_equal 200, eval200["total_targets"]
    assert_equal 200, eval200["sha256_verified_count"]
    assert_equal "verified_no_leakage_in_inspected_evidence", eval200.dig("input_generation_audit", "status")
    assert_equal true, eval200.dig("input_generation_audit", "safe_confirmed")
    assert_equal 113, eval200.dig("strata", "all", "counts", "unknown")
    assert_equal 17, eval200.dig("strata", "all", "counts", "tp")
    assert_equal 120, eval200.dig("strata", "holdout", "total_targets")
    assert_equal 80, eval200.dig("strata", "train_dev", "total_targets")
    assert_equal true, eval200.dig("holdout_split_validation", "app_disjoint")
    assert_equal %w[chatwoot discourse rubygems_org], eval200.dig("holdout_split_validation", "holdout_app_ids")
    assert_equal %w[lobsters mastodon], eval200.dig("holdout_split_validation", "train_dev_app_ids")
    holdout_apps = eval200["per_target"].select { |r| r["split"] == "holdout" }.map { |r| r["app_id"] }.uniq
    train_apps = eval200["per_target"].select { |r| r["split"] == "train_dev" }.map { |r| r["app_id"] }.uniq
    assert_empty holdout_apps & train_apps

    # Comparative benchmark v2 records 100 controls and 1 confirmed holdout unknown auto-discovery
    assert_equal 100, cmp2["controls_count"]
    assert_equal 1, cmp2["holdout_auto_discovery_confirmed_count"]
    assert_equal 113, cmp2.dig("arms", 0, "counts", "unknown")
  end
end
