# frozen_string_literal: true

require "minitest/autorun"
require "json"
require_relative "../lib/rails_formal/gap_47_independent_audit"

class Gap47LeakFreeAiRunTest < Minitest::Test
  RUN_PATH = File.expand_path("../external_evaluations/oss_5apps_100defects/runs/leak_free_holdout_30_deepseek.json", __dir__)

  def test_leak_free_workers_ai_holdout_30_run_is_symmetric_and_verified
    assert File.file?(RUN_PATH), "missing leak_free_holdout_30_deepseek.json"
    doc = JSON.parse(File.read(RUN_PATH, encoding: "utf-8"))

    assert_equal "@cf/deepseek-ai/deepseek-v4.1-flash-1214", doc["model"]
    assert_equal "verified_no_leakage_in_inspected_evidence", doc.dig("input_generation_audit", "status")
    assert_equal true, doc.dig("input_generation_audit", "safe_confirmed")
    assert_equal false, doc.dig("input_generation_manifest", "uses_future_changed_lines")
    assert_equal false, doc.dig("input_generation_manifest", "uses_after_commit_or_patch")
    assert_equal doc.dig("input_generation_manifest", "defect_window_strategy"),
                 doc.dig("input_generation_manifest", "control_window_strategy")

    # Re-audit the stored manifest independently
    reaudit = RailsFormal::Gap47IndependentAudit.inspect_input_generation(input_manifest: doc["input_generation_manifest"])
    assert_equal true, reaudit["safe_confirmed"]

    assert_equal 30, doc.fetch("results").length
    doc.fetch("results").each do |r|
      assert_match(/\A[0-9a-f]{64}\z/, r["ai_response_sha256"].to_s)
      assert_match(/\A[0-9a-f]{64}\z/, r["snippet_sha256"].to_s)
    end
  end
end
