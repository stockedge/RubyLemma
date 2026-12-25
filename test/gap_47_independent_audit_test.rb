# frozen_string_literal: true

require "digest"
require "json"
require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gap_47_independent_audit"

class Gap47IndependentAuditTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  DATA_DIR = File.join(ROOT, "external_evaluations", "oss_5apps_100defects")
  A = RailsFormal::Gap47IndependentAudit

  def make_run_item(target_id:, ground_truth:, outcome:, reason:, root_cause_id: nil, source_sha256: "a" * 64)
    {
      "target_id" => target_id,
      "root_cause_id" => root_cause_id || "rc:#{target_id}",
      "ground_truth" => ground_truth,
      "outcome" => outcome,
      "source_sha256" => source_sha256,
      "ai" => {
        "flagged" => %w[detected false_positive].include?(outcome),
        "defect_class" => "logic_bug",
        "reason" => reason
      }
    }
  end

  def digest_text(text)
    Digest::SHA256.hexdigest(text.to_s)
  end

  def make_adjudication(item, verdict:, model: "test-model", run_id: "run-1",
                        response_sha_override: nil, source_sha_override: nil)
    {
      "target_id" => item["target_id"],
      "root_cause_id" => item["root_cause_id"],
      "model" => model,
      "run_id" => run_id,
      "source_sha256" => source_sha_override || item["source_sha256"],
      "ai_response_sha256" => response_sha_override || A.canonical_response_sha256(item["ai"]),
      "verdict" => verdict,
      "adjudicator" => "independent_reviewer",
      "adjudication_version" => "3.3.0",
      "target_specification" => "SPEC-01",
      "rationale" => "Verified against independent specification",
      "independent_spec_basis" => {
        "specification_id" => "SPEC-01",
        "source" => "existing_regression_test",
        "source_revision" => "rev-1",
        "specification_sha256" => digest_text("spec-01"),
        "independent_approval" => {
          "approval_id" => "approval-01",
          "approver" => "independent_spec_maintainer",
          "approver_role" => "maintainer",
          "source" => "independent_review_record",
          "approved_at" => "2026-12-18T00:00:00Z",
          "approval_record_sha256" => digest_text("approval-record"),
          "independent_of_producer" => true
        }
      },
      "reachable_initial_state" => {
        "description" => "upstream source state at pinned commit",
        "reachability_basis" => "initial state constructed from repository commit"
      },
      "minimal_input" => {
        "input" => "minimal triggering input",
        "minimality_basis" => "deterministic reducer minimal input"
      },
      "expected_result" => "specified behavior differs from observed behavior",
      "observed_result" => "observed defect behavior",
      "real_environment_reproduction" => {
        "executed" => true,
        "environment" => "CRuby 4.0.10 unit fixture environment",
        "command" => "ruby test/gap_47_independent_audit_test.rb",
        "reproduced_at" => "2026-12-18T00:00:00Z",
        "reproduction_sha256" => digest_text("repro")
      },
      "root_cause" => "root cause matches issue evidence",
      "regression_test" => {
        "test_id" => "reg-#{item['target_id']}",
        "path" => "test/regression_test.rb",
        "sha256" => digest_text("regression-test")
      },
      "pre_fix_failure_observed" => true,
      "post_fix_success_observed" => true
    }
  end

  # Negative 1: Changing AI response on a previously exact-match target ID invalidates old adjudication
  def test_negative_1_changing_ai_response_cannot_reuse_old_adjudication
    orig = make_run_item(target_id: "lobsters_defect_12", ground_truth: "defect", outcome: "detected",
                         reason: "on_duplicate hardcodes value + 1 instead of amount")
    adj = make_adjudication(orig, verdict: "exact_root_cause_match")

    mutated = make_run_item(target_id: "lobsters_defect_12", ground_truth: "defect", outcome: "detected",
                            reason: "style nitpick: method name could be shorter")
    res = A.score_run_with_adjudications(
      run_items: [mutated], adjudications: [adj], model: "test-model", run_id: "run-1"
    )
    assert_equal 0, res.dig("root_cause_strict", "confirmed_root_cause_tp")
    assert_equal 1, res.dig("counts", "adjudication_mismatch")
    assert_equal 1, res["adjudication_mismatches"].length
  end

  # Negative 2: Tampering with ai_response_sha256 in adjudication is detected as mismatch
  def test_negative_2_tampered_ai_response_sha_is_detected
    item = make_run_item(target_id: "t1", ground_truth: "defect", outcome: "detected", reason: "real bug")
    bad_adj = make_adjudication(item, verdict: "exact_root_cause_match", response_sha_override: "0" * 64)

    res = A.score_run_with_adjudications(
      run_items: [item], adjudications: [bad_adj], model: "test-model", run_id: "run-1"
    )
    assert_equal 0, res.dig("root_cause_strict", "confirmed_root_cause_tp")
    assert_equal 1, res.dig("counts", "adjudication_mismatch")
    assert_includes res["adjudication_mismatches"].first["mismatch_fields"], "ai_response_sha256"
  end

  # Negative 3: Unknown brand-new target ID with external adjudication is scored without changing scorer code
  def test_negative_3_unknown_target_id_scored_purely_from_external_adjudication
    refute A.const_defined?(:PHASE1_EXACT_MATCH_IDS), "scorer must not embed hardcoded exact-match IDs"

    brand_new_1 = make_run_item(target_id: "unknown_app_defect_999", ground_truth: "defect", outcome: "detected", reason: "exact bug")
    brand_new_2 = make_run_item(target_id: "unknown_app_defect_998", ground_truth: "defect", outcome: "detected", reason: "partial bug")
    brand_new_3 = make_run_item(target_id: "unknown_app_defect_997", ground_truth: "defect", outcome: "detected", reason: "unrelated warning")
    brand_new_4 = make_run_item(target_id: "unknown_app_defect_996", ground_truth: "defect", outcome: "detected", reason: "not yet reviewed")
    ctrl = make_run_item(target_id: "unknown_app_ctrl_01", ground_truth: "normal", outcome: "true_negative", reason: "clean")

    adjs = [
      make_adjudication(brand_new_1, verdict: "exact_root_cause_match"),
      make_adjudication(brand_new_2, verdict: "partial_match"),
      make_adjudication(brand_new_3, verdict: "unrelated_warning")
    ]
    res = A.score_run_with_adjudications(
      run_items: [brand_new_1, brand_new_2, brand_new_3, brand_new_4, ctrl],
      adjudications: adjs, model: "test-model", run_id: "run-1"
    )

    assert_equal 1, res.dig("root_cause_strict", "confirmed_root_cause_tp")
    assert_equal 1, res.dig("counts", "partial_match")
    assert_equal 1, res.dig("counts", "unrelated_warning")
    assert_equal 1, res.dig("counts", "unreviewed")
    assert_in_delta 0.75, res["adjudication_rate"], 1e-6
    assert_equal 2, res.dig("root_cause_with_partial", "exact_plus_partial_tp")
  end

  # Negative 4: Mixing fix diff / changed_lines into actual input-generation script or trace detects leakage
  def test_negative_4_fix_diff_leakage_detected_from_real_input_generation_evidence
    Dir.mktmpdir("evd-leak") do |dir|
      leaking_script = File.join(dir, "gen.rb")
      File.write(leaking_script, "lines = src.lines\nchanged_lines.each { |ln| pick(ln) }\npatch = commit['patch']\n")
      audit = A.inspect_input_generation(script_path: leaking_script)
      assert_equal "leakage_detected", audit["status"]
      assert_equal true, audit["leakage_detected"]
      assert_equal false, audit["safe_confirmed"]
      refute_empty audit["violations"]
    end
  end

  # Negative 5: Removing input-generation evidence yields `unknown` (NEVER safe_confirmed)
  def test_negative_5_missing_input_generation_evidence_is_unknown_never_safe
    audit = A.inspect_input_generation(script_path: nil, input_manifest: nil)
    assert_equal "unknown", audit["status"]
    assert_equal false, audit["safe_confirmed"]
    assert_nil audit["leakage_detected"]

    missing_file = A.inspect_input_generation(script_path: File.join(ROOT, "nonexistent_script_xyz.rb"))
    assert_equal "unknown", missing_file["status"]
    assert_equal false, missing_file["safe_confirmed"]
  end

  # Negative 6: All targets `unknown` must NEVER yield passing precision or recall
  def test_negative_6_all_unknown_never_produces_passing_precision_or_recall
    items = [
      make_run_item(target_id: "u1", ground_truth: "defect", outcome: "unknown", reason: ""),
      make_run_item(target_id: "u2", ground_truth: "normal", outcome: "unknown", reason: "")
    ]
    res = A.score_run_with_adjudications(run_items: items, adjudications: [], model: "m", run_id: "r")
    assert_equal true, res.dig("unknown_selection_bias", "all_unknown")
    assert_nil res.dig("root_cause_strict", "precision")
    assert_nil res.dig("root_cause_strict", "recall_decided")
    assert_equal 0.0, res.dig("root_cause_strict", "recall_full_denominator")
  end

  # Negative 7: Duplicate notifications sharing the same root_cause_id must NOT inflate root-cause TP count
  def test_negative_7_duplicate_root_cause_notifications_are_deduplicated
    i1 = make_run_item(target_id: "dup_a", root_cause_id: "shared_rc_01", ground_truth: "defect", outcome: "detected", reason: "bug copy 1")
    i2 = make_run_item(target_id: "dup_b", root_cause_id: "shared_rc_01", ground_truth: "defect", outcome: "detected", reason: "bug copy 2")
    adjs = [
      make_adjudication(i1, verdict: "exact_root_cause_match"),
      make_adjudication(i2, verdict: "exact_root_cause_match")
    ]
    res = A.score_run_with_adjudications(run_items: [i1, i2], adjudications: adjs, model: "test-model", run_id: "run-1")
    assert_equal 2, res.dig("counts", "exact_root_cause_match")
    assert_equal 1, res.dig("root_cause_strict", "unique_root_cause_tp")
    assert_equal 1, res.dig("root_cause_strict", "duplicate_root_cause_notifications_deduped")
  end

  # End-to-end saved PR #233 + PR #234 audit & reconciliation (no external AI calls)
  def test_saved_pr233_and_pr234_audit_uses_external_adjudications_and_real_script_inspection
    report = A.audit_saved_pr234(
      data_dir: DATA_DIR,
      adjudications_path: File.join(DATA_DIR, "adjudications", "pr234_deepseek_adjudications.json"),
      pr233_path: File.join(DATA_DIR, "runs", "pr233_ai_review.json"),
      input_script_path: File.join(ROOT, "tools", "run_gap47_workers_ai_review.rb")
    )
    assert_equal false, report["external_ai_reexecuted"]
    assert_equal 8, report.dig("scoring", "root_cause_strict", "confirmed_root_cause_tp")
    assert_equal 3, report.dig("scoring", "counts", "partial_match")
    assert_equal 30, report.dig("scoring", "counts", "unrelated_warning")
    assert_equal 0, report.dig("scoring", "counts", "unreviewed")
    assert_equal 1.0, report.dig("scoring", "adjudication_rate")
    assert_equal 0, report.dig("scoring", "counts", "adjudication_mismatch")
    assert_equal "leakage_detected", report.dig("benchmark_validity_audit", "input_generation_audit", "status")
    assert_equal false, report.dig("benchmark_validity_audit", "input_generation_audit", "safe_confirmed")

    # Cross-run PR #233 vs PR #234 reconciliation
    rec = report["pr233_vs_pr234_reconciliation"]
    assert_equal 120, rec["target_count"]
    assert_equal 46, rec["changed_outcome_count"]
    assert_equal 57, rec.dig("pr233_tally", "unknown")
    assert_equal 11, rec.dig("pr234_tally", "unknown")
  end
end
