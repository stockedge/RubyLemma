# frozen_string_literal: true

require "digest"
require "minitest/autorun"
require "json"
require_relative "../lib/rails_formal/gap_47_leak_free_evaluator"

class Gap47LeakFreeEvaluatorTest < Minitest::Test
  DATA_DIR = File.expand_path("../external_evaluations/oss_5apps_100defects", __dir__)

  def sha256(text)
    Digest::SHA256.hexdigest(text)
  end

  def source_target(id:, app_id:, file_path:, truth:, source:, commit: "c1", extra: {})
    {
      "id" => id,
      "app_id" => app_id,
      "file_path" => file_path,
      "commit" => commit,
      "ground_truth" => truth,
      "source_sha256" => sha256(source)
    }.merge(extra)
  end

  def valid_g33_evidence(target_id:, source_sha256:)
    {
      "verdict" => "true_negative",
      "adjudicator" => "independent_reviewer",
      "evidence_id" => "ctrl-audit-1",
      "target_id" => target_id,
      "source" => "independent_manual_review",
      "model" => "eval_model",
      "run_id" => "eval-run-1",
      "source_sha256" => source_sha256,
      "ai_response_sha256" => sha256("no finding"),
      "adjudication_version" => "3.3.0",
      "target_specification" => "SPEC-CTRL-1",
      "rationale" => "Normal control confirmed against independent regression specification.",
      "independent_spec_basis" => {
        "specification_id" => "SPEC-CTRL-1",
        "source" => "existing_regression_test",
        "source_revision" => "rev-1",
        "specification_sha256" => sha256("spec"),
        "independent_approval" => {
          "approval_id" => "approval-1",
          "approver" => "independent_maintainer",
          "approver_role" => "maintainer",
          "source" => "independent_review_record",
          "approved_at" => "2026-12-18T00:00:00Z",
          "approval_record_sha256" => sha256("approval-record"),
          "independent_of_producer" => true
        }
      },
      "reachable_initial_state" => {
        "description" => "clean method with no defect",
        "reachability_basis" => "constructed from target source at pinned commit"
      },
      "minimal_input" => {
        "input" => "none",
        "minimality_basis" => "no input needed for normal control"
      },
      "expected_result" => "no finding",
      "observed_result" => "no finding",
      "real_environment_reproduction" => {
        "executed" => true,
        "environment" => "CRuby 4.0.10 evaluator unit fixture",
        "command" => "ruby test/gap_47_leak_free_evaluator_test.rb",
        "reproduced_at" => "2026-12-18T00:00:00Z",
        "reproduction_sha256" => sha256("repro")
      },
      "root_cause" => "no defect in scope (normal control)",
      "regression_test" => {
        "test_id" => "ctrl-audit-1",
        "path" => "test/normal_control_test.rb",
        "sha256" => sha256("regression")
      },
      "pre_fix_failure_observed" => true,
      "post_fix_success_observed" => true
    }
  end

  def test_saved_leak_free_120_eval_and_comparative_benchmark_artifacts
    eval_doc = JSON.parse(File.read(File.join(DATA_DIR, "leak_free_prism_eval_v1.json"), encoding: "utf-8"))
    cmp_doc = JSON.parse(File.read(File.join(DATA_DIR, "comparative_benchmark_v1.json"), encoding: "utf-8"))
    split_doc = JSON.parse(File.read(File.join(DATA_DIR, "holdout_split_v1.json"), encoding: "utf-8"))

    assert_equal "verified_no_leakage_in_inspected_evidence", eval_doc.dig("input_generation_audit", "status")
    assert_equal true, eval_doc.dig("input_generation_audit", "safe_confirmed")
    assert_equal 120, eval_doc["total_targets"]
    assert_equal 120, eval_doc["sha256_verified_count"]
    assert_equal 33, eval_doc.dig("strata", "all", "counts", "unknown")
    assert_equal 17, eval_doc.dig("strata", "all", "counts", "tp")
    assert_equal 0, eval_doc.dig("strata", "all", "counts", "fp")
    assert_equal 0, eval_doc.dig("strata", "all", "counts", "tn")
    assert_equal 70, eval_doc.dig("strata", "all", "counts", "fn")
    assert_equal 17, eval_doc.dig("unknown_by_reason", "unsupported_constructs")
    assert_equal 16, eval_doc.dig("unknown_by_reason", "unadjudicated_normal_control")
    assert_equal 72, eval_doc.dig("strata", "holdout", "total_targets")
    assert_equal 48, eval_doc.dig("strata", "train_dev", "total_targets")
    assert_equal true, eval_doc.dig("holdout_split_validation", "app_disjoint")
    assert_equal true, eval_doc.dig("holdout_split_validation", "same_app_or_file_disjoint")
    assert_equal %w[chatwoot discourse rubygems_org], eval_doc.dig("holdout_split_validation", "holdout_app_ids")
    assert_equal %w[lobsters mastodon], eval_doc.dig("holdout_split_validation", "train_dev_app_ids")
    refute_empty eval_doc["unknown_holdout_candidates"]

    assert_equal true, split_doc["app_level_disjoint"]
    assert_equal 72, split_doc["holdout_count"]
    assert_equal 48, split_doc["train_dev_count"]
    holdout_apps = eval_doc["per_target"].select { |r| r["split"] == "holdout" }.map { |r| r["app_id"] }.uniq.sort
    train_apps = eval_doc["per_target"].select { |r| r["split"] == "train_dev" }.map { |r| r["app_id"] }.uniq.sort
    assert_empty holdout_apps & train_apps
    assert_equal %w[chatwoot discourse rubygems_org], holdout_apps
    assert_equal %w[lobsters mastodon], train_apps

    arms = cmp_doc.fetch("arms").to_h { |a| [a["arm_id"], a] }
    assert_equal 8, cmp_doc["arm_count"]
    assert_equal 120, arms.fetch("rspec_baseline_120").dig("counts", "not_run")
    assert_equal 120, arms.fetch("lean_arm_120").dig("counts", "not_run")
    assert_equal 8, arms.fetch("deepseek_pr234_strict_root_cause_120_with_leakage_caveat").dig("counts", "tp")
    assert_equal 17, arms.fetch("generic_prism_semantic_leak_free_all_120").dig("counts", "tp")
    assert_equal 33, arms.fetch("generic_prism_semantic_leak_free_all_120").dig("counts", "unknown")
  end

  def test_evaluator_fails_closed_on_sha_mismatch_unsupported_and_unadjudicated_controls
    clean = "class Clean\n  def f; 1 + 1; end\nend\n"
    finding = "class Bug\n  def f; params[:q].strip; end\nend\n"
    finding_and_unsupported = "class Dyn\n  def f; params[:q].strip; send(:other); end\nend\n"
    unsupported_normal = "class NormalDyn\n  def g; send(:other); end\nend\n"
    evidenced = valid_g33_evidence(target_id: "u_evidenced_control", source_sha256: sha256(clean))

    targets = [
      source_target(id: "u_sha_mismatch", app_id: "app_a", file_path: "a.rb", truth: "defect",
                    source: finding, extra: { "source_sha256" => "0" * 64 }),
      source_target(id: "u_unsupported_defect", app_id: "app_b", file_path: "b.rb", truth: "defect",
                    source: finding_and_unsupported),
      source_target(id: "u_unsupported_normal", app_id: "app_c", file_path: "c.rb", truth: "normal",
                    source: unsupported_normal),
      source_target(id: "u_unadjudicated_control", app_id: "app_d", file_path: "d.rb", truth: "normal",
                    source: clean),
      source_target(id: "u_evidenced_control", app_id: "app_e", file_path: "e.rb", truth: "normal",
                    source: clean, extra: { "independent_evidence" => evidenced })
    ]
    sources = {
      "u_sha_mismatch" => finding,
      "u_unsupported_defect" => finding_and_unsupported,
      "u_unsupported_normal" => unsupported_normal,
      "u_unadjudicated_control" => clean,
      "u_evidenced_control" => clean
    }
    split = RailsFormal::Gap47LeakFreeInput.split_holdout(
      targets, holdout_ratio: 0.3,
      app_splits: { "app_a" => "development", "app_b" => "development", "app_c" => "development",
                    "app_d" => "development", "app_e" => "holdout" }
    )

    res = RailsFormal::Gap47LeakFreeEvaluator.evaluate(
      targets: targets,
      holdout_split: split,
      source_loader: ->(sanitized) { sources[sanitized["target_id"]] }
    )
    rows = res["per_target"].to_h { |r| [r["target_id"], r] }

    assert_equal "unknown", rows["u_sha_mismatch"]["outcome"]
    assert_equal "source_sha_mismatch", rows["u_sha_mismatch"]["unknown_reason"]
    assert_equal false, rows["u_sha_mismatch"]["sha256_matched"]

    assert_equal "unknown", rows["u_unsupported_defect"]["outcome"]
    assert_equal "unsupported_constructs", rows["u_unsupported_defect"]["unknown_reason"]
    assert_equal "unknown", rows["u_unsupported_normal"]["outcome"]
    assert_equal "unsupported_constructs", rows["u_unsupported_normal"]["unknown_reason"]

    assert_equal "unknown", rows["u_unadjudicated_control"]["outcome"]
    assert_equal "unadjudicated_normal_control", rows["u_unadjudicated_control"]["unknown_reason"]
    assert_equal "true_negative", rows["u_evidenced_control"]["outcome"]
    assert_equal "independent_control_evidence", rows["u_evidenced_control"]["decision_basis"]

    counts = res.dig("strata", "all", "counts")
    assert_equal 0, counts["tp"], "sha mismatch/unsupported defect must not be TP"
    assert_equal 0, counts["fp"], "unsupported flagged normal must not be FP"
    assert_equal 0, counts["fn"], "sha mismatch/unsupported defect must not be decided FN"
    assert_equal 1, counts["tn"], "only independently evidenced normal control is TN"
    assert_equal 4, counts["unknown"]
    assert_equal 1, res.dig("unknown_by_reason", "source_sha_mismatch")
    assert_equal 2, res.dig("unknown_by_reason", "unsupported_constructs")
    assert_equal 1, res.dig("unknown_by_reason", "unadjudicated_normal_control")
  end

  def test_evaluator_rejects_mixed_app_holdout_split
    source = "class X\n  def f; 1; end\nend\n"
    targets = [
      source_target(id: "u_def_1", app_id: "same_app", file_path: "a.rb", truth: "defect", source: source),
      source_target(id: "u_ctrl_1", app_id: "same_app", file_path: "b.rb", truth: "normal", source: source)
    ]
    mixed_split = { "holdout_ids" => ["u_def_1"], "train_dev_ids" => ["u_ctrl_1"], "split_sha256" => "mixed" }

    error = assert_raises(ArgumentError) do
      RailsFormal::Gap47LeakFreeEvaluator.evaluate(
        targets: targets,
        holdout_split: mixed_split,
        source_loader: ->(_sanitized) { source }
      )
    end
    assert_match(/mixes app/, error.message)
  end
end
