# frozen_string_literal: true

require "digest"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/gap_47_comparative_arms"
require_relative "../lib/rails_formal/gap_47_g33_adjudication"

class Gap47ComparativeArmsTest < Minitest::Test
  C = RailsFormal::Gap47ComparativeArms
  A = RailsFormal::Gap47G33Adjudication
  ROOT = File.expand_path("..", __dir__)
  CLI = File.join(ROOT, "tools", "gap_47_g33_benchmark.rb")

  def sha(text)
    Digest::SHA256.hexdigest(text.to_s)
  end

  def valid_adjudication(target_id:, verdict:)
    {
      "target_id" => target_id,
      "root_cause_id" => "rc-#{target_id}",
      "model" => "eval_model",
      "run_id" => "run-1",
      "source_sha256" => sha("source-#{target_id}"),
      "ai_response_sha256" => sha("ai-#{target_id}"),
      "verdict" => verdict,
      "adjudicator" => "independent_reviewer",
      "adjudication_version" => "3.3.0",
      "target_specification" => "SPEC-#{target_id}",
      "rationale" => "Independent G3.3 local fixture evidence.",
      "independent_spec_basis" => {
        "specification_id" => "SPEC-#{target_id}",
        "source" => "existing_regression_test",
        "source_revision" => "rev-1",
        "specification_sha256" => sha("spec-#{target_id}"),
        "independent_approval" => {
          "approval_id" => "approval-#{target_id}",
          "approver" => "independent_maintainer",
          "approver_role" => "maintainer",
          "source" => "independent_review_record",
          "approved_at" => "2026-12-18T00:00:00Z",
          "approval_record_sha256" => sha("approval-#{target_id}"),
          "independent_of_producer" => true
        }
      },
      "reachable_initial_state" => {
        "description" => "reachable initial state",
        "reachability_basis" => "constructed from pinned commit"
      },
      "minimal_input" => {
        "input" => "minimal input #{target_id}",
        "minimality_basis" => "deterministic reducer"
      },
      "expected_result" => "expected",
      "observed_result" => "observed",
      "real_environment_reproduction" => {
        "executed" => true,
        "environment" => "CRuby 4.0.10 local unit fixture",
        "command" => "ruby test/gap_47_comparative_arms_test.rb",
        "reproduced_at" => "2026-12-18T00:00:00Z",
        "reproduction_sha256" => sha("repro-#{target_id}")
      },
      "root_cause" => "root cause verified",
      "regression_test" => {
        "test_id" => "reg-#{target_id}",
        "path" => "test/regression_test.rb",
        "sha256" => sha("regression-#{target_id}")
      },
      "pre_fix_failure_observed" => true,
      "post_fix_success_observed" => true
    }
  end

  def row(target_id, truth, outcome, defect_class: "logic", warnings: nil, adjudication: nil)
    payload = {
      "target_id" => target_id,
      "ground_truth" => truth,
      "outcome" => outcome,
      "defect_class" => defect_class,
      "source_sha256" => sha("source-#{target_id}")
    }
    payload["warnings"] = warnings unless warnings.nil?
    payload["verification_adjudication"] = adjudication if adjudication
    payload
  end

  def plan_for(ids)
    C.build_preregistered_plan(
      target_ids: ids,
      registered_at: "2026-12-20T00:00:00Z"
    )
  end

  def synthetic_arms
    ids = %w[t1 t2 n1 n3]
    [
      {
        "arm_id" => "ai_only",
        "status" => "measured",
        "cost_usd" => 0.008,
        "median_seconds_per_target" => 2.0,
        "target_results" => [
          row("t1", "defect", "detected", defect_class: "authorization",
              warnings: [{ "classification" => "true_positive" }],
              adjudication: valid_adjudication(target_id: "t1", verdict: "exact_root_cause_match")),
          row("t2", "defect", "missed", defect_class: "calculation", warnings: []),
          row("n1", "normal", "false_positive", defect_class: "control",
              warnings: [{ "classification" => "false_positive" }, { "classification" => "false_positive" }]),
          row("n3", "normal", "true_negative", defect_class: "control", warnings: [])
        ]
      },
      {
        "arm_id" => "ai_plus_verification",
        "status" => "measured",
        "cost_usd" => 0.002,
        "median_seconds_per_target" => 1.0,
        "target_results" => [
          row("t1", "defect", "detected", defect_class: "authorization",
              warnings: [{ "classification" => "true_positive" }],
              adjudication: valid_adjudication(target_id: "t1", verdict: "exact_root_cause_match")),
          row("t2", "defect", "detected", defect_class: "calculation",
              warnings: [{ "classification" => "true_positive" }],
              adjudication: valid_adjudication(target_id: "t2", verdict: "exact_root_cause_match")),
          row("n1", "normal", "true_negative", defect_class: "control", warnings: []),
          row("n3", "normal", "true_negative", defect_class: "control", warnings: [])
        ]
      },
      {
        "arm_id" => "verification_only",
        "status" => "measured",
        "cost_usd" => 0.002,
        "median_seconds_per_target" => 1.0,
        "target_results" => [
          row("t1", "defect", "detected", defect_class: "authorization",
              warnings: [{ "classification" => "true_positive" }],
              adjudication: valid_adjudication(target_id: "t1", verdict: "exact_root_cause_match")),
          row("t2", "defect", "missed", defect_class: "calculation", warnings: []),
          row("n1", "normal", "true_negative", defect_class: "control", warnings: []),
          row("n3", "normal", "true_negative", defect_class: "control", warnings: [])
        ]
      },
      {
        "arm_id" => "spec_absent",
        "status" => "measured",
        "cost_usd" => 0.0,
        "median_seconds_per_target" => 0.5,
        "target_results" => [
          row("t1", "defect", "missed", defect_class: "authorization", warnings: []),
          row("t2", "defect", "missed", defect_class: "calculation", warnings: []),
          row("n1", "normal", "true_negative", defect_class: "control", warnings: []),
          row("n3", "normal", "true_negative", defect_class: "control", warnings: [])
        ]
      },
      {
        "arm_id" => "independent_property_exploration",
        "status" => "measured",
        "cost_usd" => 0.0,
        "median_seconds_per_target" => 0.5,
        "target_results" => [
          row("t1", "defect", "missed", defect_class: "authorization", warnings: []),
          row("t2", "defect", "missed", defect_class: "calculation", warnings: []),
          row("n1", "normal", "true_negative", defect_class: "control", warnings: []),
          row("n3", "normal", "true_negative", defect_class: "control", warnings: [])
        ]
      }
    ].map { |arm| arm.merge("target_ids" => ids) }
  end

  def find_pair(report, first, second)
    report.dig("paired_incremental", "pairs").find do |pair|
      [pair["arm_a"], pair["arm_b"]].sort == [first, second].sort
    end
  end

  def cli(*args)
    Open3.capture3(RbConfig.ruby, CLI, *args)
  end

  def test_scaffold_marks_all_required_arms_not_run_distinct_from_measured_zero
    ids = %w[a b c]
    scaffold = C.arm_scaffold(target_ids: ids)
    assert_equal C::REQUIRED_ARMS.sort, scaffold.map { |arm| arm["arm_id"] }.sort

    report = C.evaluate(arms: scaffold, preregistered_budget: nil, target_ids: ids)
    assert_equal "not_run", report["status"]
    assert_equal false, report["measured"]
    assert_equal C::REQUIRED_ARMS.sort, report["not_run_arms"].sort
    assert_equal [], report["missing_arms"]
    assert_equal 5, report["arms"].length
    report["arms"].each do |arm|
      assert_equal "not_run", arm["status"]
      assert_equal false, arm["measured"]
      assert_equal true, arm["not_run"]
      assert_equal "not_run_placeholder_zeros", arm["counts_meaning"]
      assert_equal 0, arm["counts"]["tp"]
      assert_equal 3, arm["counts"]["not_run"]
      assert_nil arm["precision"]
      assert_nil arm["recall_decided"]
      assert_nil arm["detection_rate_all_positives"]
      assert_nil arm["control_fpr_decided"]
      assert_nil arm["balanced_accuracy"]
      assert_nil arm.dig("verification_adjudicated_positives", "fpr_among_positives")
      assert_equal false, arm.dig("warning_unit", "measured")
    end

    assert_equal false, report.dig("supremacy_assessment", "supremacy_claim_allowed")
    assert_equal "refused", report.dig("supremacy_assessment", "status")
    assert_equal false, report.dig("supremacy_assessment", "superior_to_both_standalone")
    reasons = report.dig("supremacy_assessment", "reasons")
    assert_includes reasons, "missing_or_invalid_preregistered_fp_budget"
    assert reasons.any? { |reason| reason.start_with?("required_arms_not_run:") }
    assert_equal "not_run", report.dig("paired_incremental", "pairs", 0, "status")
    assert_nil report.dig("paired_incremental", "pairs", 0, "a_incremental_detections")

    measured_zero_rows = [
      row("a", "defect", "missed", defect_class: "logic", warnings: []),
      row("b", "normal", "true_negative", defect_class: "control", warnings: []),
      row("c", "normal", "true_negative", defect_class: "control", warnings: [])
    ]
    measured = C.evaluate(
      arms: [{ "arm_id" => "ai_only", "status" => "measured", "target_results" => measured_zero_rows }],
      target_ids: ids
    )
    measured_arm = measured["arms"].first
    assert_equal "measured", measured_arm["status"]
    assert_equal true, measured_arm["measured"]
    assert_equal "measured_counts", measured_arm["counts_meaning"]
    assert_equal 0, measured_arm["counts"]["tp"]
    assert_equal 1, measured_arm["counts"]["fn"]
    assert_equal 2, measured_arm["counts"]["tn"]
    assert_equal 0, measured_arm["counts"]["not_run"]
    assert_nil measured_arm["precision"]
    assert_equal 0.0, measured_arm["recall_decided"]
    assert_equal 0.0, measured_arm["control_fpr_decided"]
    assert_equal 0.5, measured_arm["balanced_accuracy"]
    refute_equal measured_arm["counts_meaning"], report["arms"].first["counts_meaning"]
  end

  def test_preregistered_budget_plan_validation_is_strict_and_digest_bound
    ids = %w[t1 t2 n1 n3]
    plan = plan_for(ids)
    assert_match(/\A[0-9a-f]{64}\z/, plan["plan_sha256"])
    validated = C.validate_plan!(plan, target_ids: ids)
    assert_equal true, validated["valid"]
    assert_equal true, plan["locked_before_evaluation"]
    assert_equal false, plan["retroactive_application_allowed"]

    missing = C.plan_validation(nil, target_ids: ids)
    assert_equal false, missing["valid"]
    assert_includes missing["errors"], "missing_or_invalid_preregistered_budget_plan"

    tampered = JSON.parse(JSON.generate(plan))
    tampered["budget_limits"]["max_false_positive_target_rate"] = 0.99
    tampered_result = C.plan_validation(tampered, target_ids: ids)
    assert_equal false, tampered_result["valid"]
    assert_includes tampered_result["errors"], "plan_digest_mismatch"

    missing_limit = JSON.parse(JSON.generate(plan))
    missing_limit["budget_limits"].delete("max_false_positive_target_rate")
    missing_limit = C.stamp_plan(missing_limit)
    missing_result = C.plan_validation(missing_limit, target_ids: ids)
    assert_equal false, missing_result["valid"]
    assert_includes missing_result["errors"], "invalid_max_false_positive_target_rate"

    unlocked = JSON.parse(JSON.generate(plan))
    unlocked["locked_before_evaluation"] = false
    unlocked = C.stamp_plan(unlocked)
    unlocked_result = C.plan_validation(unlocked, target_ids: ids)
    assert_equal false, unlocked_result["valid"]
    assert_includes unlocked_result["errors"], "not_locked_before_evaluation"

    wrong_targets = C.plan_validation(plan, target_ids: %w[t1 t2])
    assert_equal false, wrong_targets["valid"]
    assert_includes wrong_targets["errors"], "target_set_digest_mismatch"

    assert_raises(C::InvalidInput) { C.build_preregistered_plan(target_ids: [], registered_at: "2026-12-20T00:00:00Z") }
  end

  def test_measured_arm_reports_units_unknown_classes_ci_cost_and_verification_fpr
    ids = %w[t1 t2 n1 n2]
    arm = {
      "arm_id" => "ai_only",
      "status" => "measured",
      "cost_usd" => 0.004,
      "median_seconds_per_target" => 5.0,
      "target_results" => [
        row("t1", "defect", "detected", defect_class: "authorization",
            warnings: [{ "classification" => "true_positive" }, { "classification" => "false_positive" }],
            adjudication: valid_adjudication(target_id: "t1", verdict: "exact_root_cause_match")),
        row("t2", "defect", "unknown", defect_class: "calculation"),
        row("n1", "normal", "false_positive", defect_class: "control",
            warnings: [{ "classification" => "false_positive" }],
            adjudication: valid_adjudication(target_id: "n1", verdict: "false_positive")),
        row("n2", "normal", "true_negative", defect_class: "control", warnings: [])
      ]
    }
    report = C.evaluate(arms: [arm], target_ids: ids)
    summary = report["arms"].first

    assert_equal 1, summary.dig("counts", "tp")
    assert_equal 1, summary.dig("counts", "fp")
    assert_equal 0, summary.dig("counts", "fn")
    assert_equal 1, summary.dig("counts", "tn")
    assert_equal 1, summary.dig("counts", "unknown")
    assert_equal 4, summary["target_count"]
    assert_equal 0.5, summary["precision"]
    assert_equal 2, summary["precision_denominator"]
    assert_operator summary.dig("precision_ci95", "lower"), :<, summary["precision"]
    assert_operator summary.dig("precision_ci95", "upper"), :>, summary["precision"]
    assert_equal 1.0, summary["recall_decided"]
    assert_equal 0.5, summary["detection_rate_all_positives"]
    assert_equal 2, summary["detection_rate_all_positives_denominator"]
    assert_equal 0.5, summary["control_fpr_decided"]
    assert_equal 0.75, summary["balanced_accuracy"]
    assert_equal 0.25, summary["unknown_rate"]
    assert_equal 1, summary.dig("unknown_by_class", "calculation", "unknown")
    assert_equal 1.0, summary.dig("unknown_by_class", "calculation", "unknown_rate")
    assert_equal 0, summary.dig("unknown_by_class", "authorization", "unknown")
    assert_equal 0.0, summary.dig("unknown_by_class", "authorization", "unknown_rate")

    assert_equal true, summary.dig("warning_unit", "measured")
    assert_equal 3, summary.dig("warning_unit", "total_warnings")
    assert_equal 1, summary.dig("warning_unit", "warning_counts", "tp")
    assert_equal 2, summary.dig("warning_unit", "warning_counts", "fp")
    assert_equal 2, summary.dig("warning_unit", "max_warnings_on_single_target")
    assert_in_delta 2.0 / 3.0, summary.dig("warning_unit", "warning_false_positive_rate"), 1e-6
    assert_equal 2, summary["flagged_target_count"]
    assert_equal 1, summary.dig("counts", "fp"), "warning-unit FP must not be merged into target-unit FP"

    assert_equal "reported", summary.dig("cost", "status")
    assert_in_delta 0.004, summary.dig("cost", "total_usd"), 1e-12
    assert_in_delta 0.001, summary.dig("cost", "per_target_usd"), 1e-12
    assert_equal 5.0, summary["median_seconds_per_target"]

    positives = summary["verification_adjudicated_positives"]
    assert_equal 2, positives["flagged_positives"]
    assert_equal 1, positives["confirmed_true_positives"]
    assert_equal 1, positives["confirmed_false_positives"]
    assert_equal 0, positives["unreviewed"]
    assert_equal 0, positives["invalid_adjudications"]
    assert_equal 2, positives["denominator"]
    assert_equal 0.5, positives["fpr_among_positives"]
    assert_operator positives.dig("fpr_ci95", "lower"), :<, 0.5
    assert_operator positives.dig("fpr_ci95", "upper"), :>, 0.5
  end

  def test_verification_adjudicated_fpr_fails_closed_on_missing_or_invalid_records
    ids = %w[t1 n1]
    invalid_record = valid_adjudication(target_id: "t1", verdict: "exact_root_cause_match")
    invalid_record.delete("real_environment_reproduction")
    arm = {
      "arm_id" => "ai_plus_verification",
      "status" => "measured",
      "target_results" => [
        row("t1", "defect", "detected", defect_class: "authorization",
            warnings: [{ "classification" => "true_positive" }], adjudication: invalid_record),
        row("n1", "normal", "false_positive", defect_class: "control",
            warnings: [{ "classification" => "false_positive" }])
      ]
    }
    report = C.evaluate(arms: [arm], target_ids: ids)
    positives = report["arms"].first["verification_adjudicated_positives"]
    assert_equal 2, positives["flagged_positives"]
    assert_equal 0, positives["confirmed_true_positives"]
    assert_equal 0, positives["confirmed_false_positives"]
    assert_equal 1, positives["unreviewed"]
    assert_equal 1, positives["invalid_adjudications"]
    assert_equal 0, positives["denominator"]
    assert_nil positives["fpr_among_positives"]
    assert_nil positives.dig("fpr_ci95", "lower")
    assert_nil positives.dig("fpr_ci95", "upper")
  end

  def test_paired_incremental_detections_and_misses_and_supremacy_rule
    ids = %w[t1 t2 n1 n3]
    plan = plan_for(ids)
    arms = synthetic_arms
    report = C.evaluate(arms: arms, preregistered_budget: plan, target_ids: ids)

    assert_equal "measured", report["status"]
    assert_equal true, report["measured"]
    assert_equal [], report["not_run_arms"]

    combined = report.dig("arms_by_id", "ai_plus_verification")
    ai_only = report.dig("arms_by_id", "ai_only")
    assert_equal 2, combined.dig("counts", "tp")
    assert_equal 0, combined.dig("counts", "fp")
    assert_equal 1, ai_only.dig("counts", "tp")
    assert_equal 1, ai_only.dig("counts", "fp")

    vs_ai = find_pair(report, "ai_plus_verification", "ai_only")
    assert_equal "measured", vs_ai["status"]
    combined_side = vs_ai["arm_a"] == "ai_plus_verification" ? vs_ai : {
      "a_incremental_detections" => vs_ai["b_incremental_detections"],
      "a_incremental_misses" => vs_ai["b_incremental_misses"],
      "a_only_tp_target_ids" => vs_ai["b_only_tp_target_ids"],
      "b_only_tp_target_ids" => vs_ai["a_only_tp_target_ids"]
    }
    assert_equal 1, combined_side["a_incremental_detections"]
    assert_equal ["t2"], combined_side["a_only_tp_target_ids"]
    assert_equal 0, combined_side["a_incremental_misses"]
    assert_equal [], combined_side["b_only_tp_target_ids"]

    vs_verify = find_pair(report, "ai_plus_verification", "verification_only")
    combined_side_verify = vs_verify["arm_a"] == "ai_plus_verification" ? vs_verify : {
      "a_incremental_detections" => vs_verify["b_incremental_detections"],
      "a_incremental_misses" => vs_verify["b_incremental_misses"],
      "a_only_tp_target_ids" => vs_verify["b_only_tp_target_ids"]
    }
    assert_equal 1, combined_side_verify["a_incremental_detections"]
    assert_equal ["t2"], combined_side_verify["a_only_tp_target_ids"]
    assert_equal 0, combined_side_verify["a_incremental_misses"]

    supremacy = report["supremacy_assessment"]
    assert_equal true, supremacy["supremacy_claim_allowed"], supremacy["reasons"].inspect
    assert_equal "allowed_by_local_preregistered_rule", supremacy["status"]
    assert_equal true, supremacy["superior_to_both_standalone"]

    no_budget = C.evaluate(arms: arms, preregistered_budget: nil, target_ids: ids)
    assert_equal false, no_budget.dig("supremacy_assessment", "supremacy_claim_allowed")
    assert_includes no_budget.dig("supremacy_assessment", "reasons"), "missing_or_invalid_preregistered_fp_budget"

    incomplete_plan = JSON.parse(JSON.generate(plan))
    incomplete_plan["budget_limits"].delete("max_warnings_per_target")
    incomplete_plan = C.stamp_plan(incomplete_plan)
    incomplete = C.evaluate(arms: arms, preregistered_budget: incomplete_plan, target_ids: ids)
    assert_equal false, incomplete.dig("supremacy_assessment", "supremacy_claim_allowed")
    assert_includes incomplete.dig("preregistered_budget", "validation", "errors"), "invalid_max_warnings_per_target"

    arms_not_run = synthetic_arms.map do |arm|
      arm["arm_id"] == "spec_absent" ? arm.merge("status" => "not_run", "target_results" => []) : arm
    end
    not_run_report = C.evaluate(arms: arms_not_run, preregistered_budget: plan, target_ids: ids)
    assert_equal false, not_run_report.dig("supremacy_assessment", "supremacy_claim_allowed")
    assert_includes not_run_report.dig("supremacy_assessment", "reasons"), "required_arms_not_run:spec_absent"
    assert_equal "not_run", not_run_report.dig("arms_by_id", "spec_absent", "status")
    assert_equal 4, not_run_report.dig("arms_by_id", "spec_absent", "counts", "not_run")

    tied_arms = synthetic_arms.map do |arm|
      next arm unless arm["arm_id"] == "ai_plus_verification"

      arm.merge("target_results" => arm["target_results"].map do |target_row|
        if target_row["target_id"] == "t2"
          row("t2", "defect", "missed", defect_class: "calculation", warnings: [])
        else
          target_row
        end
      end)
    end
    tied = C.evaluate(arms: tied_arms, preregistered_budget: plan, target_ids: ids)
    assert_equal false, tied.dig("supremacy_assessment", "supremacy_claim_allowed")
    assert_includes tied.dig("supremacy_assessment", "reasons"), "combined_does_not_beat_ai_only_on_target_tp"
    assert_includes tied.dig("supremacy_assessment", "reasons"), "combined_does_not_beat_verification_only_on_target_tp"

    over_budget_arms = synthetic_arms.map do |arm|
      next arm unless arm["arm_id"] == "ai_plus_verification"

      arm.merge("target_results" => arm["target_results"].map do |target_row|
        if target_row["target_id"] == "n1"
          row("n1", "normal", "false_positive", defect_class: "control",
              warnings: [{ "classification" => "false_positive" }])
        else
          target_row
        end
      end)
    end
    over_budget = C.evaluate(arms: over_budget_arms, preregistered_budget: plan, target_ids: ids)
    assert_equal false, over_budget.dig("supremacy_assessment", "supremacy_claim_allowed")
    assert_includes over_budget.dig("supremacy_assessment", "reasons"), "combined_exceeds_fp_budget_target_unit"
  end

  def test_cli_scaffold_preregister_and_evaluate_fail_closed
    Dir.mktmpdir("gap47-g33-bench-") do |dir|
      targets_path = File.join(dir, "targets.json")
      File.write(targets_path, JSON.generate([
        { "id" => "t1", "ground_truth" => "defect" },
        { "id" => "t2", "ground_truth" => "normal" }
      ]))

      stdout, stderr, status = cli("scaffold", "--input", targets_path)
      assert_equal 0, status.exitstatus, stderr
      scaffold_report = JSON.parse(stdout)
      assert_equal "not_run", scaffold_report["status"]
      assert_equal 5, scaffold_report["arms"].length
      assert_equal false, scaffold_report.dig("supremacy_assessment", "supremacy_claim_allowed")

      stdout, stderr, status = cli(
        "preregister-plan", "--input", targets_path, "--registered-at", "2026-12-20T00:00:00Z"
      )
      assert_equal 0, status.exitstatus, stderr
      plan = JSON.parse(stdout)
      assert_match(/\A[0-9a-f]{64}\z/, plan["plan_sha256"])

      payload = {
        "target_ids" => %w[t1 t2],
        "arms" => C.arm_scaffold(target_ids: %w[t1 t2]),
        "preregistered_budget" => plan
      }
      eval_input = File.join(dir, "eval.json")
      File.write(eval_input, JSON.generate(payload))
      stdout, stderr, status = cli("evaluate-arms", "--input", eval_input)
      assert_equal 0, status.exitstatus, stderr
      evaluated = JSON.parse(stdout)
      assert_equal "not_run", evaluated["status"]
      assert_equal false, evaluated.dig("supremacy_assessment", "supremacy_claim_allowed")
      assert_equal true, evaluated.dig("preregistered_budget", "validation", "valid")

      bad_input = File.join(dir, "bad.json")
      File.write(bad_input, JSON.generate({ "arms" => "not-an-array-of-objects" }))
      _stdout, stderr, status = cli("evaluate-arms", "--input", bad_input)
      assert_equal 2, status.exitstatus
      assert_includes stderr, "arm"
    end
  end
end
