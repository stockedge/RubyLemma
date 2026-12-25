# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/verification_pipeline"

class VerificationPipelineTest < Minitest::Test
  P = RailsFormal::VerificationPipeline

  def base_spec(overrides = {})
    {
      "specification_id" => "SPEC-DEMO-01",
      "source" => "explicit_business_spec",
      "source_revision" => "rev-001",
      "precondition" => "user is banned",
      "postcondition" => "flash error includes reason without NameError",
      "invariant" => "no unhandled exception",
      "observable_effects" => ["flash.now[:error]", "render :forgot_password"],
      "assumptions" => ["isolated controller harness"],
      "approval_status" => "independently_approved",
      "confidence" => 1.0,
      "provenance" => { "author" => "domain_owner" }
    }.merge(overrides)
  end

  def base_hypothesis(overrides = {})
    {
      "target_code" => "app/controllers/login_controller.rb#reset_password",
      "suspected_root_cause" => "undefined local variable user",
      "violated_specification_id" => "SPEC-DEMO-01",
      "specification_basis" => "explicit_business_spec",
      "initial_state" => { "banned" => true },
      "operation_sequence" => ["POST /reset_password"],
      "input_value" => { "email" => "u@example.com" },
      "expected_result" => { "error" => nil },
      "observed_target" => "exception_class",
      "recommended_method" => "pbt_and_real_rails"
    }.merge(overrides)
  end

  def test_anti_circularity_ai_or_impl_spec_without_approval_cannot_be_confirmed_defect
    ai_spec = base_spec("source" => "ai_hypothesis", "approval_status" => "unapproved")
    res = P.classify_outcome(
      specification: ai_spec,
      hypothesis: base_hypothesis,
      real_runtime_reproduced: true
    )
    assert_equal "ReproducedBehavior", res["outcome"]

    impl_spec = base_spec("source" => "implementation_inferred", "approval_status" => "draft")
    res2 = P.classify_outcome(specification: impl_spec, real_runtime_reproduced: true)
    assert_equal "ReproducedBehavior", res2["outcome"]

    # Once independently approved, reproduced violation qualifies as ConfirmedDefect
    approved = base_spec("source" => "ai_hypothesis", "approval_status" => "independently_approved")
    res3 = P.classify_outcome(specification: approved, hypothesis: base_hypothesis, real_runtime_reproduced: true)
    assert_equal "ConfirmedDefect", res3["outcome"]
  end

  def test_all_seven_verification_outcomes_are_distinctly_classified
    assert_equal "ConfirmedDefect", P.classify_outcome(specification: base_spec, real_runtime_reproduced: true)["outcome"]
    assert_equal "ReproducedBehavior", P.classify_outcome(specification: base_spec("source" => "ai_hypothesis", "approval_status" => "draft"), real_runtime_reproduced: true)["outcome"]
    assert_equal "ModelCounterexample", P.classify_outcome(specification: base_spec, model_counterexample_found: true)["outcome"]
    assert_equal "SuspectedDefect", P.classify_outcome(specification: base_spec, static_or_ai_suspected: true)["outcome"]
    assert_equal "RefutedHypothesis", P.classify_outcome(specification: base_spec, hypothesis: base_hypothesis, refuted: true)["outcome"]
    assert_equal "Unsupported", P.classify_outcome(specification: base_spec, unsupported: true)["outcome"]
    assert_equal "Unknown", P.classify_outcome(specification: base_spec, execution_error_or_timeout: true)["outcome"]
  end

  def test_invalid_hypothesis_schema_rejected_as_unknown
    bad_h = base_hypothesis.reject { |k, _| k == "operation_sequence" }
    res = P.classify_outcome(specification: base_spec, hypothesis: bad_h, real_runtime_reproduced: true)
    assert_equal "Unknown", res["outcome"]
    assert_includes res["reason"], "invalid_hypothesis_schema"
  end

  def test_comparative_arm_metrics_and_wilson_ci
    report = P.compare_arms([
      { "arm_id" => "deepseek_strict_pr234", "tp" => 8, "fp" => 3, "fn" => 87, "tn" => 11, "unknown" => 11, "not_run" => 0, "cost_usd_per_target" => 0.001, "median_seconds_per_target" => 2.1 },
      { "arm_id" => "phase1_spec_pbt_rails", "tp" => 8, "fp" => 0, "fn" => 0, "tn" => 8, "unknown" => 0, "not_run" => 0, "cost_usd_per_target" => 0.0, "median_seconds_per_target" => 4.5 }
    ])

    assert_equal 2, report["arm_count"]
    arm1 = report["arms"][0]
    assert_equal 120, arm1["total_targets"]
    assert_in_delta 0.727273, arm1["precision"], 0.0001
    assert_in_delta 0.214286, arm1["control_fpr_decided"], 0.0001
    assert arm1.dig("precision_ci95", "lower") < arm1["precision"]
    assert arm1.dig("precision_ci95", "upper") > arm1["precision"]

    arm2 = report["arms"][1]
    assert_equal 1.0, arm2["precision"]
    assert_equal 0.0, arm2["control_fpr_decided"]
    assert_equal 1.0, arm2["balanced_accuracy"]
  end
end
