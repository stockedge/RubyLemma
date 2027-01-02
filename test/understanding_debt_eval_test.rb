# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/understanding_debt_eval"

class UnderstandingDebtEvalTest < Minitest::Test
  REPO_ROOT = File.expand_path("..", __dir__)
  E = RailsFormal::UnderstandingDebtEval

  def test_end_to_end_demo_covers_allow_refuse_diff_underspecified_and_invalidation
    demo = E.run_end_to_end_demo(repo_root: REPO_ROOT)
    assert_equal false, demo["source_opened_for_spec_only_answers"]

    steps = demo.fetch("steps")
    assert_equal "answerable_from_spec", steps.dig("q1_guaranteed_approval_50000", "status")
    assert_equal true, steps.dig("q1_guaranteed_approval_50000", "answer")

    assert_equal "unsupported", steps.dig("q2_out_of_scope_notification_refused", "status")
    assert_nil steps.dig("q2_out_of_scope_notification_refused", "answer")

    assert_equal({ "base" => true, "head" => false, "changed" => true }, steps.dig("q3_pr_diff_at_100000", "answer"))

    assert_equal "underspecified", steps.dig("q4_underspecified_discount_101_10", "status")
    assert_includes steps.dig("q4_underspecified_discount_101_10", "clarification_prompt_ja"), "90円と91円"

    assert_equal "evidence_stale", steps.dig("q5_after_impl_mutation_stale", "status")
    assert_equal "impl_violates_approved_spec", steps["q5_reverification_diagnosis"]
    assert_equal 100_000, steps["q5_reverification_counterexample_input"]
  end

  def test_modified_rule_cannot_refresh_its_own_recorded_digest
    Dir.mktmpdir do |dir|
      path = File.join(dir, "amount_approval_rule.rb")
      original = File.binread(File.join(REPO_ROOT, "test/fixtures/rspec_expectation_extractor/amount_approval_rule.rb"))
      changed = original.sub("<= MAX_AUTO_APPROVAL_YEN", "< MAX_AUTO_APPROVAL_YEN")
      refute_equal original, changed
      File.binwrite(path, changed)
      report = E.evaluate_50_questions(rule_path: path)
      arm = report.fetch("arms").find { |a| a["arm_id"] == "guaranteed_spec_only_source_blocked" }
      # The stale source invalidates 25 current-rule and five change-impact answers.
      assert_equal 30, arm.fetch("unnecessary_abstentions")
      assert_equal 0, arm.fetch("correct_answered")
      assert_equal 0, arm.fetch("wrong_asserted")
      refute_equal report.dig("freshness", "recorded", "source_sha256"),
                   report.dig("freshness", "current", "source_sha256")
    end
  end

  def test_50_question_understanding_debt_eval_beats_baselines_and_reports_unexecuted_human_arm
    report = E.evaluate_50_questions
    assert_equal 50, report["total_questions"]
    assert_equal "not_run", report.dig("unexecuted_arms", "human_participants", "status")
    assert_equal 0, report.dig("unexecuted_arms", "human_participants", "participant_count")

    arms = report.fetch("arms").to_h { |a| [a["arm_id"], a] }
    spec_only = arms.fetch("guaranteed_spec_only_source_blocked")
    spec_ref = arms.fetch("guaranteed_spec_plus_minimal_ref")
    always_true = arms.fetch("always_true_baseline")
    table_only = arms.fetch("table_lookup_baseline")

    assert_equal 0, spec_only["impl_lines_read"]
    assert_equal 0.0, spec_only["asserted_error_rate"]
    assert_equal 1.0, spec_only["overall_accuracy_with_appropriate_abstention"]
    assert_equal false, spec_only["all_abstained_rejected"]

    assert_equal 0.0, spec_ref["asserted_error_rate"]
    assert_equal 1.0, spec_ref["overall_accuracy_with_appropriate_abstention"]
    assert_operator always_true["asserted_error_rate"], :>, 0.4
    assert_operator spec_only["overall_accuracy_with_appropriate_abstention"], :>, table_only["overall_accuracy_with_appropriate_abstention"]

    # G4 required separate fields: 30 correct + 20 appropriate abstentions => effective 30/50 = 0.60.
    assert_equal 30, spec_only["correct_answered"]
    assert_equal 0, spec_only["wrong_asserted"]
    assert_equal 20, spec_only["appropriate_abstentions"]
    assert_equal 0, spec_only["unnecessary_abstentions"]
    assert_equal 0.6, spec_only["effective_accuracy"]
    assert_equal 0.6, spec_only["answerable_rate"]
    assert_equal 1.0, spec_only["judgment_appropriateness"]
    assert_equal 1.0, spec_ref["judgment_appropriateness"]
    assert_equal 0.8, spec_ref["effective_accuracy"]
    assert_equal 0.8, spec_ref["answerable_rate"]
    assert_equal 25, table_only["unnecessary_abstentions"]
    assert_equal 0.1, table_only["effective_accuracy"]

    comparison = report.fetch("impl_line_reference_comparison_deterministic_model")
    assert_equal "modeled_synthetic_estimate_not_measured", comparison["label"]
    assert_equal false, comparison["measured"]
    assert_equal false, comparison["measured_line_reduction"]
    assert_equal "modeled_estimate_only_not_measured", comparison["reduction_percent_status"]
    assert_includes comparison["note"], "NOT an observed or measured"
    assert_equal 94.0, comparison["reduction_percent"]
    assert_equal 100.0, comparison["spec_only_reduction_percent"]

    g4 = report.fetch("g4_measurement_status")
    assert_equal 0, g4["external_unseen_rails_apps_evaluated"]
    assert_equal 3, g4["external_unseen_rails_apps_target"]
    assert_equal "not_run", g4["external_evaluation"]
    assert_equal "not_measured", g4["measured_line_reduction"]
  end

  def test_safe_ratio_and_line_reduction_handle_zero_denominator
    assert_nil E.safe_ratio(5, 0)
    assert_nil E.safe_ratio(0, 0)
    assert_nil E.safe_ratio(nil, nil)
    assert_equal 0.5, E.safe_ratio(1, 2)
    assert_nil E.line_reduction_percent(0, 0)
    assert_nil E.line_reduction_percent(0, 5)
    assert_equal 94.0, E.line_reduction_percent(2000, 120)
    assert_equal 100.0, E.line_reduction_percent(2000, 0)
  end
end
