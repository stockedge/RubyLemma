# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require_relative "../lib/rails_formal/gap_37_model_check_soundness"

# Issue #37 (GAP.37.1 / GAP.37.2): reduction soundness and negative controls,
# spurious vs real counterexample separation, trace minimization / neutral oracle
# binding, and weak/strong fairness liveness with unfair-schedule separation.
class Gap37ModelCheckSoundnessTest < Minitest::Test
  V = RailsFormal::Gap37ModelCheckSoundness
  ROOT = File.expand_path("..", __dir__)
  CLI = File.join(ROOT, "tools", "gap_37_model_check_soundness.rb")

  def self.verify_result
    @verify_result ||= V.verify(seed: 37)
  end

  def self.soundness_result
    verify_result.fetch("soundness_suite")
  end

  def self.counterexample_result
    verify_result.fetch("counterexample_suite")
  end

  def self.fairness_result
    verify_result.fetch("fairness_suite")
  end

  def test_gap_37_1_sound_reductions_preserve_violations_and_full_reachable_set
    suite = self.class.soundness_result
    assert_equal "verified", suite.fetch("status"), suite.inspect
    assert_equal 37, suite.fetch("issue_id")
    assert_equal "GAP.37.1", suite.fetch("criterion_id")

    full = suite.fetch("full_exploration")
    assert_equal "exhaustive_complete", full.fetch("status")
    assert_equal true, full.fetch("exhausted")
    assert_equal false, full.fetch("truncated")
    assert_equal true, full.fetch("violation_found")
    assert_operator full.dig("counts", "states"), :>, 1
    assert_operator full.dig("counts", "transitions"), :>, 1
    assert_operator full.dig("counts", "branches"), :>, 1
    assert_equal 1, full.fetch("initial_state_count")

    symmetry = suite.fetch("symmetry_reduction")
    assert_equal "sound", symmetry.fetch("status"), symmetry.inspect
    assert_equal true, symmetry.fetch("accepted")
    assert_equal true, symmetry.fetch("property_symmetric")
    assert_equal true, symmetry.fetch("violations_preserved")
    assert_equal true, symmetry.fetch("normalized_reachable_preserved")
    assert_operator symmetry.dig("reduced", "reachable_state_count"), :<,
                    symmetry.dig("full", "reachable_state_count")
    refute_nil symmetry.fetch("reduced_violation_trace")

    partial_order = suite.fetch("partial_order_reduction")
    assert_equal "sound", partial_order.fetch("status"), partial_order.inspect
    assert_equal true, partial_order.fetch("accepted")
    assert_equal true, partial_order.fetch("independence_valid")
    assert_equal true, partial_order.fetch("violations_preserved")
    assert_equal true, partial_order.fetch("state_count_reduced")

    boundary_complete = suite.fetch("boundary_complete_positive")
    assert_equal "sound", boundary_complete.fetch("status"), boundary_complete.inspect
    assert_equal true, boundary_complete.fetch("accepted")
    assert_equal true, boundary_complete.fetch("all_state_guarantee_supported")
    assert_equal false, boundary_complete.dig("bounded", "truncated")
    assert_equal true, boundary_complete.dig("bounded", "violation_found")

    assert_equal true, suite.dig("checks", "full_exploration_reaches_violation")
    assert_equal true, suite.dig("checks", "symmetry_reduction_sound")
    assert_equal true, suite.dig("checks", "partial_order_reduction_sound")
    assert_equal true, suite.dig("checks", "boundary_complete_exploration_sound")
  end

  def test_gap_37_1_unsound_reductions_are_rejected_and_missed_violations_detected
    suite = self.class.soundness_result
    assert_equal true, suite.dig("checks", "symmetry_unsound_asymmetric_property_rejected")
    assert_equal true, suite.dig("checks", "partial_order_non_commutative_rejected")
    assert_equal true, suite.dig("checks", "boundary_truncation_missed_violation_rejected")

    symmetry_negative = suite.fetch("symmetry_unsound_negative")
    assert_equal "unsound_rejected", symmetry_negative.fetch("status")
    assert_equal false, symmetry_negative.fetch("accepted")
    assert_equal false, symmetry_negative.fetch("property_symmetric")
    assert_includes symmetry_negative.fetch("reasons"), "property_not_symmetric"
    assert_equal false, symmetry_negative.fetch("violations_preserved")
    assert_equal true, symmetry_negative.dig("full", "violation_found")
    assert_equal false, symmetry_negative.dig("reduced", "violation_found")
    refute_nil symmetry_negative.fetch("full_violation_trace")
    assert_nil symmetry_negative.fetch("reduced_violation_trace")

    partial_order_negative = suite.fetch("partial_order_unsound_negative")
    assert_equal "unsound_rejected", partial_order_negative.fetch("status")
    assert_equal false, partial_order_negative.fetch("accepted")
    assert_equal false, partial_order_negative.fetch("independence_valid")
    assert_includes partial_order_negative.fetch("reasons"), "non_commutative_independence"
    refute_empty partial_order_negative.fetch("independence_issues")
    non_commutative = partial_order_negative.fetch("independence_issues").select do |entry|
      entry.fetch("reason") == "non_commutative_independence"
    end
    refute_empty non_commutative

    boundary_negative = suite.fetch("boundary_truncation_negative")
    assert_equal "unsound_rejected", boundary_negative.fetch("status")
    assert_equal false, boundary_negative.fetch("accepted")
    assert_equal 1, boundary_negative.fetch("max_depth")
    assert_equal true, boundary_negative.dig("bounded", "truncated")
    assert_equal "bounded_incomplete", boundary_negative.dig("bounded", "status")
    assert_equal false, boundary_negative.dig("bounded", "violation_found")
    assert_nil boundary_negative.dig("bounded", "violation_trace")
    assert_includes boundary_negative.fetch("reasons"), "truncated_exploration"
    assert_includes boundary_negative.fetch("reasons"), "violation_missed_by_truncation"
    assert_includes boundary_negative.fetch("reasons"), "unexplored_frontier"
    assert_includes boundary_negative.fetch("reasons"), "claimed_complete_without_exhaustion"
    assert_equal false, boundary_negative.fetch("violations_preserved")
    assert_equal false, boundary_negative.fetch("all_state_guarantee_supported")
  end

  def test_gap_37_2_spurious_real_and_undetermined_counterexamples_and_minimization
    suite = self.class.counterexample_result
    assert_equal "verified", suite.fetch("status"), suite.inspect
    assert_equal "GAP.37.2", suite.fetch("criterion_id")

    spurious = suite.fetch("spurious_counterexample")
    assert_equal "spurious_counterexample", spurious.fetch("classification")
    assert_equal true, spurious.fetch("spurious_counterexample")
    assert_equal false, spurious.fetch("real_counterexample")
    assert_equal false, spurious.fetch("undetermined")
    assert_equal "action_not_enabled", spurious.fetch("reason")
    assert_equal "blocked", spurious.dig("replay", "status")
    assert_equal 1, spurious.dig("replay", "failed_index")
    refute_nil suite.fetch("abstract_violation_trace")

    real = suite.fetch("real_counterexample")
    assert_equal "real_counterexample", real.fetch("classification")
    assert_equal true, real.fetch("real_counterexample")
    assert_equal false, real.fetch("spurious_counterexample")
    assert_equal false, real.fetch("undetermined")
    assert_equal "complete", real.dig("replay", "status")
    assert_equal true, real.dig("replay", "violated")
    assert_equal "approved", real.dig("replay", "final_state", "a")
    assert_equal "approved", real.dig("replay", "final_state", "b")

    undetermined = suite.fetch("undetermined")
    assert_equal "undetermined", undetermined.fetch("classification")
    assert_equal true, undetermined.fetch("undetermined")
    assert_equal false, undetermined.fetch("real_counterexample")
    assert_equal false, undetermined.fetch("spurious_counterexample")
    assert_equal "model_exception", undetermined.fetch("reason")

    minimization = suite.fetch("minimization")
    assert_equal ["noop", "approve_a", "noop", "approve_b"], minimization.fetch("original_actions")
    assert_equal ["approve_a", "approve_b"], minimization.fetch("minimized_actions")
    assert_equal "real_counterexample", minimization.fetch("revalidated_classification")
    assert_equal true, minimization.fetch("revalidated_real_counterexample")
    assert_equal 2, minimization.fetch("removed_count")
    refute_empty minimization.fetch("steps")

    oracle = suite.fetch("oracle_registration")
    assert_equal true, oracle.dig("verified", "verified")
    assert_equal "registered_oracle_verified", oracle.dig("verified", "status")
    assert_match(/\A[0-9a-f]{64}\z/, oracle.dig("descriptor", "digest"))
    assert_equal false, oracle.dig("changed_oracle_negative", "verified")
    assert_includes oracle.dig("changed_oracle_negative", "reasons"), "target_code_changed"
    assert_equal true, suite.dig("checks", "spurious_counterexample_detected")
    assert_equal true, suite.dig("checks", "real_counterexample_detected")
    assert_equal true, suite.dig("checks", "undetermined_separated")
    assert_equal true, suite.dig("checks", "minimization_preserves_real_violation")
    assert_equal true, suite.dig("checks", "oracle_changed_rejected")
  end

  def test_gap_37_2_weak_strong_fairness_liveness_and_unfair_schedule_separation
    suite = self.class.fairness_result
    assert_equal "verified", suite.fetch("status"), suite.inspect
    assert_equal "GAP.37.2", suite.fetch("criterion_id")
    assert_equal true, suite.dig("checks", "continuous_no_fairness_starvation_detected")
    assert_equal true, suite.dig("checks", "continuous_weak_fairness_rejects_unfair_schedule")
    assert_equal true, suite.dig("checks", "continuous_strong_fairness_rejects_unfair_schedule")
    assert_equal true, suite.dig("checks", "intermittent_no_fairness_starvation_detected")
    assert_equal true, suite.dig("checks", "intermittent_weak_fairness_has_starvation")
    assert_equal true, suite.dig("checks", "intermittent_strong_fairness_rejects_unfair_schedule")

    continuous_none = suite.dig("models", "continuous", "no_fairness")
    assert_equal "starvation_counterexample", continuous_none.fetch("status")
    assert_equal "starvation_counterexample", continuous_none.fetch("classification")
    refute_nil continuous_none.fetch("counterexample")

    continuous_weak = suite.dig("models", "continuous", "weak_fairness")
    assert_equal "unfair_schedule_only", continuous_weak.fetch("status")
    assert_equal "unfair_schedule", continuous_weak.fetch("classification")
    assert_nil continuous_weak.fetch("counterexample")
    refute_empty continuous_weak.fetch("unfair_schedules")
    unfair_weak = continuous_weak.fetch("unfair_schedules").first
    assert_equal "unfair_schedule", unfair_weak.fetch("classification")
    assert_includes unfair_weak.fetch("violation_reason"), "weak_fairness_violation:serve"
    assert_equal false, unfair_weak.fetch("weakly_fair")

    continuous_strong = suite.dig("models", "continuous", "strong_fairness")
    assert_equal "unfair_schedule_only", continuous_strong.fetch("status")
    assert_nil continuous_strong.fetch("counterexample")
    assert_includes continuous_strong.fetch("unfair_schedules").first.fetch("violation_reason"),
                    "strong_fairness_violation:serve"

    intermittent_weak = suite.dig("models", "intermittent", "weak_fairness")
    assert_equal "starvation_counterexample", intermittent_weak.fetch("status")
    assert_equal true, intermittent_weak.fetch("fairness_satisfied_counterexample_found")
    refute_nil intermittent_weak.fetch("counterexample")
    assert_equal true, intermittent_weak.dig("counterexample", "weakly_fair")
    assert_equal false, intermittent_weak.dig("counterexample", "strongly_fair")
    assert_includes intermittent_weak.dig("counterexample", "strong_fairness_violations"), "serve"

    intermittent_strong = suite.dig("models", "intermittent", "strong_fairness")
    assert_equal "unfair_schedule_only", intermittent_strong.fetch("status")
    assert_nil intermittent_strong.fetch("counterexample")
    refute_empty intermittent_strong.fetch("unfair_schedules")
    assert_includes intermittent_strong.fetch("unfair_schedules").first.fetch("violation_reason"),
                    "strong_fairness_violation:serve"
  end

  def test_cli_help_validation_modes_and_verify
    stdout, stderr, status = Open3.capture3(RbConfig.ruby, CLI, "--help", chdir: ROOT)
    assert_equal 0, status.exitstatus, stderr
    assert_includes stdout, "soundness"
    assert_includes stdout, "counterexample"
    assert_includes stdout, "fairness"
    assert_includes stdout, "explore"
    assert_includes stdout, "liveness"
    assert_includes stdout, "verify"

    _out, err, invalid_status = Open3.capture3(RbConfig.ruby, CLI, "unknown-mode", chdir: ROOT)
    assert_equal 2, invalid_status.exitstatus
    assert_includes err, "unknown mode"

    _out, err, invalid_depth = Open3.capture3(
      RbConfig.ruby, CLI, "explore", "--max-depth", "0", chdir: ROOT
    )
    assert_equal 2, invalid_depth.exitstatus
    assert_includes err, "positive integer"

    _out, err, invalid_fairness = Open3.capture3(
      RbConfig.ruby, CLI, "liveness", "--fairness", "bogus", chdir: ROOT
    )
    assert_equal 2, invalid_fairness.exitstatus
    assert_includes err, "unknown fairness mode"

    verify_out, verify_err, verify_status = Open3.capture3(
      RbConfig.ruby, CLI, "verify", "--seed", "37", chdir: ROOT
    )
    assert_equal 0, verify_status.exitstatus, verify_err
    verify_report = JSON.parse(verify_out)
    assert_equal "verified", verify_report.fetch("status")
    assert_equal 37, verify_report.fetch("issue_id")
    assert_equal V::WORK_IDS.sort, verify_report.fetch("work_ids").sort
    assert_equal true, verify_report.dig("checks", "soundness")
    assert_equal true, verify_report.dig("checks", "counterexample")
    assert_equal true, verify_report.dig("checks", "fairness")

    bounded_out, bounded_err, bounded_status = Open3.capture3(
      RbConfig.ruby, CLI, "explore", "--model", "double_approval", "--max-depth", "1", chdir: ROOT
    )
    assert_equal 0, bounded_status.exitstatus, bounded_err
    bounded_report = JSON.parse(bounded_out)
    assert_equal "bounded_incomplete", bounded_report.fetch("status")
    assert_equal true, bounded_report.fetch("truncated")
    assert_equal false, bounded_report.fetch("violation_found")
    assert_nil bounded_report.fetch("violation_trace")

    liveness_out, liveness_err, liveness_status = Open3.capture3(
      RbConfig.ruby, CLI, "liveness", "--model", "intermittent_starvation",
      "--fairness", "strong", chdir: ROOT
    )
    assert_equal 0, liveness_status.exitstatus, liveness_err
    liveness_report = JSON.parse(liveness_out)
    assert_equal "unfair_schedule_only", liveness_report.fetch("status")
    assert_nil liveness_report.fetch("counterexample")
  end

  def test_evidence_json_supports_not_run_and_executed_commands
    evidence_path = File.join(ROOT, "rails_formal", "evidence", "gap_37_evidence.json")
    evidence = JSON.parse(File.read(evidence_path, encoding: "utf-8"))
    assert_equal V::EVIDENCE_KIND, evidence.fetch("kind")
    assert_equal 37, evidence.fetch("issue_id")
    assert_equal V::WORK_IDS.sort, evidence.fetch("work_ids").sort
    assert_includes %w[implemented_not_run verified], evidence.fetch("status")
    V::WORK_IDS.each do |work_id|
      entry = evidence.dig("criteria", work_id)
      refute_nil entry, "missing criterion #{work_id}"
      assert_equal work_id, entry.fetch("work_id")
      refute_empty entry.fetch("implemented")
      assert_includes %w[implemented_not_run verified], entry.fetch("status")
      assert_includes %w[not_run passed], entry.fetch("verification")
    end

    commands = evidence.fetch("commands")
    refute_empty commands
    commands.each do |entry|
      assert_includes %w[not_run passed failed skipped], entry.fetch("status")
      assert_includes %w[not_run passed], entry.fetch("verification_state") if entry.key?("verification_state")
      if entry.fetch("status") == "not_run"
        assert_nil entry["exit_code"], entry.inspect
        assert_equal false, entry["executed"], entry.inspect if entry.key?("executed")
      else
        refute_nil entry["exit_code"], entry.inspect
        assert_equal 0, entry["exit_code"], entry.inspect if entry.fetch("status") == "passed"
      end
    end

    test_counts = evidence.fetch("test_counts")
    assert_includes %w[not_run executed], test_counts.fetch("status")
    if test_counts.fetch("status") == "not_run"
      assert_nil test_counts["failures"]
      assert_nil test_counts["assertions"]
    else
      assert_equal 0, test_counts.fetch("failures")
      assert_operator test_counts.fetch("assertions"), :>, 0
    end
  end
end
