# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/axon05_verification_comparison"
require_relative "../lib/rails_formal/axon05_economics"

class Axon05Test < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  VC = RailsFormal::Axon05VerificationComparison
  EC = RailsFormal::Axon05Economics

  COMPARISON_FIXTURE = File.join(ROOT, "test/fixtures/axon05/neutral_method_comparison/raw.json")
  ECONOMICS_FIXTURE = File.join(ROOT, "test/fixtures/axon05/neutral_cost_benefit/raw.json")
  EVIDENCE_PATH = File.join(ROOT, "rails_formal/evidence/axon_05_g1.json")
  HASH_PATTERN = /\A[0-9a-f]{64}\z/

  def comparison_raw
    JSON.parse(File.read(COMPARISON_FIXTURE, encoding: "utf-8"))
  end

  def economics_raw
    JSON.parse(File.read(ECONOMICS_FIXTURE, encoding: "utf-8"))
  end

  def deep_copy(value)
    JSON.parse(JSON.generate(value))
  end

  def test_c1_sequential_addition_standalone_leave_one_out_and_order_dependence
    report = VC.compare(comparison_raw)
    assert_equal VC::REPORT_KIND, report.fetch("kind")
    assert_equal "reference_fixture", report.fetch("status")
    assert_equal VC::REQUIRED_METHODS, report.fetch("method_order")
    assert_equal "rspec", report.fetch("baseline")
    assert_equal "quint", report.dig("reused_components", "method_adapter_map", "quint")
    assert_includes report.dig("reused_components", "issue_38_mutation_runner_adapters"), "pbt_json"
    assert_equal RailsFormal::EvaluationMatrix::ARTIFACT_KIND,
                 report.dig("reused_components", "issue_38_evaluation_matrix_artifact_kind")
    assert_equal [209, 210], report.fetch("seeds")
    assert_equal 2, report.fetch("repetitions")
    assert_equal "172791849b604a178c9e4a368dfab46976028bab", report.fetch("commit")
    assert_equal "neutral-approval", report.dig("input", "id")
    assert_equal 120, report.dig("budget", "wall_seconds")

    steps = report.fetch("sequential_addition")
    assert_equal VC::REQUIRED_METHODS, steps.map { |step| step.fetch("method") }
    assert_equal [1, 2, 1, 0, 0, 1], steps.map { |step| step.fetch("added_unique_count") }
    assert_equal [1, 3, 4, 4, 4, 5], steps.map { |step| step.fetch("cumulative_detected_count") }
    assert_equal [0, 1, 3, 3, 3, 3], steps.map { |step| step.fetch("duplicate_count") }
    assert_equal %w[mutant-appr-m1-blocked-inversion],
                 steps.first.fetch("added_unique_ids")
    assert_equal %w[real-osem-registration-limit-toctou mutant-appr-m2-self-approval],
                 steps[1].fetch("added_unique_ids")

    quint_step = steps.find { |step| step["method"] == "quint" }
    assert_equal 0, quint_step.fetch("added_unique_count")
    assert_equal 3, quint_step.fetch("duplicate_count")
    assert_equal 1, quint_step.fetch("not_applicable_count")
    refute_includes quint_step.fetch("added_unique_ids"), "mutant-appr-m4-proof-only"

    order = report.fetch("order_dependence")
    assert_equal true, order.fetch("depends_on_order")
    assert_includes order.fetch("order_sensitive_methods"), "quint"
    assert_includes order.fetch("order_sensitive_methods"), "proof_carrying_checker"
    assert_equal 3, order.dig("early_position_comparison", "quint", "delta")
    assert_equal 2, order.dig("early_position_comparison", "proof_carrying_checker", "delta")
    assert_equal ["mutant-appr-m4-proof-only"],
                 order.dig("standalone_unique", "proof_carrying_checker", "ids")
    assert_equal 0, order.dig("standalone_unique_counts", "quint")
    assert_equal 1, order.dig("standalone_unique_counts", "proof_carrying_checker")

    leave_one_out = report.fetch("leave_one_out")
    assert_equal 1, leave_one_out.dig("proof_carrying_checker", "lost_count")
    assert_equal ["mutant-appr-m4-proof-only"], leave_one_out.dig("proof_carrying_checker", "lost_ids")
    assert_equal 0, leave_one_out.dig("quint", "lost_count")
    assert_equal 5, leave_one_out.fetch("full_detected_count")
  end

  def test_c2_cohort_separation_denominators_and_non_success_statuses
    report = VC.compare(comparison_raw)
    denominators = report.fetch("denominators")
    assert_equal 1, denominators.dig("published_real_defect", "defect_denominator")
    assert_equal 4, denominators.dig("artificial_mutant", "defect_denominator")
    assert_equal 5, denominators.dig("artificial_mutant", "record_count")
    assert_equal 1, denominators.dig("artificial_mutant", "clean_control_count")

    rspec_real = report.dig("standalone", "rspec", "published_real_defect")
    assert_equal 1, rspec_real.fetch("defect_denominator")
    assert_equal 0, rspec_real.fetch("detected")
    assert_equal 1, rspec_real.fetch("missed")
    assert_equal 0, rspec_real.fetch("detection_rate")

    pbt_artificial = report.dig("standalone", "pbt", "artificial_mutant")
    assert_equal 4, pbt_artificial.fetch("defect_denominator")
    assert_equal 2, pbt_artificial.fetch("detected")
    assert_equal 0, pbt_artificial.fetch("unique_detections")
    assert_equal 2, pbt_artificial.fetch("duplicate_detections")
    assert_equal 1, pbt_artificial.fetch("missed")
    assert_equal 1, pbt_artificial.fetch("false_positives")
    assert_equal 1, pbt_artificial.fetch("unverifiable")
    assert_equal 0, pbt_artificial.fetch("not_applicable")
    assert_equal 0, pbt_artificial.fetch("not_run")
    assert_in_delta 0.5, pbt_artificial.fetch("detection_rate"), 1e-12
    assert_equal 4, pbt_artificial.fetch("detection_rate_denominator")

    quint_artificial = report.dig("standalone", "quint", "artificial_mutant")
    assert_equal 2, quint_artificial.fetch("detected")
    assert_equal 1, quint_artificial.fetch("missed")
    assert_equal 1, quint_artificial.fetch("not_applicable")
    assert_equal 0, quint_artificial.fetch("not_run")
    assert_in_delta 0.5, quint_artificial.fetch("detection_rate"), 1e-12
    assert_includes quint_artificial.fetch("not_success_statuses"), "not_applicable"
    assert_includes quint_artificial.fetch("not_success_statuses"), "not_run"

    proof_artificial = report.dig("standalone", "proof_carrying_checker", "artificial_mutant")
    assert_equal 3, proof_artificial.fetch("detected")
    assert_equal 1, proof_artificial.fetch("unique_detections")
    assert_equal 2, proof_artificial.fetch("duplicate_detections")
    assert_equal ["mutant-appr-m4-proof-only"], proof_artificial.fetch("unique_detection_ids")
    assert_in_delta 0.75, proof_artificial.fetch("detection_rate"), 1e-12

    sequential_m4 = report.fetch("sequential_addition").find { |step| step["method"] == "lean" }
    assert_equal 1, sequential_m4.fetch("not_run_count")
    refute_includes sequential_m4.fetch("cumulative_detected_ids"), "mutant-appr-m4-proof-only"
    assert_equal false, report.dig("claims", "not_applicable_or_not_run_counted_as_success")
  end

  def test_c3_time_llm_cost_manual_repair_unmeasured_zero_seed_environment
    report = VC.compare(comparison_raw)
    assert_equal 209, report.fetch("seed")
    assert_equal [209, 210], report.fetch("seeds")
    assert_equal 2, report.fetch("repetitions")
    assert_equal "not_run", report.dig("environment", "execution_status")
    assert_equal "2026-12-15", report.dig("pricing", "price_date")

    rspec_elapsed = report.dig("measurements", "rspec", "elapsed_ms")
    assert_equal "measured", rspec_elapsed.fetch("status")
    assert_equal 346, rspec_elapsed.fetch("total")
    assert_equal 12, rspec_elapsed.fetch("measured_count")
    assert_equal 0, rspec_elapsed.fetch("unmeasured_count")
    assert_operator rspec_elapsed.fetch("variance"), :>, 0
    assert_operator rspec_elapsed.fetch("stddev"), :>, 0
    assert_equal 24, rspec_elapsed.fetch("min")
    assert_equal 34, rspec_elapsed.fetch("max")
    assert_in_delta 346.0 / 12, rspec_elapsed.fetch("mean"), 1e-9

    pbt_elapsed = report.dig("measurements", "pbt", "elapsed_ms")
    assert_equal "measured", pbt_elapsed.fetch("status")
    assert_equal 1025, pbt_elapsed.fetch("total")
    assert_operator pbt_elapsed.fetch("sample_variance"), :>, 0

    rspec_llm = report.dig("measurements", "rspec", "llm")
    assert_equal "unmeasured", rspec_llm.dig("cost_usd", "status")
    assert_nil rspec_llm.dig("cost_usd", "total")
    assert_equal "unmeasured", rspec_llm.dig("input_tokens", "status")
    assert_nil rspec_llm.dig("input_tokens", "total")

    pbt_llm = report.dig("measurements", "pbt", "llm")
    assert_equal "measured", pbt_llm.dig("input_tokens", "status")
    assert_equal 7200, pbt_llm.dig("input_tokens", "total")
    assert_equal 1800, pbt_llm.dig("output_tokens", "total")
    assert_equal "measured", pbt_llm.dig("cost_usd", "status")
    assert_in_delta 0.00666, pbt_llm.dig("cost_usd", "total"), 1e-9

    proof_llm = report.dig("measurements", "proof_carrying_checker", "llm")
    assert_equal "measured", proof_llm.dig("cost_usd", "status")
    assert_equal 0, proof_llm.dig("cost_usd", "total")
    refute_nil proof_llm.dig("cost_usd", "total")
    assert_equal "unmeasured", report.dig("measurements", "proof_carrying_checker", "manual_minutes", "status")
    assert_nil report.dig("measurements", "proof_carrying_checker", "manual_minutes", "total")

    assert_equal "measured", report.dig("measurements", "rspec", "manual_minutes", "status")
    assert_equal 0, report.dig("measurements", "rspec", "manual_minutes", "total")

    lean_elapsed = report.dig("measurements", "lean", "elapsed_ms")
    assert_equal "partial_unmeasured", lean_elapsed.fetch("status")
    assert_nil lean_elapsed.fetch("total")
    assert_equal 5, lean_elapsed.fetch("measured_count")
    assert_equal 1, lean_elapsed.fetch("unmeasured_count")
    assert_equal "partial_unmeasured",
                 report.dig("measurements", "lean", "proof_repair_minutes_after_spec_change", "status")
    assert_nil report.dig("measurements", "lean", "proof_repair_minutes_after_spec_change", "total")
    assert_equal true, report.dig("claims", "unmeasured_distinct_from_zero")
  end

  def test_c4_markdown_and_json_preserve_zero_effect_cost_increase_without_general_claim
    report = VC.compare(comparison_raw)
    assert_equal false, report.dig("claims", "general_defect_free_guarantee")
    assert_equal true, report.dig("claims", "zero_additional_effect_preserved")
    assert_equal true, report.dig("claims", "cost_increase_preserved")

    quint = report.fetch("sequential_addition").find { |step| step["method"] == "quint" }
    assert_equal 0, quint.fetch("added_unique_count")
    assert_equal "measured", quint.dig("measurements", "elapsed_ms", "status")
    assert_operator quint.dig("measurements", "elapsed_ms", "total"), :>, 0
    assert_equal 0, quint.dig("measurements", "manual_minutes", "total")

    proof = report.fetch("sequential_addition").find { |step| step["method"] == "proof_carrying_checker" }
    assert_equal 1, proof.fetch("added_unique_count")
    assert_operator proof.dig("measurements", "elapsed_ms", "total"), :>, 0
    assert_equal "unmeasured", proof.dig("measurements", "manual_minutes", "status")

    markdown = VC.render_markdown(report)
    assert_includes markdown, "# AXON-05 verification method comparison"
    assert_includes markdown, "Sequential addition"
    assert_includes markdown, "| 3 | quint | 0 |"
    assert_includes markdown, "unmeasured"
    assert_includes markdown, "Additional effects of zero and cost increases are shown as measured"
    assert_includes markdown, "一般的な無欠陥保証"
    assert_includes markdown, "leave_one_out"
    assert_includes markdown, "published_real_defect"
    assert_includes markdown, "artificial_mutant"
  end

  def test_negative_raw_rejects_mixed_commit_clean_detected_and_invalid_measurements
    raw = comparison_raw
    raw["records"][0]["commit"] = "f" * 40
    assert_raises(VC::InvalidComparison) { VC.compare(raw) }

    raw = comparison_raw
    raw["records"].last["methods"]["pbt"]["status"] = "detected"
    assert_raises(VC::InvalidComparison) { VC.compare(raw) }

    raw = comparison_raw
    raw["records"][0]["methods"].delete("lean")
    assert_raises(VC::InvalidComparison) { VC.compare(raw) }

    raw = comparison_raw
    raw["records"][0]["methods"]["rspec"]["status"] = "success"
    assert_raises(VC::InvalidComparison) { VC.compare(raw) }

    raw = comparison_raw
    raw["records"][0]["methods"]["rspec"]["elapsed_ms"] = [30]
    assert_raises(VC::InvalidComparison) { VC.compare(raw) }

    raw = comparison_raw
    raw["records"][0]["methods"]["rspec"]["elapsed_ms"] = [30, -1]
    assert_raises(VC::InvalidComparison) { VC.compare(raw) }

    raw = comparison_raw
    raw["records"][0]["methods"]["rspec"]["manual_minutes"] = "zero"
    assert_raises(VC::InvalidComparison) { VC.compare(raw) }

    raw = comparison_raw
    raw["method_order"] = %w[pbt rspec differential quint lean proof_carrying_checker]
    assert_raises(VC::InvalidComparison) { VC.compare(raw) }
  end

  def test_cli_compare_help_round_trip_and_error_exit_codes
    stdout, stderr, status = Open3.capture3(RbConfig.ruby, "tools/axon05.rb", "--help", chdir: ROOT)
    assert status.success?, stderr
    assert_includes stdout, "Usage:"
    assert_includes stdout, "compare"
    assert_includes stdout, "economics"

    Dir.mktmpdir("axon05-cli-") do |directory|
      json_path = File.join(directory, "comparison.json")
      markdown_path = File.join(directory, "comparison.md")
      stdout, stderr, status = Open3.capture3(
        RbConfig.ruby, "tools/axon05.rb", "compare",
        "--raw", COMPARISON_FIXTURE,
        "--json-out", json_path, "--markdown-out", markdown_path,
        chdir: ROOT
      )
      assert status.success?, "#{stdout}\n#{stderr}"
      assert_equal "", stderr
      regenerated = JSON.parse(File.read(json_path, encoding: "utf-8"))
      assert_equal VC::REPORT_KIND, regenerated.fetch("kind")
      assert_equal [1, 2, 1, 0, 0, 1],
                   regenerated.fetch("sequential_addition").map { |step| step.fetch("added_unique_count") }
      assert_equal true, regenerated.dig("order_dependence", "depends_on_order")
      markdown = File.read(markdown_path, encoding: "utf-8")
      assert_includes markdown, "| 3 | quint | 0 |"
      assert_includes markdown, "一般的な無欠陥保証"
      assert_includes markdown, "unmeasured"

      economics_json = File.join(directory, "economics.json")
      economics_markdown = File.join(directory, "economics.md")
      _stdout, stderr, status = Open3.capture3(
        RbConfig.ruby, "tools/axon05.rb", "economics",
        "--input", ECONOMICS_FIXTURE,
        "--output", economics_json, "--markdown", economics_markdown,
        chdir: ROOT
      )
      assert status.success?, stderr
      economics = JSON.parse(File.read(economics_json, encoding: "utf-8"))
      assert_equal EC::SENSITIVITY_KIND, economics.fetch("kind")
      assert_equal %w[pessimistic baseline optimistic], economics.fetch("scenarios").keys
      economics_md = File.read(economics_markdown, encoding: "utf-8")
      assert_includes economics_md, "GAP.209.2"
      assert_includes economics_md, "double-counting guard"
    end

    _stdout, _stderr, bad_mode = Open3.capture3(RbConfig.ruby, "tools/axon05.rb", "unknown", chdir: ROOT)
    assert_equal 2, bad_mode.exitstatus
    _stdout, _stderr, missing = Open3.capture3(
      RbConfig.ruby, "tools/axon05.rb", "compare", "--raw", "missing.json", chdir: ROOT
    )
    assert_equal 2, missing.exitstatus
    _stdout, _stderr, missing_arg = Open3.capture3(RbConfig.ruby, "tools/axon05.rb", "economics", chdir: ROOT)
    assert_equal 2, missing_arg.exitstatus
  end

  def test_gap209_1_cost_attribution_period_target_units_price_date_fixed_allocation_and_delta
    report = EC.cost_attribution(economics_raw)
    assert_equal EC::ATTRIBUTION_KIND, report.fetch("kind")
    assert_equal "measured", report.fetch("status")
    assert_equal %w[43 47], report.fetch("issues")
    assert_equal EC::REQUIRED_COST_CATEGORIES, report.fetch("cost_categories")
    assert_equal "2026-12-01", report.dig("period", "start")
    assert_equal "2026-12-15", report.dig("period", "end")
    assert_equal "neutral-approval", report.dig("target", "id")
    assert_equal "USD", report.fetch("unit")
    assert_equal "USD", report.fetch("currency")
    assert_equal "2026-12-15", report.fetch("price_date")
    assert_equal "comparison", report.fetch("comparison_group")
    assert_equal "treatment", report.fetch("treatment_group")

    assert_in_delta 1003.333333333, report.dig("groups", "comparison", "total"), 1e-6
    assert_in_delta 4476.666666667, report.dig("groups", "treatment", "total"), 1e-6
    assert_in_delta 3473.333333334,
                    report.dig("differences", "treatment_minus_comparison", "total"), 1e-6
    assert_equal "measured", report.dig("differences", "treatment_minus_comparison", "state")
    assert_in_delta 2100,
                    report.dig("differences", "treatment_minus_comparison", "by_category",
                               "initial_formalization", "delta"), 1e-6
    assert_in_delta 80,
                    report.dig("differences", "treatment_minus_comparison", "by_category",
                               "ci", "delta"), 1e-6
    assert_in_delta 420,
                    report.dig("differences", "treatment_minus_comparison", "by_category",
                               "proof_repair", "delta"), 1e-6
    assert_in_delta 33.333333333,
                    report.dig("differences", "treatment_minus_comparison", "by_category",
                               "toolchain_tracking", "delta"), 1e-6

    pools = report.fetch("fixed_cost_allocation")
    assert_equal 3, pools.length
    ci_43 = pools.find { |pool| pool["id"] == "shared-ci-43" }
    assert_in_delta 200, ci_43.dig("allocation", "allocated", "comparison"), 1e-6
    assert_in_delta 200, ci_43.dig("allocation", "allocated", "treatment"), 1e-6
    assert_equal "measured", ci_43.dig("allocation", "state")
    toolchain = pools.find { |pool| pool["id"] == "shared-toolchain-upgrade-47" }
    assert_in_delta 133.333333333, toolchain.dig("allocation", "allocated", "comparison"), 1e-6
    assert_in_delta 66.666666667, toolchain.dig("allocation", "allocated", "treatment"), 1e-6
    assert_equal "USD", toolchain.fetch("unit")
    assert_equal "weighted_split", toolchain.dig("allocation", "method")

    markdown = EC.render_markdown(report)
    assert_includes markdown, "GAP.209.1"
    assert_includes markdown, "Fixed cost allocation"
    assert_includes markdown, "2026-12-15"
    assert_includes markdown, "shared-toolchain-upgrade-47"
  end

  def test_gap209_2_separates_measured_and_assumed_and_recomputes_three_scenarios
    report = EC.sensitivity(economics_raw)
    assert_equal EC::SENSITIVITY_KIND, report.fetch("kind")
    assert_equal "measured", report.fetch("status")
    assert_equal %w[pessimistic baseline optimistic], report.fetch("scenarios").keys

    guard = report.fetch("double_counting_guard")
    assert_equal false, guard.fetch("overlap_detected")
    assert_equal false, guard.fetch("double_counted")
    assert_equal true, guard.fetch("excludes_incident_avoidance")
    assert_equal true, guard.fetch("excludes_comprehension_time_saving")

    scenarios = report.fetch("scenarios")
    pessimistic = scenarios.fetch("pessimistic")
    baseline = scenarios.fetch("baseline")
    optimistic = scenarios.fetch("optimistic")

    assert_in_delta 3.499998, pessimistic.dig("measured_comprehension_benefit", "value"), 1e-6
    assert_in_delta 3.499998, baseline.dig("measured_comprehension_benefit", "value"), 1e-6
    assert_in_delta 3.499998, optimistic.dig("measured_comprehension_benefit", "value"), 1e-6
    assert_equal "measured", baseline.dig("measured_comprehension_benefit", "basis")
    assert_equal "assumption", baseline.dig("assumed_incident_avoidance_benefit", "basis")

    assert_in_delta 600.0, pessimistic.dig("assumed_incident_avoidance_benefit", "value"), 1e-6
    assert_in_delta 5000.0, baseline.dig("assumed_incident_avoidance_benefit", "value"), 1e-6
    assert_in_delta 18_000.0, optimistic.dig("assumed_incident_avoidance_benefit", "value"), 1e-6

    assert_in_delta 603.499998, pessimistic.fetch("total_benefit"), 1e-6
    assert_in_delta 5003.499998, baseline.fetch("total_benefit"), 1e-6
    assert_in_delta 18_003.499998, optimistic.fetch("total_benefit"), 1e-6
    assert_in_delta 4476.666666667, baseline.fetch("total_cost"), 1e-6

    assert_operator pessimistic.fetch("net_benefit"), :<, 0
    assert_operator pessimistic.fetch("roi"), :<, 0
    assert_operator baseline.fetch("net_benefit"), :>, 0
    assert_operator baseline.fetch("roi"), :>, 0
    assert_operator optimistic.fetch("net_benefit"), :>, baseline.fetch("net_benefit")
    assert_equal "defined", baseline.fetch("roi_status")
    assert_in_delta (5003.499998 - 4476.666666667) / 4476.666666667,
                    baseline.fetch("roi"), 1e-6
    expected_break_even = (4476.666666667 - 3.499998) / 2500.0
    assert_in_delta expected_break_even, baseline.dig("break_even", "incidents_required"), 1e-6
    assert_equal "defined", baseline.dig("break_even", "status")
    assert_operator pessimistic.dig("break_even", "incidents_required"), :>, expected_break_even
    assert_equal false, report.dig("claims", "general_defect_free_guarantee")

    markdown = EC.render_markdown(report)
    assert_includes markdown, "GAP.209.2"
    assert_includes markdown, "pessimistic"
    assert_includes markdown, "baseline"
    assert_includes markdown, "optimistic"
    assert_includes markdown, "measured_comprehension_benefit"
    assert_includes markdown, "assumed_incident_benefit"
  end

  def test_negative_benefit_is_preserved_and_not_clamped
    raw = economics_raw
    raw["benefits"]["measured_comprehension"]["hours_saved"] = -10.0
    EC::SCENARIOS.each do |name|
      raw["scenarios"][name]["expected_incidents_avoided_per_period"] = 0.0
    end
    report = EC.sensitivity(raw)
    baseline = report.fetch("scenarios").fetch("baseline")
    assert_in_delta(-600.0, baseline.dig("measured_comprehension_benefit", "value"), 1e-9)
    assert_in_delta 0.0, baseline.dig("assumed_incident_avoidance_benefit", "value"), 1e-9
    assert_in_delta(-600.0, baseline.fetch("total_benefit"), 1e-9)
    assert_operator baseline.fetch("net_benefit"), :<, 0
    assert_operator baseline.fetch("roi"), :<, 0
    assert_equal "defined", baseline.fetch("roi_status")
    assert_equal true, report.dig("claims", "negative_benefit_preserved")
    assert_equal false, report.dig("claims", "general_defect_free_guarantee")
  end

  def test_negative_zero_cost_has_undefined_roi_without_division_by_zero
    raw = economics_raw
    %w[comparison treatment].each do |group_name|
      EC::REQUIRED_ISSUES.each do |issue|
        EC::REQUIRED_COST_CATEGORIES.each do |category|
          raw["groups"][group_name]["costs"][issue][category] = 0
        end
      end
    end
    raw["fixed_cost_pools"] = []
    raw["benefits"]["measured_comprehension"]["hours_saved"] = 1.0
    raw["scenarios"]["baseline"]["expected_incidents_avoided_per_period"] = 1.0
    raw["scenarios"]["baseline"]["cost_per_incident"] = 10.0
    report = EC.sensitivity(raw)
    baseline = report.fetch("scenarios").fetch("baseline")
    assert_equal 0, baseline.fetch("total_cost")
    assert_in_delta 70.0, baseline.fetch("total_benefit"), 1e-9
    assert_in_delta 70.0, baseline.fetch("net_benefit"), 1e-9
    assert_nil baseline.fetch("roi")
    assert_equal "undefined_zero_cost", baseline.fetch("roi_status")
    assert_equal true, report.dig("claims", "zero_cost_not_divided_by_zero")
    assert_equal "defined", baseline.dig("break_even", "status")
    assert_equal 0.0, baseline.dig("break_even", "incidents_required")
  end

  def test_negative_missing_unit_price_is_unmeasured_not_zero
    raw = economics_raw
    raw["labor_rate"] = "unmeasured"
    EC::SCENARIOS.each do |name|
      raw["scenarios"][name]["cost_per_incident"] = nil
    end
    report = EC.sensitivity(raw)
    baseline = report.fetch("scenarios").fetch("baseline")
    measured = baseline.fetch("measured_comprehension_benefit")
    assumed = baseline.fetch("assumed_incident_avoidance_benefit")
    assert_nil measured.fetch("value")
    assert_equal "unmeasured", measured.fetch("state")
    assert_equal "missing_unit_price", measured.fetch("reason")
    assert_nil assumed.fetch("value")
    assert_equal "unmeasured", assumed.fetch("state")
    assert_includes assumed.fetch("reason"), "missing_unit_price"
    assert_nil baseline.fetch("total_benefit")
    assert_nil baseline.fetch("net_benefit")
    assert_nil baseline.fetch("roi")
    assert_equal "unmeasured", baseline.fetch("roi_status")
    assert_equal "unmeasured", baseline.fetch("status")
    refute_equal 0, baseline.fetch("total_cost")
    assert_equal "incomplete_unmeasured", report.fetch("status")
    assert_equal true, report.dig("claims", "missing_unit_price_not_zero")
  end

  def test_negative_double_counting_and_unmeasured_cost_and_bad_fixed_allocation_rejected
    raw = economics_raw
    raw["benefits"]["measured_comprehension"]["includes_incident_avoidance"] = true
    error = assert_raises(EC::InvalidInput) { EC.sensitivity(raw) }
    assert_includes error.message, "double_counting_detected"

    raw = economics_raw
    raw["benefits"]["assumed_incident_avoidance"]["excludes_comprehension_time_saving"] = false
    assert_raises(EC::InvalidInput) { EC.sensitivity(raw) }

    raw = economics_raw
    raw["groups"]["comparison"]["costs"]["43"]["ai"] = nil
    report = EC.cost_attribution(raw)
    assert_equal "incomplete_unmeasured", report.fetch("status")
    assert_nil report.dig("groups", "comparison", "issues", "43", "total")
    assert_nil report.dig("groups", "comparison", "total")
    assert_nil report.dig("differences", "treatment_minus_comparison", "total")
    assert_includes report.fetch("unmeasured_fields"), "comparison.43.ai"
    refute_equal 0, report.dig("groups", "treatment", "total")

    raw = economics_raw
    raw["fixed_cost_pools"][0]["allocated"] = { "comparison" => 999, "treatment" => 999 }
    assert_raises(EC::InvalidInput) { EC.cost_attribution(raw) }

    raw = economics_raw
    raw["fixed_cost_pools"][0]["period"] = { "start" => "2026-01-01", "end" => "2026-01-31" }
    assert_raises(EC::InvalidInput) { EC.cost_attribution(raw) }

    raw = economics_raw
    raw["groups"]["comparison"]["costs"]["43"].delete("toolchain_tracking")
    assert_raises(EC::InvalidInput) { EC.cost_attribution(raw) }
  end

  def test_g1_evidence_records_required_fields_honest_not_run_and_pending_review
    assert File.file?(EVIDENCE_PATH), "missing #{EVIDENCE_PATH}"
    evidence = JSON.parse(File.read(EVIDENCE_PATH, encoding: "utf-8"))
    required = %w[
      issue_id criterion_id task_id feature_id language profile commit commands
      tool_versions input_artifact_hashes output_artifact_hashes proof_name_and_type
      axioms assumptions TCB test_counts native_observations counterexamples status reason
    ]
    (required - evidence.keys).each { |field| flunk "missing required evidence field #{field}" }
    assert_equal 209, evidence.fetch("issue_id")
    assert_equal VC::TASK_ID, evidence.fetch("task_id")
    assert_equal VC::FEATURE_ID, evidence.fetch("feature_id")
    assert_equal "rails_formal_axon_05_g1_evidence", evidence.fetch("kind")
    assert_match(/\A[0-9a-f]{40}\z/, evidence.fetch("commit"))
    refute_empty evidence.fetch("commands")
    refute_empty evidence.fetch("assumptions")
    refute_empty evidence.fetch("TCB")
    refute_empty evidence.fetch("counterexamples")
    evidence.fetch("input_artifact_hashes").each_value do |digest|
      assert(digest.nil? || digest.match?(HASH_PATTERN), "input hash must be null or SHA-256")
    end
    evidence.fetch("output_artifact_hashes").each_value do |digest|
      assert(digest.nil? || digest.match?(HASH_PATTERN), "output hash must be null or SHA-256")
    end
    evidence.fetch("commands").each do |entry|
      assert entry.key?("command"), "command entry missing command"
      assert entry.key?("exit_code"), "command entry missing exit_code"
      if entry["exit_code"].nil?
        assert_equal "not_run", entry["status"]
      else
        assert entry["exit_code"].is_a?(Integer)
      end
    end
    (VC::CRITERIA + %w[GAP.209.1 GAP.209.2]).each do |criterion|
      detail = evidence.dig("criteria_detail", criterion) || evidence.dig("gap_detail", criterion)
      refute_nil detail, "evidence missing #{criterion}"
      if detail["status"] == "not_run"
        assert_equal false, detail["passed"], "#{criterion} must not pass while not_run"
      end
    end
    g1 = evidence.dig("criteria_detail", "AXON-05.G1")
    assert_equal "not_run", g1.dig("independent_review", "status")
    assert_equal true, g1.dig("independent_review", "required")
    assert_equal false, evidence.dig("claims", "general_defect_free_guarantee")
  end
end
