# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "open3"
require_relative "../lib/ml50/runtime_reuse_plan"

class ML50RuntimeReusePlanTest < Minitest::Test
  P = ML50::RuntimeReusePlan

  def test_preserves_both_four_language_gates_and_evaluation_scope
    plan = P.plan
    assert_equal %w[ruby python go typescript], plan.dig("lanes", "legacy")
    assert_equal %w[rust python ruby kotlin], plan.dig("lanes", "priority")
    assert_equal %w[authorization_fee_approval multi_module native_extension real_framework], plan.fetch("cases")
    assert_includes plan.fetch("protocol").join(" "), "unknown"
  end

  def test_reuse_requires_prior_and_later_independent_checks_and_keeps_denominator
    rows = [
      { "id" => "T1", "prior_checked" => true, "later_rechecked" => true, "covered" => true },
      { "id" => "T2", "prior_checked" => true, "later_rechecked" => false, "covered" => true },
      { "id" => "T3", "prior_checked" => false, "later_rechecked" => true, "covered" => true },
      { "id" => "T4", "prior_checked" => true, "later_rechecked" => true, "covered" => false }
    ]
    result = P.summarize(rows)
    assert_equal 4, result.fetch("required_theorems")
    assert_equal 1, result.fetch("reusable_theorems")
    assert_equal 0.25, result.fetch("reuse_rate")
    assert_equal 1, result.fetch("misses")
    assert_equal 1, result.fetch("not_revalidated")
  end

  def test_zero_theorem_denominator_is_explicitly_not_applicable
    result = P.summarize([])
    assert_equal 0, result.fetch("required_theorems")
    assert_nil result.fetch("reuse_rate")
    assert_equal "N/A: denominator is zero", result.fetch("reuse_rate_status")
  end

  def test_rejects_vacuous_or_ambiguous_reuse_inputs
    row = { "id" => "T1", "prior_checked" => true, "later_rechecked" => true, "covered" => true }
    assert_raises(ArgumentError) { P.summarize([row, row.dup]) }
    assert_raises(ArgumentError) { P.summarize([row.merge("later_rechecked" => nil)]) }
  end

  def test_run_metrics_retain_unknown_and_reject_inconsistent_counts
    run = P::REQUIRED_METRICS.to_h { |key| [key, 0] }.merge("status" => "unknown", "unknowns" => 2, "properties_total" => 4)
    assert_same run, P.validate_run(run)
    assert_raises(ArgumentError) { P.validate_run(run.merge("properties_covered" => 5)) }
    assert_raises(ArgumentError) { P.validate_run(run.merge("status" => "passed")) }
    assert_raises(ArgumentError) { P.validate_run(run.reject { |key, _| key == "peak_rss_bytes" }) }
    assert_raises(ArgumentError) { P.validate_run(run.merge("reusable_theorems" => 1, "required_theorems" => 0)) }
    assert_raises(ArgumentError) { P.validate_run(run.merge("reusable_theorems" => 3, "required_theorems" => 2)) }
    assert_raises(ArgumentError) { P.validate_run(run.merge("status" => "complete", "properties_total" => 0)) }
    assert_raises(ArgumentError) { P.validate_run(run.merge("status" => "complete", "properties_total" => 2, "properties_covered" => 0)) }
    assert_raises(ArgumentError) { P.validate_run(run.merge("status" => "complete", "properties_covered" => 4, "properties_total" => 4, "unresolved" => 1)) }
    assert_raises(ArgumentError) { P.validate_run(run.reject { |key, _| key == "custom_bindings" }) }
    assert_raises(ArgumentError) { P.validate_run(run.merge("handwritten_api_exceptions" => -1)) }
  end

  def test_descriptive_run_summary_forces_not_run_and_does_not_trust_input_status
    run = P::REQUIRED_METRICS.to_h { |key| [key, 0] }.merge(
      "required_theorems" => 4, "reusable_theorems" => 2,
      "properties_total" => 3, "properties_covered" => 1,
      "status" => "timeout", "custom_bindings" => 2,
      "handwritten_api_exceptions" => 3, "unresolved" => 4
    )
    summary = P.summarize_run(run)
    assert_equal "not_run", summary.fetch("status")
    assert_equal "timeout", summary.fetch("input_status")
    assert_equal 0.5, summary.fetch("reuse_rate")
    assert_equal 3, summary.fetch("handwritten_api_exceptions")
    assert_equal 4, summary.fetch("unresolved")
    assert_equal 3, summary.fetch("properties_total")
  end

  def test_not_run_is_a_valid_input_status_and_keeps_denominator
    run = P::REQUIRED_METRICS.to_h { |key| [key, 0] }.merge("properties_total" => 2, "status" => "not_run")
    summary = P.summarize_run(run)
    assert_equal "not_run", summary.fetch("input_status")
    assert_equal 2, summary.fetch("properties_total")
  end

  def test_cli_emits_denominator_preserving_summary_and_rejects_missing_counts
    ruby = "C:/Ruby34-x64/bin/ruby.exe"
    cli = File.expand_path("../tools/ml50_runtime_reuse_plan.rb", __dir__)
    run = P::REQUIRED_METRICS.to_h { |key| [key, 0] }.merge("properties_total" => 1, "status" => "not_run")
    stdout, stderr, status = Open3.capture3(ruby, cli, "--summary", stdin_data: JSON.generate(run))
    assert status.success?, stderr
    summary = JSON.parse(stdout)
    assert_equal "not_run", summary.fetch("input_status")
    assert_equal 1, summary.fetch("properties_total")

    incomplete = run.reject { |key, _| key == "unresolved" }
    _stdout, _stderr, status = Open3.capture3(ruby, cli, "--summary", stdin_data: JSON.generate(incomplete))
    refute status.success?
  end
end
