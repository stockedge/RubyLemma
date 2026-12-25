# frozen_string_literal: true

require "json"
require "minitest/autorun"
require_relative "../lib/rails_formal/policy_synthesis_comparison"

class PolicySynthesisComparisonTest < Minitest::Test
  Comparison = RailsFormal::PolicySynthesisComparison
  ROOT = File.expand_path("..", __dir__)
  FIXTURES = File.join(ROOT, "test/fixtures/synthesis/baseline_fixtures.json")
  ARTIFACT = File.join(ROOT, "test/fixtures/synthesis/baseline_comparison.json")

  def z3_available?
    executable = ENV["Z3_BIN"] || RailsFormal::PolicyExpressionDistinguisher::Z3_EXECUTABLE
    system(executable, "--version", out: File::NULL, err: File::NULL)
  end

  def cvc5_available?
    binary = ENV["CVC5_BIN"].to_s
    return false if binary.empty?

    if RailsFormal::PolicyExpressionSynthesizer::SyGuS.wsl_required?(binary)
      system("wsl", "-e", "test", "-x", binary, out: File::NULL, err: File::NULL)
    else
      system(binary, "--version", out: File::NULL, err: File::NULL)
    end
  end

  def fixtures
    JSON.parse(File.read(FIXTURES)).fetch("fixtures")
  end

  def test_real_tools_produce_comparable_baseline_and_semantic_cost_data
    skip "z3 is not installed" unless z3_available?

    report = Comparison.compare(fixtures, check_sygus: true)
    assert_equal 3, report.fetch("fixture_count")
    trace, boolean, parity = report.fetch("fixtures")

    assert_equal "neutral_owner_relation_vs_sql_trace", trace.fetch("name")
    trace_full = trace.fetch("full_budget")
    assert_equal "(sql_roles_abc123_row_count > 0)", trace_full.dig("observational_baseline", "expression")
    assert_equal 9, trace_full.dig("observational_baseline", "semantic_cost")
    assert_equal 0.0, trace_full.dig("observational_baseline", "holdout_accuracy")
    assert_equal "(owner_id == viewer_id)", trace_full.dig("semantic_cost_selection", "expression")
    assert_equal 3, trace_full.dig("semantic_cost_selection", "semantic_cost")
    assert_equal 1.0, trace_full.dig("semantic_cost_selection", "holdout_accuracy")
    assert_equal true, trace.fetch("approach_separation").fetch("baseline_differs_from_semantic_cost")
    assert_equal "distinguishable", trace_full.dig("smt", "status")
    assert_operator trace_full.dig("smt", "verified_pairs"), :>=, 1
    assert_equal "not_checked_by_baseline", trace_full.dig("baseline_comparison", "semantic_checks", "baseline", "smt")
    assert_equal "unsupported", trace_full.dig("sygus", "status")
    assert_equal "distinguishable_over_allowed_domain", trace.dig("version_space", "semantic_uniqueness", "status")

    assert_equal "neutral_boolean_admin_indistinguishability", boolean.fetch("name")
    boolean_full = boolean.fetch("full_budget")
    assert_equal "admin", boolean_full.dig("observational_baseline", "expression")
    assert_equal "admin", boolean_full.dig("semantic_cost_selection", "expression")
    assert_equal false, boolean.fetch("approach_separation").fetch("baseline_differs_from_semantic_cost")
    exact = boolean.dig("version_space", "semantic_uniqueness", "pairs").first
    assert_equal({ "admin" => true, "active" => false }, exact.fetch("witness"))
    assert_equal "verified", exact.fetch("witness_verification")
    assert_equal "distinguishable_over_allowed_domain", boolean.dig("version_space", "semantic_uniqueness", "status")
    assert_equal "unique_cost_minimum_but_semantically_distinct", boolean.dig("version_space", "combined_status")
    if cvc5_available?
      assert_equal "candidate", boolean_full.dig("sygus", "status"), boolean_full.dig("sygus", "reason")
      wsl = RailsFormal::PolicyExpressionSynthesizer::SyGuS.wsl_required?(ENV.fetch("CVC5_BIN"))
      assert_equal(wsl ? "cvc5-wsl" : "cvc5", boolean_full.dig("sygus", "solver"))
    else
      assert_includes %w[unsupported solver_unavailable solver_error no_solution not_requested],
                      boolean_full.dig("sygus", "status")
    end

    assert_equal "neutral_parity_cutoff", parity.fetch("name")
    assert_equal "no_expression_within_budget", parity.dig("full_budget", "status")
    assert_equal "no_expression_within_budget", parity.dig("cutoff", "status")
    assert_equal true, parity.dig("full_budget", "baseline_comparison", "cutoff", "new_reports_search_truncated")
    assert_equal "none_within_budget", parity.dig("full_budget", "baseline_comparison", "cutoff", "new_guarantee")

    trace_cutoff = trace.fetch("cutoff")
    assert_equal "no_expression_within_budget", trace_cutoff.fetch("status")
    assert_equal true, trace_cutoff.dig("baseline_comparison", "cutoff", "new_reports_search_truncated")
    # The full budget does find an expression, so the cutoff is not a global
    # nonexistence claim.
    assert_equal "synthesized", trace_full.fetch("status")
  end

  def test_committed_comparison_artifact_records_the_same_core_measurements
    document = JSON.parse(File.read(ARTIFACT))
    assert_equal "rails_formal_synthesis_baseline_comparison", document.fetch("kind")
    assert_equal 3, document.fetch("fixture_count")
    assert_match(/Z3 version/, document.dig("environment", "z3_version"))
    refute document.dig("environment", "z3_version").to_s.include?("C:")
    refute document.dig("environment", "cvc5_version").to_s.include?("/home/")

    by_name = document.fetch("fixtures").to_h { [_1.fetch("name"), _1] }
    trace = by_name.fetch("neutral_owner_relation_vs_sql_trace")
    assert_equal "(sql_roles_abc123_row_count > 0)", trace.dig("full_budget", "observational_baseline", "expression")
    assert_equal 0.0, trace.dig("full_budget", "observational_baseline", "holdout_accuracy")
    assert_equal "(owner_id == viewer_id)", trace.dig("full_budget", "semantic_cost_selection", "expression")
    assert_equal 1.0, trace.dig("full_budget", "semantic_cost_selection", "holdout_accuracy")

    boolean = by_name.fetch("neutral_boolean_admin_indistinguishability")
    pair = boolean.dig("version_space", "semantic_uniqueness", "pairs").first
    assert_equal({ "admin" => true, "active" => false }, pair.fetch("witness"))
    assert_equal "verified", pair.fetch("witness_verification")
    assert_equal "distinguishable_over_allowed_domain", boolean.dig("version_space", "semantic_uniqueness", "status")
    assert_equal "candidate", boolean.dig("full_budget", "sygus", "status")
    refute_empty boolean.dig("full_budget", "sygus", "script_sha256").to_s

    parity = by_name.fetch("neutral_parity_cutoff")
    assert_equal true, parity.dig("full_budget", "baseline_comparison", "cutoff", "new_reports_search_truncated")
  end

  def test_fixture_documents_contain_no_absolute_paths
    text = File.read(FIXTURES)
    refute_match(%r{[A-Za-z]:\\}, text)
    refute_includes text, "/home/"
  end
end
