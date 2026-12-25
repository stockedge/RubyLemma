# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/rubygems_defect_07_repro"

class RubygemsDefect07ReproTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  R = RailsFormal::RubygemsDefect07Repro

  def test_generic_engine_and_regression_generator_reproduce_rubygems_org_defect_07
    ev = R.execute_and_build_evidence(repo_root: ROOT)
    assert_equal "ConfirmedDefect", ev["classification"], ev["classification_conditions"].inspect
    assert_equal true, ev["reproduced_before_and_resolved_after"]
    assert_equal "known_historical_defect_reproduction", ev["reproduction_accounting_bucket"]
    assert_equal false, ev["counted_as_unknown_auto_discovery"]
    assert_equal true, ev.dig("source_provenance", "source_authenticity_verified")
    assert_equal "MIT", ev.dig("source_provenance", "license_spdx")

    # Generic counterexample engine automatically discovers and shrinks to [2, 2]
    assert_equal [2, 2], ev.dig("minimal_counterexample", "minimized_input")
    assert_equal [2, 2], ev.dig("minimal_counterexample", "observed")
    assert_equal [2], ev.dig("minimal_counterexample", "expected")
    assert_equal false, ev.dig("after_search", "counterexample_found")

    # Auto-generated regression test actually executed in 2 separate fresh DB processes
    assert_equal true, ev.dig("generated_regression_verification", "fails_before_and_passes_after")
    assert_equal false, ev.dig("generated_regression_verification", "before_run", "passed")
    assert_equal true, ev.dig("generated_regression_verification", "after_run", "passed")
  end
end
