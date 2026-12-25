# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/impl_spec_correspondence"
require_relative "fixtures/rspec_expectation_extractor/amount_approval_rule"

class ImplSpecCorrespondenceTest < Minitest::Test
  C = RailsFormal::ImplSpecCorrespondence
  LIB_PATH = File.expand_path("fixtures/rspec_expectation_extractor/amount_approval_rule.rb", __dir__)

  def test_correspondence_verified_with_explicit_tcb_boundaries
    res = C.verify(
      source_path: LIB_PATH,
      impl_fn: ->(x) { NeutralAmountApprovalRule.approvable?(x) },
      spec_fn: ->(x) { x >= 0 && x <= 100_000 },
      spec_approved: true,
      independent_norm_checks: [{ "input" => 100_000, "expected" => true }, { "input" => 100_001, "expected" => false }]
    )

    assert_equal "correspondence_verified_within_declared_tcb", res["diagnosis"]
    assert_equal true, res.dig("ast_extraction", "extracted")
    assert_equal 0, res.dig("ast_extraction", "min_inclusive")
    assert_equal 100_000, res.dig("ast_extraction", "max_inclusive")
    assert_equal true, res["impl_matches_spec_on_pbt_and_boundaries"]
    assert_equal false, res.dig("assurance_layers", "unconditional_full_ruby_proof_claimed")
    refute_empty res.dig("assurance_layers", "tcb_unproved_stages")
  end

  def test_negative_shared_bug_in_both_impl_and_spec_caught_by_independent_norm
    res = C.verify(
      source_path: LIB_PATH,
      impl_fn: ->(x) { x >= 0 && x <= 99_999 },
      spec_fn: ->(x) { x >= 0 && x <= 99_999 },
      spec_approved: false,
      independent_norm_checks: [{ "input" => 100_000, "expected" => true }]
    )

    assert_equal true, res["impl_matches_spec_on_pbt_and_boundaries"]
    assert_equal "shared_bug_caught_by_independent_norm", res["diagnosis"]
    assert_equal 100_000, res.dig("independent_norm_failures", 0, "input")
  end

  def test_negative_impl_mutation_detected_with_minimal_counterexample
    res = C.verify(
      source_path: LIB_PATH,
      impl_fn: ->(x) { x >= 0 && x < 100_000 },
      spec_fn: ->(x) { x >= 0 && x <= 100_000 },
      spec_approved: true
    )

    assert_equal "impl_violates_approved_spec", res["diagnosis"]
    assert_equal false, res["impl_matches_spec_on_pbt_and_boundaries"]
    assert_equal 100_000, res.dig("boundary_mismatches", 0, "input")
  end
end
