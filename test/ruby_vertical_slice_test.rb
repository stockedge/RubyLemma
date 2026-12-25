# frozen_string_literal: true

require "json"
require "minitest/autorun"
require_relative "../lib/rails_formal/ruby_vertical_slice"

class RubyVerticalSliceTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  VS = RailsFormal::RubyVerticalSlice

  def test_section22_vertical_slice_verifies_normative_spec_activerecord_cext_pg_boundary_and_pr_diff
    report = VS.verify(repo_root: ROOT)
    refute_equal "failed", report["status"], report.inspect

    # Independent normative spec: buggy MUST fail, fixed MUST pass
    assert_equal false, report.dig("independent_normative_spec", "buggy", "normative_spec_satisfied")
    assert_equal false, report.dig("independent_normative_spec", "buggy", "budget_preserved")
    assert_equal false, report.dig("independent_normative_spec", "buggy", "no_double_approval")
    assert_equal true, report.dig("independent_normative_spec", "fixed", "normative_spec_satisfied")
    assert_equal true, report.dig("independent_normative_spec", "fixed", "budget_preserved")
    assert_equal true, report.dig("independent_normative_spec", "fixed", "no_double_approval")

    # Real ActiveRecord 8.0.5.2 SQLite replay reproduces double-approval bug on buggy and prevents it on fixed
    if report.dig("activerecord_replay", "executed")
      assert_equal true, report.dig("activerecord_replay", "buggy", "budget_violated")
      assert_equal 21_000, report.dig("activerecord_replay", "buggy", "used_cents")
      assert_equal false, report.dig("activerecord_replay", "fixed", "budget_violated")
      assert_equal 10_500, report.dig("activerecord_replay", "fixed", "used_cents")
    end

    # PostgreSQL boundary: SQLite NEVER substitutes for PostgreSQL
    assert_equal true, report.dig("postgresql_probe", "sqlite_never_substitutes_for_postgresql")
    unless report.dig("postgresql_probe", "postgres_dsn_configured")
      assert_equal "blocked", report.dig("postgresql_probe", "postgresql_status")
    end

    # Real C extension Gem identity & invocation (identity != semantic proof)
    assert_equal true, report.dig("c_extension_check", "json_c_ext_roundtrip_ok")
    assert_equal 10_500, report.dig("c_extension_check", "bigdecimal_c_ext_total_cents")
    assert_equal true, report.dig("c_extension_check", "identity_only_not_semantic_proof")

    # PR-level semantic diff distinguishes intentional bug fix from equivalent refactoring
    assert_equal "intentional_bug_fix_behavior_change", report.dig("pr_semantic_diff", "classification")
    assert_equal false, report.dig("pr_semantic_diff", "equivalent_refactoring")
    assert_includes report["generated_rspec"], "invalid_status_transition"
  end
end
