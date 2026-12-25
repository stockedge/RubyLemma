# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/gem_boundary_verifier"

class GemBoundaryVerifierTest < Minitest::Test
  REPO_ROOT = File.expand_path("..", __dir__)

  def test_real_cruby_gem_boundaries_verified_with_strict_state_separation
    report = RailsFormal::GemBoundaryVerifier.verify_builtin_boundaries(repo_root: REPO_ROOT)

    assert_equal true, report["all_executable_and_contract_checks_passed"]
    assert_equal false, report["any_claimed_proved_from_hash_only"], "binary SHA-256 match alone must never mark proved=true"

    by_name = report.fetch("gems").to_h { |g| [g["gem_name"], g] }
    %w[json bigdecimal sqlite3].each do |name|
      g = by_name.fetch(name)
      assert_equal true, g.dig("states", "executable"), "#{name} must be executable"
      assert_equal true, g.dig("states", "specified"), "#{name} must be specified"
      assert_equal false, g.dig("states", "proved"), "#{name} must not falsely claim proved"
      refute_empty g["loaded_binaries"], "#{name} must record real loaded native binary SHA-256"
      g["loaded_binaries"].each do |b|
        assert_match(/\A[0-9a-f]{64}\z/, b["sha256"])
      end
      assert g["contract_checks"].all? { |c| c["passed"] == true }, "#{name} differential contract checks must pass"
    end
  end
end
