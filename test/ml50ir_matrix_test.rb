# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/ml50ir/common"

class Ml50irMatrixTest < Minitest::Test
  ROOT = ML50IR::ROOT
  MATRIX = File.join(ROOT, "external_evaluations", "ml50ir", "matrix.json")
  ALLOWED = %w[verified blocked unsupported].freeze

  def matrix
    @matrix ||= ML50IR.read_json(MATRIX)
  end

  def test_schema_and_issue_coverage
    assert_equal 1, matrix.fetch("schema_version")
    assert_equal [99, 102, 103, 104, 105], matrix.fetch("issue_set")
    ids = matrix.fetch("criteria").map { |criterion| criterion.fetch("id") }
    assert_equal ids.uniq, ids, "criterion ids must be unique"
    assert_equal [99, 102, 103, 104, 105], matrix.fetch("criteria").map { |c| c.fetch("issue") }.uniq.sort
  end

  def test_every_criterion_has_a_valid_status_and_evidence
    matrix.fetch("criteria").each do |criterion|
      assert_includes ALLOWED, criterion.fetch("status"), criterion["id"]
      refute_empty criterion.fetch("evidence"), criterion["id"]
      criterion.fetch("evidence").each do |relative|
        next if relative == "external_evaluations/ml50ir/evidence.json"

        assert File.file?(File.join(ROOT, relative)), "#{criterion['id']}: missing #{relative}"
      end
    end
  end

  def test_blocked_criteria_have_reasons_and_are_never_verified
    blocked = matrix.fetch("criteria").select { |criterion| criterion.fetch("status") == "blocked" }
    refute_empty blocked
    blocked.each do |criterion|
      refute_empty criterion.fetch("reason"), criterion["id"]
      refute_equal "verified", criterion["status"]
    end
  end

  def test_aggregate_counts_and_incomplete_status
    criteria = matrix.fetch("criteria")
    verified = criteria.count { |criterion| criterion.fetch("status") == "verified" }
    blocked = criteria.count { |criterion| criterion.fetch("status") == "blocked" }
    aggregate = matrix.fetch("aggregate")
    assert_equal verified, aggregate.fetch("verified_count")
    assert_equal blocked, aggregate.fetch("blocked_count")
    assert_equal "incomplete_due_to_blocked_toolchains", aggregate.fetch("status")
    refute_equal "verified", aggregate.fetch("status")
  end

  def test_absent_native_tools_are_not_marked_verified
    toolchain = ML50IR.toolchain
    {
      "FUN-NATIVE-PROLOG" => "swipl",
      "FUN-NATIVE-HASKELL" => "ghc",
      "HW-VENDOR-SIMULATOR" => "iverilog",
      "EXT-AENEAS-CHARON" => "aeneas",
      "EXT-K-FRAMEWORK" => "k",
      "EXT-LLVM" => "llvm"
    }.each do |criterion_id, tool|
      next if toolchain.dig(tool, "available")

      criterion = matrix.fetch("criteria").find { |entry| entry.fetch("id") == criterion_id }
      assert_equal "blocked", criterion.fetch("status"), criterion_id
    end
  end
end
