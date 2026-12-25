# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/ml50_numeric"

class ML50NumericTest < Minitest::Test
  R = ML50::NumericReplay

  def test_rejects_missing_duplicate_and_corrupt_evidence
    assert_raises(R::Mismatch) { R.compare([], []) }
    rows = R::COUNTS.flat_map { |kind, n| n.times.map { |i| "#{kind} #{i}" } }
    assert R.compare(rows, rows.dup)
    assert_raises(R::Mismatch) { R.compare(rows, rows.drop(1)) }
    assert_raises(R::Mismatch) { R.compare(rows, rows.reverse) }
    rows[-1] = rows.first
    assert_raises(R::Mismatch) { R.compare(rows, rows) }
  end

  def test_lean_against_runtime_and_mutants
    result = R.run
    assert_equal 9, result.fetch(:mutations).uniq.size
    assert_equal 9, result.fetch(:axioms).size
    assert_includes result.fetch(:fp), "fp negative_zero -zero"
    assert_includes result.fetch(:fp), "fp tie_up 4607182418800017410"
  end
end
