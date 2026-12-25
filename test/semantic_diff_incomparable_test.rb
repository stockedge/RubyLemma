# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/semantic_diff"

class SemanticDiffIncomparableTest < Minitest::Test
  def test_missing_guard_input_preserves_the_incomparable_operation
    old = { "operations" => [{ "id" => "approve", "guard" => "score > 0" }] }
    current = { "operations" => [{ "id" => "approve", "guard" => "score >= 0" }] }
    report = RailsFormal::SemanticDiff.operations(old, current)
    refute report.fetch("complete")
    assert_equal "incomparable", report.fetch("status")
    assert_equal 1, report.dig("change_counts", "incomparable")
    assert_includes report.fetch("differences").first.fetch("reason"), "score"
  end
end
