# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/quote_recheck"

class QuoteRecheckTest < Minitest::Test
  def setup
    rows = { [2, 375] => [1, 1, 42, 417], [2, 374] => [1, 1, 42, 416] }
    @base = { decisions: rows, reference: RailsFormal::QuoteReference.review(rows) }
    @head = { decisions: rows.dup }
  end

  def test_changed_checker_context_recomputes_even_identical_errors
    result = RailsFormal::QuoteRecheck.compare(@base, @head, "stale")
    assert_equal 0, result.fetch(:reused_rows)
    assert_equal [[2, 374], [2, 375]], result.fetch(:recomputed_inputs)
    assert_equal @base[:reference], @head[:reference]
  end

  def test_dropped_counterexample_is_detected_by_clean_scan
    @base[:reference][:differences].clear
    error = assert_raises(ArgumentError) do
      RailsFormal::QuoteRecheck.compare(@base, @head, RailsFormal::QuoteRecheck.context)
    end
    assert_match(/counterexamples diverged/, error.message)
    refute @head.key?(:reference)
  end
end
