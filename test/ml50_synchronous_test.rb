# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/ml50_synchronous"

class ML50SynchronousTest < Minitest::Test
  R = ML50::ScanReplay

  def test_observation_integrity
    assert_raises(RuntimeError) { R.compare([], []) }
    %w[X Z 1x -1].each do |bad|
      assert_raises(RuntimeError) { R.parse("0 #{bad}", 2) }
    end
    assert_raises(RuntimeError) { R.parse("0 1", 1) }
    assert_equal [0, 1], R.parse("0 1", 2)
  end

  def test_rejects_reordering_and_premature_publication
    first = "0 0 12 0 7 0 0 0"
    { "0 1 18 0 7 0 0 0" => /wrong stimulus/, "0 0 12 0 7 0 1 0" => /premature output/,
      "0 0 12 0 7 0 6 6" => /timer invariant/ }.each do |bad, reason|
      error = assert_raises(RuntimeError) { R.compare([bad] * R::ROWS, ["#{bad} 0 0 0 0"] * R::ROWS) }
      assert_match reason, error.message
    end
    assert_raises(RuntimeError) { R.compare([first] * R::ROWS, ["0 0 12 0 7 0 0 1 0 0 0 0"] * R::ROWS) }
  end

  def test_real_simulator
    result = R.new.run
    assert_equal 16_384, result[:cycles]
    assert_equal 11, result[:axioms].size
    assert_equal 32, result[:distinct_transitions]
    assert_equal R::MUTANTS.sort, result[:witnesses].keys.sort
    refute result.fetch(:physical_hardware_validated)
  end
end
