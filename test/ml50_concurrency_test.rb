# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/ml50_concurrency"

class ML50ConcurrencyTest < Minitest::Test
  R = ML50::ConcurrentReplay

  def test_race_is_independent_of_final_value
    assert_equal [2, true], R.new("plain").replay([0, 0, 1, 1]).last.values_at(2, 7)
    assert_equal [1, false], R.new("splitSC").replay([1, 0, 0, 1]).last.values_at(2, 7)
    assert_equal [2, false], R.new("fetchAddSC").replay([1, 0]).last.values_at(2, 7)
  end

  def test_blocked_and_complete_are_distinct
    assert_equal [5, 5, 0, 0, 0, 0, 1, false, true], R.new("inverted").replay([0, 1]).last
    assert_equal [0, 0, 2, nil, nil, false], R.new("ordered").replay([0] * 6 + [1] * 6).last.values_at(0, 1, 2, 5, 6, 8)
    assert_raises(RuntimeError) { R.new("ordered").replay([0, 1]) }
    assert_raises(RuntimeError) { R.new("inverted").replay([0]) }
    assert_raises(RuntimeError) { R.new("inverted").replay([0, 1, 1]) }
    assert_raises(KeyError) { R.new("unknown") }
  end

  def test_invalid_evidence
    records = R::PROFILES.keys.map do |mode|
      n = { "plain" => 2, "splitSC" => 2, "fetchAddSC" => 1 }.fetch(mode, 6)
      path = [0] * n + [1] * n
      ["ML50.Concurrency.Mode.#{mode}", path, R.new(mode).replay(path)]
    end
    assert_match(/unexplored/, assert_raises(RuntimeError) { R.verify(records) }.message)
    assert_raises(RuntimeError) { R.verify([]) }
    assert_raises(RuntimeError) { R.verify(records + records) }
    records.first.last.last[2] = 1
    assert_match(/snapshot mismatch/, assert_raises(RuntimeError) { R.verify(records) }.message)
  end
end
