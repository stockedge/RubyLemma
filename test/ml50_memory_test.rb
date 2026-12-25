# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/ml50_memory"

class ML50MemoryTest < Minitest::Test
  R = ML50::MemoryReplay

  def test_no_fault_can_be_replaced_by_a_value
    valid = R::EXPECT
    assert_equal 26, R.check(valid).size
    valid.each_index do |i|
      mutant = valid.dup
      mutant[i] = "0"
      assert_raises(RuntimeError) { R.check(mutant) }
    end
  end

  def test_missing_duplicate_and_swapped
    assert_raises(RuntimeError) { R.check([]) }
    assert_raises(RuntimeError) { R.check(R::EXPECT * 2) }
    assert_raises(RuntimeError) { R.check(R::EXPECT.reverse) }
  end
end
