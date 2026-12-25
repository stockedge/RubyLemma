# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/ml50_sas"

class ML50SASTest < Minitest::Test
  def test_boundaries_and_missing_order
    result = SASGroups.verify(model_only: true)
    assert_equal "blocked", result[:native_status]
    refute result[:release_eligible]
    refute result.key?(:source)
    assert_equal 134, result[:inputs].map(&:first).uniq.size
    assert_equal 11, result[:axioms].size
    assert_match(/ML50\.ExtendedIR\.SAS\.singleton/, result[:statements]["singleton"])
    assert_equal (0..27).to_a, result[:lean].take(28).map { |line| line.split[1].to_i }
    assert_equal "1 27 0 28 0 1", result[:lean][27]
    assert_equal "2 28 9007199254740992 0 0 0", result[:lean][29]
    assert_equal "3 28 -9007199254740992 0 0 0", result[:lean][32]
    assert_equal "4 28 1 0 1 1", result[:lean][34]
    assert_equal "5 27 5 2 0 1", result[:lean][38]
  end

  def test_reject_unsupported_sums_and_unsorted_streams
    assert_raises(RuntimeError) { SASGroups.oracle([[1, SASGroups::LIMIT], [1, 2]]) }
    assert_raises(RuntimeError) { SASGroups.oracle([[2, "."], [1, 1]]) }
    assert_raises(RuntimeError) { SASGroups.oracle([[1, ".AA"]]) }
    assert_raises(RuntimeError) { SASGroups.oracle([]) }
  end

  def test_unreviewed_edits
    source = File.read(SASGroups::FIXTURE)
    SASGroups::CHANGES.each do |from, to|
      assert_raises(RuntimeError) { SASGroups.lower(source.sub(from, to)) }
    end
  end
end
