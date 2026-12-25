# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/ml50/profile_evidence"

class ML50FortranTest < Minitest::Test
  def setup
    @data = JSON.parse(File.read(File.expand_path("../audit/ml50-fortran-124.json", __dir__)))
  end

  def test_matrix_and_precision
    ML50::ProfileEvidence.validate_domain!(@data, 124)
    results = @data.fetch("inputs").zip(@data.fetch("expected").map { |s| s.split.map(&:to_i) }).to_h
    assert_equal [21, 3, 7, 3, 1_080_033_280, 4_615_063_718_147_915_776, 1], results.fetch([1,2,3,4,5,6,1,2])
    assert_equal(-12_884_901_888, results.fetch([-2**31] * 6 + [2,3]).first)
    assert_equal 12_884_901_882, results.fetch([2**31 - 1] * 6 + [1,1]).first
    single = ->(total) { results.fetch([total,0,0,0,0,0,1,1]) }
    assert_equal(-1, single.call(-7)[3])
    assert_equal [0,1,1,0], [-61,-60,60,61].map { |v| single.call(v).last }
    assert_equal single.call(2**24)[4], single.call(2**24 + 1)[4]
    refute_equal single.call(2**24)[5], single.call(2**24 + 1)[5]
  end

  def test_reject_single_bit_change_even_with_agreement
    [@data["expected"], *@data["observations"].values].each do |lane|
      lane[0] = lane[0].sub("1080033280", "1080033281")
    end
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@data, 124) }
  end

  def test_matching_forged_witness_is_rejected
    @data["mutants"][0]["actual"] = @data["replay"][0]["lines"][0] = "bad"
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@data, 124) }
  end

  def test_native_records_are_bound
    [%w[compiler flags], ["builds", 4, "program"], ["replay", 7, "binary"],
     ["log", 0, "stdout"], ["log", 2, "stdout"], ["log", 3, "stdout"]].each do |path|
      report = Marshal.load(Marshal.dump(@data))
      report.dig(*path[0...-1])[path.last] = "0" * 64
      assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(report, 124) }
    end
  end

  def test_require_optimized_reverse
    @data["observations"].delete("reverse_O2")
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@data, 124) }
  end

  def test_require_optimized_witness
    @data["replay"][0]["opt"] = "-O0"
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@data, 124) }
  end
end
