# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/ml50/profile_evidence"

class ML50SwiftTest < Minitest::Test
  def setup
    @data = JSON.parse(File.read(File.expand_path("../audit/ml50-swift-126.json", __dir__)))
  end

  def test_value_copy_shared_audit_and_overflow
    ML50::ProfileEvidence.validate_domain!(@data, 126)
    cases = @data.fetch("inputs").zip(@data.fetch("expected")).to_h
    min = -2**63
    max = 2**63 - 1
    assert_equal "missing 501", cases.fetch([0, 500, 1])
    assert_equal "1 499 500 1 500", cases.fetch([1, 499, 1])
    assert_equal "0 500 501 1 501", cases.fetch([1, 500, 1])
    assert_equal "1 500 501 1 501", cases.fetch([2, 500, 1])
    assert_equal "0 #{max} #{min} 1 trap", cases.fetch([1, max, 1])
    assert_equal "1 #{min} #{max} 1 trap", cases.fetch([2, min, -1])
    assert_equal 168, @data.fetch("builds").sum { |b| b.fetch("signals").size }
  end

  def test_matching_fabricated_witness_and_replay
    @data["mutants"].each_with_index do |mutant, index|
      original = mutant["actual"]
      mutant["actual"] = @data["replay"][index]["lines"][0] = "bad"
      assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@data, 126) }
      mutant["actual"] = @data["replay"][index]["lines"][0] = original
    end
  end

  def test_native_batch_integrity
    [["builds", 1, "program"], ["builds", 4, "binary"], ["replay", 7, "program"],
     ["log", 0, "stdout"], ["log", 2, "stdout"], ["log", 3, "stdout"]].each do |key, i, field|
      report = Marshal.load(Marshal.dump(@data))
      report[key][i][field] = "0" * 64
      assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(report, 126) }
    end
  end

  def test_unrelated_signal_is_not_overflow
    @data["builds"][1]["signals"][0][-1] = -11
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@data, 126) }
  end

  def test_missing_optimized_trap_is_rejected
    @data["builds"][3]["signals"].pop
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@data, 126) }
  end

  def test_wrong_reference_behavior_even_with_agreement
    i = @data["inputs"].index([1, 499, 1])
    [@data["expected"], *@data["observations"].values].each { |lane| lane[i] = "1 499 500 0 500" }
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@data, 126) }
  end
end
