# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/ml50/profile_evidence"

class ML50RubyLeaveTest < Minitest::Test
  def setup
    @report = JSON.parse(File.read(File.expand_path("../audit/ml50-ruby-125.json", __dir__)))
  end

  def test_dates_flags_dispatch_and_fees
    ML50::ProfileEvidence.validate_domain!(@report, 125)
    cases = @report.fetch("inputs").zip(@report.fetch("expected")).to_h
    leap = [10, 0, 2000, 2, 28, 2000, 3, 1]
    normal = [2, 0, 2100, 2, 28, 2100, 3, 1]
    assert_equal "1 1 3 7 3", cases.fetch([0, 3, *leap, -11])
    assert_equal "1 1 2 0 4", cases.fetch([0, 4, *normal, -1])
    assert_equal "0 0 3 10 5", cases.fetch([1, 0, *leap, 0])
    assert_equal "0 0 3 10 5", cases.fetch([1, 1, *leap, 0])
    assert_equal "1 1 3 7 53", cases.fetch([0, 2, *leap, 500])
    assert_equal "1 0 3 10 53", cases.fetch([0, 2, *leap, 501])
    assert_equal "1 1 3 7 53", cases.fetch([1, 2, *leap, 501])
    assert_includes @report["invalid"], [0, "subclass"]
    assert_includes @report["invalid"], [0, "singleton"]
  end

  def test_fabricated_witness_and_corrupt_execution_logs
    @report["mutants"].each do |mutant|
      original = mutant["actual"]
      mutant["actual"] = "fabricated"
      assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@report, 125) }
      mutant["actual"] = original
    end
    [0, 2, 3, 4, 5, 6, 8, 11, 15, 30, 32].each do |i|
      entry = @report["log"].fetch(i)
      original = entry["stdout"]
      entry["stdout"] = "0" * 64
      assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@report, 125) }
      entry["stdout"] = original
    end
  end

  def test_legacy_truncation_is_rejected
    @report["migration"].find { |r| r.first == -11 }[1] = -1
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@report, 125) }
  end

  def test_corrupt_rubycore_output_is_rejected
    @report["rubycore"]["stdout"] = "0" * 64
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@report, 125) }
  end

  def test_missing_policy_run_is_rejected
    @report["log"].reject! { |e| e["argv"].include?("policy") }
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@report, 125) }
  end
end
