# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/ml50/profile_evidence"

class ML50PascalTest < Minitest::Test
  def setup
    @report = JSON.parse(File.read(File.expand_path("../audit/ml50-pascal-120.json", __dir__)))
  end

  def test_signed_division_and_checked_limits
    ML50::ProfileEvidence.validate_domain!(@report, 120)
    cases = @report.fetch("inputs").zip(@report.fetch("expected")).to_h
    assert_equal "-2 -1", cases.fetch([1, 1, -16, 3])
    assert_equal "2 -1", cases.fetch([1, 1, -16, -3])
    assert_equal "32767 0", cases.fetch([1, 2, 32772, 1])
    assert_equal "range", cases.fetch([1, 2, 32773, 1])
    assert_equal "-32768 0", cases.fetch([1, 1, -32777, 1])
    assert_equal "range", cases.fetch([1, 1, -32778, 1])
    assert_equal "overflow", cases.fetch([1, 2, -2**63 + 5, -1])
    assert_equal "overflow", cases.fetch([1, 1, 2**63 - 1, 0])
    assert_equal "zero", cases.fetch([1, 1, 0, 0])
    assert_equal "blocked", cases.fetch([1, 0, 2**63 - 1, 0])
    assert_equal "nil", cases.fetch([0, 2, -2**63, 0])
  end

  def test_reject_false_delphi_credit
    @report["delphi"] = "verified"
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@report, 120) }
  end

  def test_reject_forged_builds_and_witnesses
    [
      ->(r) { r["compiler"]["flags"] << "-Cr-" },
      ->(r) { r["compiler"]["output"][0]["source"] = "0" * 64 },
      ->(r) { r["replay"]["output"][0]["binary"] = "0" * 64 },
      ->(r) { r["compiler"]["output"][2]["observed"] = "0" * 64 },
      ->(r) { r["replay"]["output"][1]["observed"] = "0" * 64 },
      ->(r) { r["log"][1]["stdout"] = r["log"][2]["stdout"] },
      ->(r) { r["mutants"].first["actual"] = "bad" },
      ->(r) { r["mutants"].last["sha256"] = "0" * 64 },
      ->(r) { r["mutants"].reverse! },
      ->(r) { r["inputs"].reverse! },
      ->(r) { r["invalid"].reverse! },
      ->(r) { r["seed"] += 1 }
    ].each do |edit|
      candidate = JSON.parse(JSON.generate(@report))
      edit.call(candidate)
      assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(candidate, 120) }
    end
  end

  def test_reject_unchecked_replay
    @report["replay"]["flags"].delete("-Cr")
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@report, 120) }
  end

  def test_reject_floor_division_even_if_all_lanes_agree
    i = @report["inputs"].index([1, 1, -16, 3])
    [@report["expected"], *@report["observations"].values].each { |lane| lane[i] = "-3 2" }
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@report, 120) }
  end
end
