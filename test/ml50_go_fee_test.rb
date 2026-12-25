# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/ml50/profile_evidence"

class ML50GoFeeTest < Minitest::Test
  def setup
    @report = JSON.parse(File.read(File.expand_path("../audit/ml50-go-123.json", __dir__)))
  end

  def test_native_boundaries
    ML50::ProfileEvidence.validate_domain!(@report, 123)
    values = @report["inputs"].zip(@report["expected"]).to_h
    [32, 64].each do |bits|
      half = 2**(bits - 1)
      assert_equal "absent 0 0 0", values.fetch([bits, 0, 0, 0])
      assert_equal "invalid 0 0 0", values.fetch([bits, 1, 0, 0])
      assert_equal "denied 0 0 0", values.fetch([bits, 3, 0, 0])
      assert_equal "panic-divzero", values.fetch([bits, 4, 0, 0])
      assert_equal "paid -2 -1 -7", values.fetch([bits, 4, -14, 3])
      assert_equal "paid #{-half} 0 #{-half}", values.fetch([bits, 4, half - 7, -1])
    end
  end

  def test_missing_architecture
    @report["ir"]["widths"].pop
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@report, 123) }
  end

  def test_mutant_must_fail_on_both_targets
    witness = @report["mutants"][0]["amd64"]
    witness["actual"] = witness["expected"]
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@report, 123) }
  end

  def test_fabricated_results_and_batch_hashes
    ["amd64", nil].each do |arch|
      report = Marshal.load(Marshal.dump(@report))
      witness = report["mutants"].first
      witness = witness[arch] if arch
      witness["actual"] = "bad"
      assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(report, 123) }
    end
    %w[stdin stdout program arch].each do |field|
      report = Marshal.load(Marshal.dump(@report))
      report["log"].reverse.find { |entry| entry["arch"] }[field] = "0" * 64
      assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(report, 123) }
    end
  end

  def test_policy_requires_four_executions
    @report["log"].delete_at(@report["log"].index { |e| e["argv"].last == "policy" })
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@report, 123) }
  end
end
