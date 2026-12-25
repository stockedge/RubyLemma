# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/ml50/profile_evidence"

class ML50PhpTest < Minitest::Test
  def setup
    @report = JSON.parse(File.read(File.expand_path("../audit/ml50-php-122.json", __dir__)))
  end

  def test_php_type_and_key_boundaries
    ML50::ProfileEvidence.validate_domain!(@report, 122)
    results = @report.fetch("inputs").zip(@report.fetch("expected")).to_h
    assert_equal "1:1 missing", results.fetch([0, nil, 1])
    assert_equal "1:0 revoked", results.fetch([0, 0, 1])
    assert_equal "0:0 revoked", results.fetch([0, "0", 1])
    assert_equal "1:0 denied", results.fetch([0, "", 1])
    assert_equal "0:0 denied", results.fetch([0, "1", 1])
    assert_equal "0:0 paid:7", results.fetch([0, 1, "1"])
    assert_equal "0:0 paid:11", results.fetch([0, 1, "01"])
    assert_equal "0:0 unpriced", results.fetch([0, 1, "+1"])
    ["10", 10.0, true, nil].each do |base|
      assert_equal "0:0 type-error", results.fetch([base, 1, 1])
    end
    assert_equal "0:0 paid:9223372036854775807", results.fetch([2**63 - 8, 1, 1])
    assert_equal "0:0 overflow", results.fetch([2**63 - 7, 1, 1])
  end

  def test_bad_agreement_cannot_override_null_comparison
    i = @report["inputs"].index([0, 0, 1])
    [@report["expected"], *@report["observations"].values].each { |lane| lane[i] = "0:0 revoked" }
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@report, 122) }
  end

  def test_parser_statement_offsets
    source = File.read(File.expand_path("fixtures/ml50/php122/fee.php", __dir__)).gsub("\r\n", "\n")
    nodes = @report.fetch("ir").fetch("nodes")
    assert_equal 8, nodes.size
    nodes.each do |stmt|
      a, b = stmt.fetch("span")
      assert_equal stmt.fetch("source"), source.byteslice(a...b)
    end
  end

  def test_reject_changed_php_compiler_inputs_and_observations
    [
      ->(r) { r["compiler"]["packages"].clear },
      ->(r) { r["inputs"].reverse! },
      ->(r) { r["invalid"].reverse! },
      ->(r) { r["rejected"][0] = "0" * 64 },
      ->(r) { r["mutants"][0]["actual"] = "bad" },
      ->(r) { r["mutants"].reverse! },
      ->(r) { r["log"][0]["stdout"] = "0" * 64 },
      ->(r) { r["log"][2]["stdout"] = r["log"][3]["stdout"] },
      ->(r) { r["log"][3]["exit"] = 1 },
      ->(r) { r["reverse"] << " " }
    ].each do |edit|
      candidate = JSON.parse(JSON.generate(@report))
      edit.call(candidate)
      assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(candidate, 122) }
    end
  end
end
