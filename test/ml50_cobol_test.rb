# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/ml50/profile_evidence"

class ML50CobolTest < Minitest::Test
  def setup
    @data = JSON.parse(File.read(File.expand_path("../audit/ml50-cobol-128.json", __dir__)))
  end

  def test_signed_ties_and_distinct_size_error_thresholds
    ML50::ProfileEvidence.validate_domain!(@data, 128)
    values = @data.fetch("inputs").zip(@data.fetch("expected")).to_h
    assert_equal "+000.10 0 +000.11 0", values.fetch(10)
    assert_equal "-000.10 0 -000.11 0", values.fetch(-10)
    assert_equal "+999.98 0 +999.99 0", values.fetch(95237)
    assert_equal "-999.99 0 +007.77 1", values.fetch(-95238)
    assert_equal "+999.99 0 +007.77 1", values.fetch(95238)
    assert_equal "+007.77 1 +007.77 1", values.fetch(95239)
    assert_equal "+007.77 1 +007.77 1", values.fetch(-999999)
    assert_equal 2, @data.fetch("reverse").scan("* 1.05 / 100").length
  end

  def test_storage_and_source_locations
    lines = File.readlines(File.join(__dir__, "fixtures/ml50/cobol128/invoice.cob"), chomp: true)
    @data.fetch("ir").fetch("symbols").each do |name, symbol|
      row, first, last = symbol.fetch("span")
      usage = symbol.fetch("packed") ? " comp-3" : ""
      assert_equal "01 #{name} pic #{symbol.fetch('pic')}#{usage}.", lines.fetch(row - 1)[(first - 1)...last]
    end
    @data["ir"]["computes"].each do |expr|
      row, first, finish, last = expr.fetch("span")
      assert_equal "compute #{expr.fetch('target')}", lines.fetch(row - 1)[(first - 1)..].split.take(2).join(" ")
      assert_equal "end-compute", lines.fetch(finish - 1)[0...last].strip
    end
  end

  def test_missing_handler_wraps_and_cleared_flag_preserves_destination
    assert_equal "+000.00 0", ML50::CobolEvidence.cell(-95_238, true, 4)
    assert_equal "+007.77 0", ML50::CobolEvidence.cell(95_239, false, 5)
    assert_equal "+007.76 1", ML50::CobolEvidence.cell(95_238, true, 6)
    assert_equal "-999.99 0", ML50::CobolEvidence.cell(-95_238, false, 6)
  end

  def test_fabricated_mutations
    @data.fetch("mutants").each do |mutant|
      original = mutant["actual"]
      mutant["actual"] = "fabricated"
      assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@data, 128) }
      mutant["actual"] = original
    end
  end

  def test_truncated_enumeration
    @data["exhaustive"]["count"] -= 1
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@data, 128) }
  end

  def test_agreement_cannot_hide_lost_size_error
    i = @data["inputs"].index(95238)
    [@data["expected"], *@data["observations"].values].each { |lane| lane[i] = "+999.99 0 +000.00 0" }
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@data, 128) }
  end

  def test_changed_regeneration
    @data["reverse"].gsub!("1.05", "1.5")
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@data, 128) }
  end
end
