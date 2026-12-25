# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/ml50/profile_evidence"

class ML50PerlTest < Minitest::Test
  def setup
    @data = JSON.parse(File.read(File.expand_path("../audit/ml50-perl-127.json", __dir__)))
  end

  def test_all_mutations_and_native_outputs_are_verified
    @data.fetch("mutants").each do |mutant|
      original = mutant["actual"]
      mutant["actual"] = "fabricated"
      assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@data, 127) }
      mutant["actual"] = original
    end
    [0, 2, 3].each do |index|
      entry = @data.fetch("log").fetch(index)
      original = entry["stdout"]
      entry["stdout"] = "0" * 64
      assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@data, 127) }
      entry["stdout"] = original
    end
  end

  def test_context_truth_coercion_and_warnings
    ML50::ProfileEvidence.validate_domain!(@data, 127)
    cases = @data.fetch("inputs").zip(@data.fetch("expected")).to_h
    assert_equal "1|4|1,1,1,0|0|0|void", cases.fetch(["0", 0])
    assert_equal "0|4|0,0,1,1|0|0|void", cases.fetch(["00", 0])
    assert_equal "0|4|0,0,1,1|1|1|void", cases.fetch(["1x", 1])
    assert_equal "0|4|0,0,0,0|1|1|void", cases.fetch(["", -42])
    assert_equal "_|0||0|0|void", cases.fetch([nil, 1])
    assert_equal "1|4|1,1,1,1|0|0|void", cases.fetch(["9007199254740993", 9_007_199_254_740_993])
  end

  def test_ppi_locations
    lines = File.readlines(File.join(__dir__, "fixtures/ml50/perl127/validate.pl"))
    @data.fetch("ir").fetch("nodes").each do |node|
      line, column = node.fetch("span")
      token = node.fetch("text")
      assert_equal token, lines.fetch(line - 1)[column - 1, token.length]
    end
  end

  def test_missing_list_context
    @data["ir"]["contexts"].delete("list")
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@data, 127) }
  end

  def test_agreement_cannot_hide_missing_warnings
    i = @data["inputs"].index(["1x", 1])
    [@data["expected"], *@data["observations"].values].each { |lane| lane[i] = "0|4|0,0,1,1|0|0|void" }
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@data, 127) }
  end
end
