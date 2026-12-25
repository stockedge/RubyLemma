# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/ml50/profile_evidence"

class ML50KotlinTest < Minitest::Test
  def setup
    @data = JSON.parse(File.read(File.expand_path("../audit/ml50-kotlin-137.json", __dir__)))
  end

  def test_reject_fabricated_mutant_or_replay_output
    @data.fetch("mutants").each_with_index do |mutant, i|
      original = mutant["actual"]
      mutant["actual"] = "fabricated"
      assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@data, 137) }
      mutant["actual"] = original
      entry = @data.fetch("log").fetch(7 + 2 * i)
      digest = entry["stdout"]
      entry["stdout"] = "0" * 64
      assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@data, 137) }
      entry["stdout"] = digest
    end
  end

  def test_wrapping_score_and_dispatch
    ML50::ProfileEvidence.validate_domain!(@data, 137)
    cases = @data.fetch("inputs").zip(@data.fetch("expected")).to_h
    assert_equal "missing", cases.fetch(["null", 2**31 - 1])
    assert_equal "0 true", cases.fetch(["on", -1])
    assert_equal "0 false", cases.fetch(["off", -1])
    assert_equal "-2147483648 false", cases.fetch(["on", 2**31 - 1])
    assert_equal "-2147483648 true", cases.fetch(["admin", 2**31 - 10])
    assert_equal "2147483647 false", cases.fetch(["guest", -2**31])
  end

  def test_nodes
    lines = File.readlines(File.join(__dir__, "fixtures/ml50/kotlin137/Policy.kt"), chomp: true)
    @data["ir"]["nodes"].each do |node|
      row, first, last = node.fetch("span")
      assert_equal node.fetch("text"), lines.fetch(row - 1)[(first - 1)...last]
    end
  end

  def test_omitted_virtual_call
    @data["ir"]["bytecode"].gsub!("invokevirtual", "invokestatic")
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@data, 137) }
  end

  def test_missing_safe_call
    @data["ir"]["typed"].gsub!("origin=SAFE_CALL", "origin=null")
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@data, 137) }
  end

  def test_unanimous_wrong_reader_result
    i = @data["inputs"].index(["off", -1])
    [@data["expected"], *@data["observations"].values].each { |lane| lane[i] = "0 true" }
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@data, 137) }
  end
end
