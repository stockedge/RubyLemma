# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/ml50/profile_evidence"

class ML50AdaTest < Minitest::Test
  def setup
    @data = JSON.parse(File.read(File.expand_path("../audit/ml50-ada-130.json", __dir__)))
  end

  def test_conversion_precedes_precondition_and_modular_addition
    ML50::ProfileEvidence.validate_domain!(@data, 130)
    cases = @data.fetch("inputs").zip(@data.fetch("expected")).to_h
    assert_equal "Constraint_Error", cases.fetch([-1, 0, 255])
    assert_equal "Constraint_Error", cases.fetch([1001, 0, 255])
    assert_equal "Constraint_Error", cases.fetch([0, 0, 256])
    assert_equal "Assertion_Error", cases.fetch([0, 0, 255])
    assert_equal "FALSE 0", cases.fetch([0, 1, 255])
    assert_equal "TRUE 255", cases.fetch([1000, 1000, 254])
    assert_equal "FALSE 1", cases.fetch([501, 500, 0])
    assert_equal "TRUE 1", cases.fetch([500, 500, 0])
    post = @data.fetch("mutants").find { |m| m.fetch("change").first == "(Requested <= Limit" }
    assert_equal "Assertion_Error", post.fetch("actual")
    assert_equal "TRUE 1", post.fetch("expected")
  end

  def test_typed_source_spans
    lines = File.readlines(File.join(__dir__, "fixtures/ml50/ada130/approval.adb"), chomp: true)
    nodes = @data.fetch("ir").fetch("nodes")
    assert_equal %w[subtype modular signature pre post body request limit next call], nodes.map { |n| n.fetch("kind") }
    nodes.each do |node|
      row, first, last = node.fetch("span")
      assert_equal node.fetch("text"), lines.fetch(row - 1)[(first - 1)...last]
    end
  end

  def test_wrong_exception_despite_agreement
    i = @data["inputs"].index([0, 0, 256])
    [@data["expected"], *@data["observations"].values].each { |lane| lane[i] = "Assertion_Error" }
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@data, 130) }
  end

  def test_missing_optimized_regeneration
    @data["observations"].delete("reverse_O2")
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@data, 130) }
  end

  def test_fabricated_witness_and_native_digest
    @data.fetch("mutants").each do |mutant|
      original = mutant.fetch("actual")
      mutant["actual"] = "fabricated"
      assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@data, 130) }
      mutant["actual"] = original
    end
    @data["log"][1]["stdout"] = "0" * 64
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@data, 130) }
  end

  def test_wrong_modulus
    @data["ir"]["plan"][2] = 255
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@data, 130) }
  end
end
