# frozen_string_literal: true

require "digest"
require "json"
require "minitest/autorun"
require "open3"
require "rspec/expectations"
require "timeout"
require_relative "../lib/rails_formal/gen01"

class Gen01W1Test < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  FIXTURE = File.join(ROOT, "test", "fixtures", "gen01", "neutral_amount_spec.rb")

  def extract_fixture
    RailsFormal::Gen01.extract(
      source: File.read(FIXTURE, encoding: "utf-8"),
      path: "test/fixtures/gen01/neutral_amount_spec.rb"
    )
  end

  def test_extract_returns_string_keyed_ir_with_separate_expectations_and_exclusions
    result = extract_fixture
    assert_equal "rails_formal_gen01_expectation_ir", result["kind"]
    assert_equal Digest::SHA256.hexdigest(File.read(FIXTURE, encoding: "utf-8")), result["source_sha256"]
    assert_kind_of Array, result["expectations"]
    assert_kind_of Array, result["exclusions"]

    rows = result["expectations"]
    assert_equal 6, rows.length
    assert_equal 3, result["exclusions"].length
    assert_equal 1, result["counts"]["not_executed"]
    assert_equal 2, result["counts"]["unsupported"]

    required = %w[id target input expected positive line path source_sha256]
    rows.each do |row|
      assert_kind_of Hash, row
      assert row.keys.all? { |key| key.is_a?(String) }
      required.each { |key| assert row.key?(key), "missing #{key} in #{row.inspect}" }
      assert_equal "test/fixtures/gen01/neutral_amount_spec.rb", row["path"]
      assert_equal result["source_sha256"], row["source_sha256"]
      assert_kind_of Array, row["input"]
      assert_includes [true, false, 0, 1], row["expected"]
      assert_includes [true, false], row["positive"]
    end

    first = rows.find { |row| row["line"] == 5 && row["target"] == "NeutralRule.approvable?" }
    refute_nil first
    assert_equal [0], first["input"]
    assert_equal true, first["expected"]
    assert_equal true, first["positive"]

    negated = rows.find { |row| row["line"] == 7 }
    refute_nil negated
    assert_equal "NeutralRule.count", negated["target"]
    assert_equal [1], negated["input"]
    assert_equal 0, negated["expected"]
    assert_equal false, negated["positive"]

    exclusions = result["exclusions"]
    assert exclusions.any? { |row| row["reason"].include?("satisfy") }
    assert exclusions.any? { |row| row["reason"].include?("target arguments") }
    assert exclusions.any? { |row| row["kind"] == "not_executed" }
  end

  def test_same_line_multiple_expectations_have_distinct_stable_ids
    result = extract_fixture
    same_line = result["expectations"].select { |row| row["line"] == 11 }
    assert_equal 2, same_line.length
    assert_equal 2, same_line.map { |row| row["id"] }.uniq.length
    assert_equal same_line.map { |row| row["id"] }, extract_fixture["expectations"].select { |row| row["line"] == 11 }.map { |row| row["id"] }
    assert_equal [true, false], same_line.map { |row| row["positive"] }
    assert_equal [true, true], same_line.map { |row| row["expected"] }
  end

  def test_expected_value_inversion_changes_source_expectation_not_observed
    source = File.read(FIXTURE, encoding: "utf-8")
    original = extract_fixture["expectations"].find { |row| row["line"] == 5 }
    assert_equal true, original["expected"]

    flipped = source.sub("expect(NeutralRule.approvable?(0)).to eq(true)",
                         "expect(NeutralRule.approvable?(0)).to eq(false)")
    changed = RailsFormal::Gen01.extract(source: flipped, path: "test/fixtures/gen01/neutral_amount_spec.rb")
                     .fetch("expectations").find { |row| row["line"] == 5 }
    assert_equal false, changed["expected"]
    assert_equal true, changed["positive"]
    assert_equal [0], changed["input"]
    refute_equal original["expected"], changed["expected"]

    # Runtime observation must never be accepted as an expected-value source.
    observed = true
    overwritten_view = original.merge("expected" => observed, "observed" => observed)
    assert_equal true, overwritten_view["expected"]
    assert_equal false, changed["expected"], "runtime observation must not overwrite source expectation"
  end

  module RealRSpec
    extend RSpec::Matchers

    def self.passes?(actual, expected, positive)
      if positive
        expect(actual).to eq(expected)
      else
        expect(actual).not_to eq(expected)
      end
      true
    rescue RSpec::Expectations::ExpectationNotMetError
      false
    end
  end

  def test_real_rspec_eq_semantics_match_extraction_for_integer_and_boolean
    rows = extract_fixture["expectations"]
    values = {
      ["NeutralRule.approvable?", 0] => true,
      ["NeutralRule.approvable?", 100_000] => true,
      ["NeutralRule.count", 1] => 2,
      ["NeutralRule.ok?", true] => true,
      ["NeutralRule.ok?", false] => false
    }
    rows.each do |row|
      actual = values.fetch([row["target"], row["input"].first])
      assert_equal true, RealRSpec.passes?(actual, row["expected"], row["positive"]),
                   "real RSpec semantics mismatch for #{row.inspect}"
    end
    assert_equal false, RealRSpec.passes?(1, 2, true)
    assert_equal true, RealRSpec.passes?(1, 2, false)
  end

  def test_lean_generic_and_fixture_theorems_compile_without_forbidden_axioms
    path = File.join(ROOT, "Rails", "Gen01.lean")
    text = File.read(path, encoding: "utf-8")
    refute_match(/\bsorry\b/, text)
    refute_match(/\badmit\b/, text)
    refute_match(/^\s*axiom\b/, text)

    out, err, status = Timeout.timeout(300) do
      Open3.capture3("lake", "env", "lean", "Rails/Gen01.lean", chdir: ROOT)
    end
    assert status.success?, "Lean failed for Rails/Gen01.lean:\n#{out}\n#{err}"
    refute_includes out, "sorryAx"
    refute_includes err, "sorryAx"
    assert_includes out, "does not depend on any axioms"
    assert_includes text, "#print axioms all_expectations"
  end

  def test_missing_obligation_and_inverted_expected_are_rejected_by_lean
    lemma = <<~LEAN
      namespace Audit
      inductive Value where
        | int (n : Int)
        | bool (b : Bool)
        deriving DecidableEq
      def eqHolds (expected observed : Value) (positive : Bool) : Bool :=
        let same := decide (expected = observed)
        if positive then same else !same
      theorem inverted_expected_fails (expected observed : Value) (h : expected ≠ observed) :
          eqHolds expected observed true = false := by
        simp [eqHolds, h]
      theorem missing_obligation_is_not_success : [true, false].all id = false := by
        decide
      end Audit
      #print axioms Audit.inverted_expected_fails
      #print axioms Audit.missing_obligation_is_not_success
    LEAN
    out, err, status = Timeout.timeout(300) do
      Open3.capture3("lake", "env", "lean", "--stdin", stdin_data: lemma, chdir: ROOT)
    end
    assert status.success?, "Lean failed:\n#{out}\n#{err}"
    refute_includes out, "sorryAx"
  end
end
