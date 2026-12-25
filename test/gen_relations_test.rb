# frozen_string_literal: true

require "digest"
require "minitest/autorun"
require "rspec/expectations"
require_relative "../lib/rails_formal/gen_relations"

class GenRelationsTest < Minitest::Test
  SOURCE = <<~SPEC
    RSpec.describe "Calc relations" do
      it "extracts all supported relation forms" do
        expect(Calc.value(1)).to be >= 3
        expect(Calc.value(2)).to be > 4
        expect(Calc.value(3)).to be <= 5
        expect(Calc.value(4)).to be < 6
        expect(Calc.value(5)).not_to be >= 7
        expect(Calc.value(6)).to_not be < -8
        expect(Calc.value(7)).to be_between(10, 20).inclusive
        expect(Calc.value(8)).not_to be_between(-20, -10).exclusive
        expect(Calc.value(9)).to be_positive
        expect(Calc.value(10)).to be_negative
        expect(Calc.value(11)).to be_zero
        expect(Calc.value(12)).not_to be_zero
      end
    end
  SPEC

  def extract(source, path = "spec/calc_spec.rb")
    RailsFormal::GenRelations.extract(source: source, path: path)
  end

  def test_extracts_string_keyed_rows_for_every_supported_relation
    result = extract(SOURCE)
    assert_equal Digest::SHA256.hexdigest(SOURCE), result["source_sha256"]
    assert_equal "spec/calc_spec.rb", result["path"]
    assert result.keys.all? { |key| key.is_a?(String) }
    assert_kind_of Array, result["expectations"]
    assert_kind_of Array, result["exclusions"]
    assert_equal 12, result["expectations"].length
    assert_empty result["exclusions"]
    assert_equal "extracted", result["status"]

    expected = {
      1 => [3, "ge", nil, true],
      2 => [4, "gt", nil, true],
      3 => [5, "le", nil, true],
      4 => [6, "lt", nil, true],
      5 => [7, "ge", nil, false],
      6 => [-8, "lt", nil, false],
      7 => [10, "between_inclusive", 20, true],
      8 => [-20, "between_exclusive", -10, false],
      9 => [0, "gt", nil, true],
      10 => [0, "lt", nil, true],
      11 => [0, "eq", nil, true],
      12 => [0, "eq", nil, false]
    }
    result["expectations"].each do |row|
      assert row.keys.all? { |key| key.is_a?(String) }
      input = row.fetch("input").first
      bound, relation, upper, positive = expected.fetch(input)
      assert_equal "Calc.value", row["target"]
      assert_equal bound, row["expected"], "input #{input}"
      assert_equal relation, row["relation"], "input #{input}"
      upper.nil? ? assert_nil(row["upper"], "input #{input}") : assert_equal(upper, row["upper"], "input #{input}")
      assert_equal positive, row["positive"], "input #{input}"
      assert_equal "spec/calc_spec.rb", row["path"]
      assert_equal Digest::SHA256.hexdigest(SOURCE), row["source_sha256"]
      assert_kind_of Integer, row["line"]
      refute_nil row["id"]
    end
  end

  def test_rejects_dynamic_unsafe_and_non_standalone_forms
    source = <<~SPEC
      RSpec.describe "Unsafe" do
        it "dynamic target" do
          value = 1
          expect(Calc.value(value)).to be > 3
        end
        it "dynamic bound" do
          limit = 3
          expect(Calc.value(1)).to be > limit
          expect(Calc.value(2)).to be_between(1, limit).inclusive
        end
        it "boolean bound" do
          expect(Calc.value(3)).to be > true
        end
        it "conditional" do
          expect(Calc.value(4)).to be > 3 if true
        end
        it "holistic matcher" do
          expect(Calc.value(5)).to satisfy { |x| x > 3 }
        end
        it "expect block" do
          expect { Calc.value(6) }.to be > 3
        end
        specify("not it") { expect(Calc.value(7)).to be > 3 }
        example("not it") { expect(Calc.value(8)).to be > 3 }
        xit("skipped") { expect(Calc.value(9)).to be > 3 }
        it("pending", skip: true) { expect(Calc.value(10)).to be > 3 }
        it "pending body" do
          pending "later"
          expect(Calc.value(11)).to be > 3
        end
        it "still extracts the safe one" do
          expect(Calc.value(12)).to be > 3
        end
      end
    SPEC
    result = extract(source)
    assert_equal [[12]], result["expectations"].map { |row| row["input"] }
    assert_equal "partial", result["status"]
    refute_empty result["exclusions"]
    assert result["exclusions"].all? { |row| row.keys.all? { |key| key.is_a?(String) } }
    assert result["exclusions"].any? { |row| row["kind"] == "not_executed" }
    assert result["exclusions"].any? { |row| row["reason"].include?("satisfy") }
    assert result["exclusions"].any? { |row| row["reason"].match?(/bound|dynamic|unsupported/i) }
  end

  def test_unconditional_it_is_required_and_mixed_result_is_partial
    source = <<~SPEC
      RSpec.describe "Control flow" do
        it "conditional inside example" do
          if flag
            expect(Calc.value(1)).to be >= 0
          end
        end
        it "safe" do
          expect(Calc.value(2)).to be >= 0
        end
      end
    SPEC
    result = extract(source)
    assert_equal [[2]], result["expectations"].map { |row| row["input"] }
    assert_equal "partial", result["status"]
    assert_equal 1, result["exclusions"].length
    assert_equal 4, result["exclusions"].first["line"]
  end

  def test_be_zero_rewrites_to_eq_without_changing_the_target
    source = <<~SPEC
      RSpec.describe "Zero" do
        it "zero" do
          expect(Calc.zero?(1, true)).to be_zero
          expect(Calc.zero?(2, false)).not_to be_zero
        end
      end
    SPEC
    rows = extract(source)["expectations"]
    assert_equal 2, rows.length
    assert_equal [[1, true], [2, false]], rows.map { |row| row["input"] }
    assert_equal ["Calc.zero?", "Calc.zero?"], rows.map { |row| row["target"] }
    assert_equal [0, 0], rows.map { |row| row["expected"] }
    assert_equal %w[eq eq], rows.map { |row| row["relation"] }
    assert_equal [true, false], rows.map { |row| row["positive"] }
  end

  def test_parse_errors_are_blocked_with_string_keyed_exclusion
    result = extract("RSpec.describe do; it { expect(X.f(1)).to be >= ; end; end")
    assert_empty result["expectations"]
    assert_equal "blocked", result["status"]
    assert_equal "unsupported", result["exclusions"].first["kind"]
    assert_includes result["exclusions"].first["reason"], "parse_error"
  end

  module RealRSpec
    extend RSpec::Matchers

    def self.matcher_for(row)
      case row["relation"]
      when "gt" then be > row["expected"]
      when "ge" then be >= row["expected"]
      when "lt" then be < row["expected"]
      when "le" then be <= row["expected"]
      when "between_inclusive" then be_between(row["expected"], row["upper"]).inclusive
      when "between_exclusive" then be_between(row["expected"], row["upper"]).exclusive
      when "eq" then eq(row["expected"])
      else raise ArgumentError, "unknown relation #{row["relation"].inspect}"
      end
    end

    def self.passes?(actual, row)
      matcher = matcher_for(row)
      if row["positive"]
        expect(actual).to matcher
      else
        expect(actual).not_to matcher
      end
      true
    rescue RSpec::Expectations::ExpectationNotMetError
      false
    end
  end

  def test_real_rspec_semantics_agree_with_extracted_rows_for_positive_and_negative
    rows = extract(SOURCE)["expectations"].to_h { |row| [row["input"].first, row] }
    cases = {
      1 => [[3, true], [2, false]],
      2 => [[5, true], [4, false]],
      3 => [[5, true], [6, false]],
      4 => [[5, true], [6, false]],
      5 => [[6, true], [8, false]],
      6 => [[-8, true], [-9, false]],
      7 => [[10, true], [20, true], [9, false], [21, false]],
      8 => [[-20, true], [-10, true], [-19, false], [-11, false]],
      9 => [[1, true], [0, false]],
      10 => [[-1, true], [0, false]],
      11 => [[0, true], [1, false]],
      12 => [[1, true], [0, false]]
    }
    cases.each do |input, values|
      row = rows.fetch(input)
      values.each do |actual, expected_pass|
        assert_equal expected_pass, RealRSpec.passes?(actual, row),
                     "RSpec mismatch for input #{input}, actual #{actual}, row #{row.inspect}"
      end
    end
    assert_equal false, RealRSpec.passes?(2, rows.fetch(1))
    assert_equal true, RealRSpec.passes?(2, rows.fetch(5))
  end
end
