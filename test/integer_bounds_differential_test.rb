# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/integer_bounds"

class IntegerBoundsDifferentialTest < Minitest::Test
  def test_intersections_and_witnesses_agree_with_enumerated_outputs
    random = Random.new(283)
    comparisons = { "==" => [0], "<" => [-1], "<=" => [-1, 0], ">" => [1], ">=" => [0, 1] }
    family = RailsFormal::IntegerBounds
    400.times do |trial|
      rows = Array.new(random.rand(1..6)) do |i|
        { "input" => [4], "operator" => comparisons.keys.sample(random: random), "output" => random.rand(-8..8),
          "polarity" => "to", "evidence_id" => i.to_s }
      end
      expected = (-11..11).select do |x|
        rows.all? { |r| comparisons.fetch(r["operator"]).include?(x <=> r["output"]) }
      end
      doc = family.synthesize(rows, "bounds", nil)
      if expected.empty?
        assert_equal "contradictory_expectations", doc["status"], "trial #{trial}"
        assert_empty family.evaluators(doc)
        next
      end

      interval = doc.fetch("intervals").first
      assert_equal expected, ((interval["lower"] || -11)..(interval["upper"] || 11)).to_a
      answers = family.evaluators(doc).map { |c| c["eval"].call([4]) }
      assert_empty answers - expected
      assert_equal [expected.size, 2].min, answers.uniq.size
      assert_equal expected.size > 1, family.distinguish(doc)["status"] == "distinguishing_input_found"
      refute family.applicable?(doc, [5])
    end
  end

  def test_all_subsets_of_seven_exclusions_with_open_or_bounded_ends
    family = RailsFormal::IntegerBounds
    [nil, -3].product([nil, 3]).each do |lo, hi|
      128.times do |mask|
        excluded = (-3..3).select { |k| mask[k + 3] == 1 }
        constraints = excluded.map { |x| ["!=", x] }
        constraints << [">=", lo] if lo
        constraints << ["<=", hi] if hi
        next if constraints.empty?

        rows = constraints.map.with_index do |(op, n), i|
          { "input" => [0], "operator" => op, "output" => n, "polarity" => "to", "evidence_id" => i.to_s }
        end
        doc = family.synthesize(rows, "bounds", nil)
        expected = ((lo || -6)..(hi || 6)).to_a - excluded
        if expected.empty?
          assert_equal "contradictory_expectations", doc["status"]
          next
        end
        interval = doc.fetch("intervals").first
        assert_equal expected, (-6..6).select { |value| family.accepts?(interval, value) }
        values = family.evaluators(doc).map { |c| c["eval"].call([0]) }
        assert_empty values - expected
        assert_equal [2, expected.size].min, values.uniq.size
        assert_equal expected.size > 1, family.distinguish(doc)["status"] == "distinguishing_input_found"
      end
    end
  end

  def test_lean_rejects_a_removed_hole_even_when_both_witnesses_still_fit
    require "open3"
    family = RailsFormal::IntegerBounds
    rows = [[">=", -3], ["<", 5], ["!=", 0]].map.with_index do |(operator, value), i|
      { "input" => [-3, 2], "operator" => operator, "output" => value, "polarity" => "to", "evidence_id" => i.to_s }
    end
    doc = family.synthesize(rows, "bounds", nil)
    valid, status = Open3.capture2e("lean", "--stdin", stdin_data: family.lean_source(doc))
    assert status.success?, valid
    assert_equal [-3, 4], doc["candidates"].map { |c| c["outputs"].first }
    doc["intervals"].first["excluded"].clear
    invalid, status = Open3.capture2e("lean", "--stdin", stdin_data: family.lean_source(doc))
    refute status.success?, invalid
    assert_match(/error:/, invalid)
  end
end
