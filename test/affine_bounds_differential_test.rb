# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require_relative "../lib/rails_formal/affine_bounds"

class AffineBoundsDifferentialTest < Minitest::Test
  Family = RailsFormal::AffineBounds
  SIGNS = { "==" => [0], "!=" => [-1, 1], "<" => [-1], "<=" => [-1, 0], ">" => [1], ">=" => [0, 1] }.freeze

  def synthesize(constraints)
    rows = constraints.map.with_index do |(x, op, y), i|
      { "input" => [x], "operator" => op, "output" => y, "polarity" => "to", "evidence_id" => i.to_s }
    end
    Family.synthesize(rows, "affine_bounds", nil)
  end

  def test_agreement_matches_exhaustive_integer_lines
    random = Random.new(419)
    # f(0) and f(1) uniquely determine a line. Their explicit bounds
    # make the independent oracle exhaustive, including negative slopes.
    limits = [0, 1].flat_map { |x| [[x, ">=", -4], [x, "<=", 4]] }
    oracle = (-4..4).to_a.repeated_permutation(2).map { |a, b| [b - a, a] }
    proofs = []
    400.times do |i|
      extra = Array.new(random.rand(1..6)) { [random.rand(-5..5), SIGNS.keys.sample(random: random), random.rand(-8..8)] }
      fits = oracle.select do |m, b|
        extra.all? { |x, op, y| SIGNS.fetch(op).include?((m * x + b) <=> y) }
      end
      doc = synthesize(limits + extra)
      lines = doc["candidates"].map { |row| row["coefficients"] }
      assert_equal fits.empty?, lines.empty?, extra.inspect
      assert_empty lines - fits
      assert_operator lines.size, :<=, 3
      (-7..7).each do |x|
        possible = fits.map { |m, b| m * x + b }.uniq
        actual = lines.map { |m, b| m * x + b }.uniq
        assert_equal [possible.size, 2].min, [actual.size, 2].min, [extra, x].inspect
      end
      next if proofs.size >= 30 || doc["status"] == "contradictory_expectations"

      proofs << "namespace Trial#{i}\n#{Family.lean_source(doc)}end Trial#{i}"
    end
    output, status = Open3.capture2e("lean", "--stdin", stdin_data: proofs.join("\n"))
    assert status.success?, output.lines.grep(/error/).first(4).join
    refute_match(/sorryAx/, output)
  end

  def test_third_witness_when_first_two_meet_and_unbounded_coefficients
    doc = synthesize([[0, ">=", 1_000_000_000_000], [0, "<=", 1_000_000_000_010], [1, "!=", 1_000_000_000_000]])
    assert_equal "candidates_generated", doc["status"]
    [-100, 0, 1, 100].each do |x|
      values = Family.evaluators(doc).map { |e| e["eval"].call([x]) }
      assert_operator values.uniq.size, :>=, 2
    end
  end

  def test_lean_rejects_a_missing_witness_at_the_crossing
    doc = synthesize([[2, ">=", 3]])
    assert_equal 3, doc["candidates"].size
    results = Family.evaluators(doc).map { |e| e["eval"].call([2]) }
    assert_equal results[0], results[1]
    refute_equal results[0], results[2]
    out, status = Open3.capture2e("lean", "--stdin", stdin_data: Family.lean_source(doc))
    assert status.success?, out
    doc["candidates"].pop
    invalid, status = Open3.capture2e("lean", "--stdin", stdin_data: Family.lean_source(doc))
    refute status.success?, invalid
    assert_match(/omega could not prove/, invalid)
  end
end
