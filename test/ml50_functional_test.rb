# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/ml50_functional"

class ML50FunctionalTest < Minitest::Test
  R = ML50::FunctionalReplay

  def test_demand_and_capture
    data = R.new.run
    rows = data.fetch(:js)
    assert_equal 93, rows.size
    assert_equal 2187, data.dig(:logic, :queries)
    assert_equal 11, data.fetch(:axioms).size
    assert_includes rows, ["capture_2_4", "need", "2", 0]
    assert_includes rows, ["higher_ignore", "strict", "forced", 1]
    assert_includes rows, ["higher_ignore", "need", "42", 0]
    assert_includes rows, ["higher_twice", "name", "42", 2]
    assert_includes rows, ["higher_twice", "need", "42", 1]
    assert_includes rows, ["unused_loop", "strict", "loop", 0]
    assert_includes rows, ["unused_loop", "name", "7", 0]
    %w[higher_ignore higher_unused unused_loop].each do |label|
      mutant = rows.map(&:dup)
      strict = rows.find { |r| r.take(2) == [label, "strict"] }
      mutant.find { |r| r.take(2) == [label, "need"] }[2, 2] = strict.last(2)
      assert_raises(RuntimeError) { R.check_js(rows, mutant) }
    end
  end

  def test_set_order_and_multiplicity_are_distinct
    facts = [0, 1, 2].repeated_permutation(2).to_a
    rows = facts.repeated_permutation(3).flat_map do |graph|
      3.times.map do |x|
        trace = graph.product(graph).filter_map { |(a, b), (c, d)| d if x == a && b == c }
        [graph, x, trace, trace.uniq.sort]
      end
    end
    assert_equal 2187, R.check_paths(rows, rows).fetch(:queries)
    %w[order duplicate set].each do |kind|
      mutant = rows.map(&:dup)
      row = mutant.find { |r| r[2] != r[2].sort && r[2].size > r[3].size }
      case kind
      when "order" then row[2] = row[2].sort
      when "duplicate" then row[2] = row[2].uniq
      when "set" then row[3] = []
      end
      error = assert_raises(RuntimeError) { R.check_paths(rows, mutant) }
      assert_includes error.message, kind == "set" ? "answer set" : "search order"
    end
    assert_raises(RuntimeError) { R.check_paths(rows, []) }
  end
end
