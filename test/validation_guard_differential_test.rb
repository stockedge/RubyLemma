# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/validation_guard"

class ValidationGuardDifferentialTest < Minitest::Test
  Guard = RailsFormal::ValidationGuard
  SIGNS = { ">" => [1], ">=" => [0, 1], "==" => [0], "!=" => [-1, 1],
            "<" => [-1], "<=" => [-1, 0] }.freeze

  def test_integer_conjunctions_against_exhaustive_order_cells
    random = Random.new(901)
    300.times do
      conditions = Array.new(random.rand(1..6)) do
        { "operator" => SIGNS.keys.sample(random: random), "bound" => random.rand(-10..10) }
      end
      guard = { "when" => { "x" => conditions } }
      oracle = (-11..11).to_h do |x|
        [x, conditions.all? { |test| SIGNS.fetch(test["operator"]).include?(x <=> test["bound"]) }]
      end
      assert_equal oracle.value?(true), Guard.satisfiable?(guard), conditions.inspect
      oracle.each { |x, expected| assert_equal expected, Guard.matches?(guard, { "x" => x }) }
      inputs = Guard.inputs(guard, { "x" => 0 })
      if oracle.value?(true)
        assert oracle.fetch(inputs.first.fetch("x"))
        assert_equal oracle.values.uniq.sort_by(&:to_s), inputs.map { |row| oracle.fetch(row["x"]) }.uniq.sort_by(&:to_s)
      else
        assert_empty inputs
      end
    end
  end

  def test_three_columns_represent_all_orderings_including_ties_and_constants
    expr = { "or" => [
      { "and" => [{ "columns" => %w[a b], "operator" => "<=" }, { "columns" => %w[b c], "operator" => ">" }] },
      { "and" => [{ "literal" => { "a" => [{ "operator" => "<", "bound" => -1 }] } },
                   { "literal" => { "c" => 2 } }] }
    ] }
    signature = ->(a, b, c) { [a, b, c, -1, 2].combination(2).map { |x, y| x <=> y } }
    expected = (-5..6).to_a.repeated_permutation(3).map { |tuple| signature.call(*tuple) }.uniq
    actual = RailsFormal::GuardExpression.points(expr).map do |point|
      a, b, c = point.values_at("a", "b", "c")
      assert_equal (a <= b && b > c) || (a < -1 && c == 2), RailsFormal::GuardExpression.evaluate(expr, point)
      signature.call(a, b, c)
    end
    assert_equal expected.sort, actual.uniq.sort
  end

  def test_large_chain_covers_every_adjacent_order_including_ties
    keys = %w[a b c d e f g h]
    atoms = keys.each_cons(2).map { |pair| { "columns" => pair, "operator" => "<" } }
    expr = atoms.reduce { |a, b| { "and" => [a, b] } }
    points = RailsFormal::GuardExpression.points(expr)
    assert_equal 3**7, points.length
    orders = points.map { |p| p.values_at(*keys).each_cons(2).map { |a, b| a <=> b } }
    assert_equal [-1, 0, 1].repeated_permutation(7).to_a, orders.sort
  end

  def test_cycle_preserves_feasible_comparisons_and_literal_boundaries
    pairs = [%w[a b], %w[b c], %w[c d], %w[d a]]
    atoms = pairs.map { |pair| { "columns" => pair, "operator" => ">" } }
    atoms << { "literal" => { "c" => 2 } }
    expr = atoms.reduce { |a, b| { "or" => [a, b] } }
    expected = (-2..6).to_a.repeated_permutation(4).map do |a, b, c, d|
      [a <=> b, b <=> c, c <=> d, d <=> a, c <=> 2]
    end.uniq
    points = RailsFormal::GuardExpression.points(expr)
    actual = points.map do |point|
      pairs.map { |left, right| point[left] <=> point[right] } + [point["c"] <=> 2]
    end
    assert_equal expected.size, actual.size
    assert_equal expected.sort, actual.sort
  end

  def test_typed_conditional_values_match_ruby_truthiness_and_keep_legacy_bool_rows
    integer_guard = {
      "when" => { "units" => [{ "operator" => ">", "bound" => 4 }] },
      "conditions" => [{ "attribute" => "mode", "truthy" => true,
                          "falsey_value" => nil, "truthy_value" => 0 }]
    }
    assert Guard.matches?(integer_guard, { "units" => 5, "mode" => 0 })
    refute Guard.matches?(integer_guard, { "units" => 5, "mode" => nil })
    inputs = Guard.inputs(integer_guard, { "units" => 5, "mode" => nil })
    assert_includes inputs, { "units" => 5, "mode" => 0 }
    assert_includes inputs, { "units" => 5, "mode" => nil }

    string_guard = {
      "when" => { "units" => [{ "operator" => ">", "bound" => 4 }] },
      "conditions" => [{ "attribute" => "mode", "truthy" => true,
                          "falsey_value" => nil, "truthy_value" => "" }]
    }
    assert Guard.matches?(string_guard, { "units" => 5, "mode" => "" })
    refute Guard.matches?(string_guard, { "units" => 5, "mode" => nil })

    legacy_boolean_guard = {
      "when" => { "units" => [{ "operator" => ">", "bound" => 4 }] },
      "conditions" => [{ "attribute" => "mode", "truthy" => true }]
    }
    assert Guard.matches?(legacy_boolean_guard, { "units" => 5, "mode" => true })
    refute Guard.matches?(legacy_boolean_guard, { "units" => 5, "mode" => false })
  end

  def test_incomplete_coverage_never_returns_a_truncated_prefix
    expr = 13.times.map { |i| { "literal" => { i.to_s => true } } }.reduce { |a, b| { "or" => [a, b] } }
    assert_empty RailsFormal::GuardExpression.points(expr)
    refute Guard.satisfiable?("expression" => expr)
  end
end
