# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/policy_expression_typing"

class PolicyExpressionTypingTest < Minitest::Test
  P = RailsFormal::PolicyExpression
  T = RailsFormal::PolicyExpressionTyping

  INTEGER_SET = { "xs" => "Set[int]" }.freeze
  STRING_SET = { "ys" => "Set[str]" }.freeze
  MIXED = { "xs" => "Set[int]", "n" => "int", "s" => "str", "b" => "bool" }.freeze

  def type(expression, types)
    T.type_of(P.parse(expression), types)
  end

  def test_set_equality_is_bool_and_extensional
    assert_equal :bool, type("xs == Set(2, 1)", INTEGER_SET)
    assert_equal :bool, type("xs != Set(2, 1)", INTEGER_SET)
    assert_equal :bool, type("xs == Set()", INTEGER_SET)
    assert_equal :bool, type("ys == Set(\"a\")", STRING_SET)
  end

  def test_empty_set_gets_its_type_from_the_surrounding_comparison
    assert_equal :bool, type("Set() == xs", INTEGER_SET)
    assert_nil type("Set() == Set()", {})
    assert_equal :int, type("xs.size()", INTEGER_SET)
  end

  def test_cross_type_and_set_scalar_comparisons_are_type_errors
    assert_nil type("xs == 1", MIXED)
    assert_nil type("xs == ys", MIXED.merge("ys" => "Set[str]"))
    assert_nil type("xs > 1", MIXED)
    assert_nil type("xs.contains(s)", MIXED)
    assert_nil type("s.contains(1)", MIXED)
  end

  def test_and_or_require_bool_operands
    assert_equal :bool, type("b and xs.contains(1)", MIXED)
    assert_nil type("xs and b", MIXED)
    assert_nil type("b or xs.size()", MIXED)
  end

  def test_two_missing_types_do_not_make_membership_well_typed
    %w[unknown.contains(missing) n.contains(missing) Set().contains(missing)
       Set(1,true).contains(missing) Set().contains(Set())].each do |source|
      assert_nil type(source, MIXED), source
    end
    assert_equal :bool, type("Set().contains(n)", MIXED)
    assert_equal :bool, type("Set().contains(b)", MIXED)
    assert_nil type("true or unknown.contains(missing)", MIXED)
  end

  def test_membership_type_errors_are_distinct_from_absence_and_short_circuit
    evaluate = ->(source) { P.evaluate(P.parse(source), {}) }
    assert_equal false, evaluate.call("Set().contains(1)")
    assert_equal true, evaluate.call("Set(true, false).contains(false)")
    assert_equal false, evaluate.call("Set(1).contains(2)")
    assert_equal true, evaluate.call("true or Set(1).contains(false)")
    assert_equal false, evaluate.call("false and unknown.contains(missing)")
    %w[Set(1).contains(true) Set(1,true).size() Set().contains(Set())].each do |source|
      assert_raises(P::TypeMismatch, source) { evaluate.call(source) }
    end
    assert_raises(P::TypeMismatch) { P.evaluate(P.parse("xs.size()"), { "xs" => Set[1, false] }) }
  end

  def test_inference_requires_an_unambiguous_set_element_type
    assert_equal :int_set, T.infer_type([[1, 2], []])
    assert_nil T.infer_type([[]])
    assert_nil T.infer_type([[], []])
    assert_nil T.infer_type([[1], %w[a]])
  end

  def test_evaluation_errors_are_classified
    parse = P.method(:parse)

    assert_raises(P::UnboundVariable) { P.evaluate(parse.call("missing == 1"), {}) }
    assert_raises(P::TypeMismatch) { P.evaluate(parse.call("s > 1"), { "s" => "x" }) }
    assert_raises(P::TypeMismatch) { P.evaluate(parse.call("s.contains(1)"), { "s" => "x" }) }
    assert_raises(P::TypeMismatch) { P.evaluate(parse.call("b and 1"), { "b" => 1 }) }
  end

  def test_set_comparison_ignores_order_and_duplicates_in_the_ruby_evaluator
    parse = P.method(:parse)
    evaluate = ->(expression, row) { P.evaluate(parse.call(expression), row) }

    assert_equal true, evaluate.call("xs == Set(2, 1)", { "xs" => Set.new([1, 2, 1]) })
    assert_equal false, evaluate.call("xs != Set(1)", { "xs" => Set.new([1, 1]) })
    assert_equal true, evaluate.call("xs.size() == 2", { "xs" => Set.new([1, 1, 2]) })
  end
end
