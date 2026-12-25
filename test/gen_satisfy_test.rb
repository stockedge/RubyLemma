# frozen_string_literal: true

require "minitest/autorun"
require "rspec/expectations"
require "prism"
require_relative "../lib/rails_formal/gen_satisfy"

class GenSatisfyTest < Minitest::Test
  DIFFERENTIAL_CASES = [
    ["next false if v < 0; next true unless v > 8; v.even?",
     ->(v) { next false if v < 0; next true unless v > 8; v.even? }],
    ["d = v - 3; next d == 0 if d <= 0; d = d + 1; d < 6",
     ->(v) { d = v - 3; next d == 0 if d <= 0; d = d + 1; d < 6 }],
    ["case v; when -3, 2 then false; when -4...5 then true; else v > 10 end",
     ->(v) { v != -3 && v != 2 && (v.between?(-4,4) || v > 10) }],
    ["case v + 1; when ...-2 then true; when 2.. then v.even?; else false end",
     ->(v) { v < -3 || (v >= 1 && v.even?) }],
    ["case; when v.zero?, v.odd? then false; when v < 5 then true; else false end",
     ->(v) { v != 0 && v.even? && v < 5 }],
    ["case v.positive?; when true then v < 9; else v == -2 end",
     ->(v) { v.between?(1,8) || v == -2 }],
    ["v < 0 ? v.even? : v > 5", ->(v) { v < 0 ? v.even? : v > 5 }],
    ["unless v.zero? then v < 3 else false end", ->(v) { !v.zero? && v < 3 }],
    ["if v < 0 then v > -5 elsif v.zero? then true else v.odd? end", ->(v) { v < 0 ? v > -5 : v.zero? || v.odd? }],
    ["v >= 2 && v < 12", ->(v) { v >= 2 && v < 12 }],
    ["12 > v && -2 <= v", ->(v) { 12 > v && -2 <= v }],
    ["v > -3 || v <= -1", ->(v) { v > -3 || v <= -1 }],
    ["v < 5 && v != 3", ->(v) { v < 5 && v != 3 }],
    ["!(v == 4) || v == 7", ->(v) { !(v == 4) || v == 7 }],
    ["v.even?", ->(v) { v.even? }],
    ["v.odd?", ->(v) { v.odd? }],
    ["v.positive? && v.negative? == false", ->(v) { v.positive? && v.negative? == false }],
    ["v.zero? || v.between?(-4, 6)", ->(v) { v.zero? || v.between?(-4, 6) }],
    ["v * 2 + 1 < 7", ->(v) { v * 2 + 1 < 7 }],
    ["(v - 1) * (v + 2) >= 0", ->(v) { (v - 1) * (v + 2) >= 0 }],
    ["v.even? == (v.odd? == false)", ->(v) { v.even? == (v.odd? == false) }]
  ].freeze

  def test_ast_shapes
    assert_equal(bin("le", const(2), var("y")), decode_expression("v >= 2"))
    assert_equal(bin("lt", const(2), var("y")), decode_expression("v > 2"))
    assert_equal(bin("le", var("y"), const(12)), decode_expression("v <= 12"))
    assert_equal(bin("lt", var("y"), const(12)), decode_expression("v < 12"))
    assert_equal(bin("eq", var("y"), const(2)), decode_expression("v == 2"))
    assert_equal(un("not", bin("eq", var("y"), const(2))), decode_expression("v != 2"))
    assert_equal(un("not", bin("lt", var("y"), const(4))), decode_expression("!(v < 4)"))
    assert_equal(bin("lt", var("y"), const(-4)), decode_expression("v < -4"))
    assert_equal(bin("lt", const(0), var("y")), decode_expression("v.positive?"))
    assert_equal(bin("lt", var("y"), const(0)), decode_expression("v.negative?"))
    assert_equal(bin("eq", var("y"), const(0)), decode_expression("v.zero?"))
    assert_equal(
      bin("and", bin("le", const(2), var("y")), bin("le", var("y"), const(7))),
      decode_expression("v.between?(2, 7)")
    )
  end

  def test_even_and_odd_ast
    even = bin(
      "eq",
      bin("mul", bin("div", var("y"), const(2)), const(2)),
      var("y")
    )

    assert_equal(even, decode_expression("v.even?"))
    assert_equal(un("not", even), decode_expression("v.odd?"))
  end

  def test_differential_against_real_rspec_satisfy
    DIFFERENTIAL_CASES.each do |source, predicate|
      ast = decode_expression(source)
      refute_nil ast, "could not decode #{source}"

      matcher = RSpec::Matchers::BuiltIn::Satisfy.new(&predicate)

      (-16..16).each do |value|
        expected = !!matcher.matches?(value)
        actual = !!evaluate(ast, value)
        assert_equal expected, actual, "#{source} differed at #{value}"
      end
    end
  end

  def test_rejects_unsupported_expressions
    [
      "satisfy { |v| next 1 if v < 0; true }",
      "satisfy { |v| next false if unknown(v); true }",
      "satisfy { |v| next false, true if v < 0; true }",
      "satisfy { |v| break false if v < 0; true }",
      "satisfy { |v| return false if v < 0; true }",
      "satisfy { |v| if v < 0; next false; else; side_effect; end; true }",
      "satisfy { |v| v }",
      "satisfy { |v| case v; when 0 then true end }",
      "satisfy { |v| case v; when 0 then true; when foo then false; else true end }",
      "satisfy { |v| case v; when 0 then true; else raise end }",
      "satisfy { |v| case v; when 0..foo then true; else false end }",
      "satisfy { |v| case foo; when true then true; else false end }",
      "satisfy { |v| case; when v then true; else false end }",
      "satisfy { |v| true if v.zero? }",
      "satisfy { |v| v ? true : false }",
      "satisfy { |v| v.zero? ? true : 0 }",
      "satisfy { |v| true ? true : raise }",
      "satisfy { |v| if v.zero? then puts(v); true else false end }",
      "satisfy { |v| v + 1 }",
      "satisfy { |v| v > w }",
      "satisfy { |v, w| v > w }",
      "satisfy { |v = 1| v > 0 }",
      "satisfy { |v| v > 0; v < 3 }",
      "satisfy { |v| v.abs > 1 }",
      "satisfy { |v| v.tap { |x| x } > 0 }",
      "satisfy { |v| v / 2 == 1 }",
      "satisfy { |v| true + v > 0 }",
      "satisfy { |v| v && v > 0 }",
      "satisfy { |v| v.between?(0) }",
      "satisfy { |v| v.even?(1) }",
      "satisfy { _1 > 0 }",
      "satisfy { v > 0 }",
      "other.satisfy { |v| v > 0 }",
      "satisfy(1) { |v| v > 0 }"
    ].each do |source|
      assert_nil decode_source(source), source
    end
  end

  private

  def decode_source(source)
    node = Prism.parse(source).value.statements.body.first
    RailsFormal::GenSatisfy.decode(node)
  end

  def decode_expression(expression)
    decode_source("satisfy { |v| #{expression} }")
  end

  def const(value)
    { "op" => "const", "value" => value }
  end

  def var(name)
    { "op" => "var", "name" => name }
  end

  def bin(op, left, right)
    { "op" => op, "args" => [left, right] }
  end

  def un(op, operand)
    { "op" => op, "args" => [operand] }
  end

  def evaluate(node, value)
    args = node["args"] || []

    case node.fetch("op")
    when "var"
      raise "unexpected variable #{node["name"].inspect}" unless node["name"] == "y"

      value
    when "const"
      node.fetch("value")
    when "add"
      evaluate(args[0], value) + evaluate(args[1], value)
    when "sub"
      evaluate(args[0], value) - evaluate(args[1], value)
    when "mul"
      evaluate(args[0], value) * evaluate(args[1], value)
    when "div"
      evaluate(args[0], value).div(evaluate(args[1], value))
    when "lt"
      evaluate(args[0], value) < evaluate(args[1], value)
    when "le"
      evaluate(args[0], value) <= evaluate(args[1], value)
    when "eq"
      evaluate(args[0], value) == evaluate(args[1], value)
    when "and"
      evaluate(args[0], value) && evaluate(args[1], value)
    when "or"
      evaluate(args[0], value) || evaluate(args[1], value)
    when "not"
      !evaluate(args[0], value)
    else
      raise "unknown op #{node.inspect}"
    end
  end
end
