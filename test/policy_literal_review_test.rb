# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require_relative "../lib/rails_formal/policy_expression_backends"

class PolicyLiteralReviewTest < Minitest::Test
  B = RailsFormal::PolicyExpressionBackends
  PE = RailsFormal::PolicyExpression
  VALUES = ['#{1+1}', '#{raise "unexpected interpolation"}', 'a"b', "\\", "\\u{41}",
            "line\nbreak", "\r\t\0", "日本語🍵"].freeze

  def test_generated_lambda_preserves_data
    VALUES.each do |value|
      function, = B.ruby_lambda(PE::Literal.new(value), [])
      assert_equal value, function.call
    end
    comparison = PE::Compare.new("==", PE::Literal.new(VALUES.first), PE::Literal.new("2"))
    refute B.ruby_lambda(comparison, []).first.call
  end

  def test_invalid_inputs_are_rejected_before_compilation
    %w[class _1 A a.b].each do |name|
      assert_raises(ArgumentError) { B.ruby_lambda(PE::Variable.new(name), [name]) }
    end
    x = PE::Variable.new("x")
    assert_raises(PE::UnboundVariable) { B.ruby_lambda(x, []) }
    assert_raises(ArgumentError) { B.ruby_lambda(x, %w[x x]) }
    assert_raises(ArgumentError) { B.ruby_lambda(PE::Literal.new({}), []) }
    assert_raises(ArgumentError) { B.ruby_lambda(PE::Compare.new("+", x, x), ["x"]) }
  end

  def test_solver_agrees_with_independent_codepoint_construction
    queries = VALUES.map do |value|
      literal = B.smt_string(value)
      assert B::SMT.evaluate("(= x #{literal})", { "x" => value }), value.inspect
      expected = value.codepoints.map { |n| "(str.from_code #{n})" }
      expression = expected.size == 1 ? expected.first : "(str.++ #{expected.join(' ')})"
      "(push)\n(assert (distinct #{literal} #{expression}))\n(check-sat)\n(pop)"
    end
    out, err, status = Open3.capture3(ENV.fetch("Z3_BIN", "z3"), "-in", stdin_data: queries.join("\n") + "\n")
    assert status.success?, "#{err} #{out}"
    assert_equal ["unsat"] * VALUES.size, out.lines.map(&:strip)
  rescue Errno::ENOENT
    skip "Z3 unavailable"
  end
end
