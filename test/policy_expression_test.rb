# frozen_string_literal: true

require "json"
require "minitest/autorun"
require_relative "../lib/rails_formal/policy_expression"
require_relative "../lib/rails_formal/policy_expression_typing"

class PolicyExpressionTest < Minitest::Test
  PolicyExpression = RailsFormal::PolicyExpression
  SEMANTICS_FIXTURE = File.expand_path("fixtures/policy_expression/semantics_cases.json", __dir__)

  def evaluate(source, row_values)
    PolicyExpression.evaluate_row(PolicyExpression.parse(source), row_values)
  end

  def test_and_binds_tighter_than_or
    assert_equal true, evaluate("a or b and c", { "a" => "true", "b" => "false", "c" => "false" })
    assert_equal false, evaluate("(a or b) and c", { "a" => "true", "b" => "false", "c" => "false" })
  end

  def test_set_membership_and_size_over_fact_literals
    row = { "roles" => "Set(0, 1)", "names" => 'Set("admin")', "empty" => "Set()" }

    assert_equal true, evaluate("roles.contains(0) and names.contains(\"admin\")", row)
    assert_equal false, evaluate("empty.size() > 0", row)
    assert_equal true, evaluate("roles.size() == 2", row)
  end

  def test_string_and_integer_comparison
    row = { "status" => '"employed"', "owner_id" => "7", "viewer_id" => "7" }

    assert_equal true, evaluate("status == \"employed\" and owner_id == viewer_id", row)
    assert_equal true, evaluate("not(status != \"employed\")", row)
  end

  def test_printing_round_trips_to_an_equivalent_tree
    source = "not(a) and (b or roles.contains(0)) or status != \"x\""
    tree = PolicyExpression.parse(source)

    assert_equal tree, PolicyExpression.parse(PolicyExpression.to_quint(tree))
  end

  def test_atoms_are_the_expressions_below_the_boolean_connectives
    tree = PolicyExpression.parse("(a and roles.contains(0)) or not(owner_id == viewer_id)")

    assert_equal %w[a roles.contains(0) (owner_id\ ==\ viewer_id)].map { _1.delete("\\") }, PolicyExpression.atoms(tree).map { PolicyExpression.to_quint(_1) }
  end

  def test_unsupported_syntax_is_rejected_instead_of_guessed
    assert_raises(PolicyExpression::UnsupportedSyntax) { PolicyExpression.parse("if (a) b else c") }
    assert_raises(PolicyExpression::UnsupportedSyntax) { PolicyExpression.parse("xs.map(f)") }
  end

  def test_type_errors_raise_instead_of_being_coerced
    assert_raises(PolicyExpression::EvaluationError) { evaluate("a and b", { "a" => "true", "b" => "1" }) }
    assert_raises(PolicyExpression::EvaluationError) { evaluate("s > 1", { "s" => '"x"' }) }
  end

  # Checked-in fixture shared by the evaluator, typing, and backend tests.
  def test_semantics_fixture_positive_negative_and_typing_cases
    fixture = JSON.parse(File.read(SEMANTICS_FIXTURE, encoding: "utf-8"))
    types = fixture.fetch("variables")
    fixture.fetch("cases").each do |item|
      expression = item.fetch("expression")
      tree = PolicyExpression.parse(expression)
      if item.key?("typing")
        assert_nil RailsFormal::PolicyExpressionTyping.type_of(tree, types), item.fetch("id")
      end
      if item.key?("error")
        assert_raises(PolicyExpression.const_get(item.fetch("error"))) do
          PolicyExpression.evaluate_row(tree, item.fetch("row"))
        end
      else
        assert_equal item.fetch("expected"), PolicyExpression.evaluate_row(tree, item.fetch("row")), item.fetch("id")
      end
    end
  end
end
