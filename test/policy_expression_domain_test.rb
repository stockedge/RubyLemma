# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/policy_expression_domain"

class PolicyExpressionDomainTest < Minitest::Test
  Domain = RailsFormal::PolicyExpressionDomain
  GROUP = "sql_role_rows_0a1b2c"

  def facts_from(variables, rows)
    { "variables" => variables.map { |name, type| { "name" => name, "type" => type } },
      "rows" => rows.map { |values, result| { "example" => "row", "values" => values, "result" => result } } }
  end

  def variables
    { "#{GROUP}_row_count" => "int", "#{GROUP}_role" => "Set[int]", "#{GROUP}_role_is_nil" => "bool", "other" => "int" }
  end

  def holding_rows
    [[{ "#{GROUP}_row_count" => "1", "#{GROUP}_role" => "Set(0)", "#{GROUP}_role_is_nil" => "false", "other" => "4" }, true],
     [{ "#{GROUP}_row_count" => "0", "#{GROUP}_role" => "Set()", "#{GROUP}_role_is_nil" => "true", "other" => "5" }, false]]
  end

  def test_derives_observed_values_nullable_defaults_and_empty_sql_group_constraints
    constraints = Domain.constraints_for(facts_from(variables, holding_rows), ["#{GROUP}_role"])

    assert_equal %i[nullable_default observed_values sql_group_empty], constraints.map(&:kind).sort
    assert_equal [0, 1], constraints.find { _1.kind == :observed_values }.detail.fetch(:values)
  end

  def test_variables_the_expression_does_not_touch_get_no_constraint
    constraints = Domain.constraints_for(facts_from(variables, holding_rows), ["other"])

    assert_equal [:observed_values], constraints.map(&:kind)
  end

  # 前提が観測行で破れているなら、その前提での等価性は無意味。黙って落とさず止める。
  def test_stops_when_a_derived_constraint_is_violated_by_an_observed_row
    rows = holding_rows + [[{ "#{GROUP}_row_count" => "0", "#{GROUP}_role" => "Set(0)", "#{GROUP}_role_is_nil" => "false", "other" => "4" }, true]]
    # 行 2 は row_count 0 なのに role が非空。sql_group_empty の導出元（clauses）は観測から作るので、手で破った制約を検査する。
    constraint = Domain::Constraint.new(:sql_group_empty, ["#{GROUP}_row_count", "#{GROUP}_role"],
                                        { row_count_variable: "#{GROUP}_row_count", clauses: [["#{GROUP}_role", Set.new]] }, rows.length)

    assert_raises(Domain::ViolatedOnObservations) { Domain.verify_on_observations!(constraint, facts_from(variables, rows), {}) }
  end
end
