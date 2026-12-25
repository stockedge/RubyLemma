# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/policy_expression_distinguisher"

class PolicyExpressionDistinguisherTest < Minitest::Test
  Distinguisher = RailsFormal::PolicyExpressionDistinguisher

  def setup
    executable = ENV["Z3_BIN"] || "z3"
    skip "z3 is not installed" unless system(executable, "--version", out: File::NULL, err: File::NULL)
  end

  def facts_from(variables, rows)
    { "variables" => variables.map { |name, type| { "name" => name, "type" => type } },
      "rows" => rows.map { |values| { "example" => "row", "values" => values, "result" => true } } }
  end

  def test_finds_an_input_where_two_candidates_differ
    facts = facts_from({ "admin" => "bool", "owns_record" => "bool" }, [{ "admin" => "true", "owns_record" => "true" }])

    verdict = Distinguisher.distinguish(facts, "admin", "admin and owns_record")

    assert_equal "distinguishable", verdict.fetch("status")
    assert_equal true, verdict.dig("witness", "admin")
    assert_equal false, verdict.dig("witness", "owns_record")
  end

  def test_reports_equivalence_when_no_input_separates_the_candidates
    facts = facts_from({ "admin" => "bool", "owns_record" => "bool" }, [{ "admin" => "true", "owns_record" => "true" }])

    verdict = Distinguisher.distinguish(facts, "(admin and owns_record) or (admin and not(owns_record))", "admin")

    assert_equal "equivalent_over_allowed_domain", verdict.fetch("status")
  end

  def test_strings_may_take_a_value_that_was_never_observed
    facts = facts_from({ "record_role" => "str" }, [{ "record_role" => "\"admin\"" }])

    verdict = Distinguisher.distinguish(facts, "record_role == \"admin\"", "true")

    assert_equal "distinguishable", verdict.fetch("status")
    assert_equal "<value not seen in observations>", verdict.dig("witness", "record_role")
  end

  # SELECT が 0 行なら、その結果の列は空・nil。これが無いと「0 行なのに role を含む」入力を反例にしてしまう。
  def test_does_not_propose_a_sql_result_column_that_contradicts_an_empty_result
    facts = facts_from({ "sql_user_roles_aaaaaa_row_count" => "int", "sql_user_roles_aaaaaa_role" => "Set[int]" },
                       [{ "sql_user_roles_aaaaaa_row_count" => "0", "sql_user_roles_aaaaaa_role" => "Set()" },
                        { "sql_user_roles_aaaaaa_row_count" => "1", "sql_user_roles_aaaaaa_role" => "Set(0)" }])

    verdict = Distinguisher.distinguish(facts, "sql_user_roles_aaaaaa_role.contains(0)", "sql_user_roles_aaaaaa_row_count > 0 and sql_user_roles_aaaaaa_role.contains(0)")

    assert_equal "equivalent_over_allowed_domain", verdict.fetch("status")
  end

  def test_the_empty_result_constraint_applies_even_when_row_count_is_not_in_either_expression
    facts = facts_from({ "sql_user_roles_aaaaaa_row_count" => "int", "sql_user_roles_aaaaaa_role" => "Set[int]", "sql_user_roles_aaaaaa_role_is_nil" => "bool" },
                       [{ "sql_user_roles_aaaaaa_row_count" => "0", "sql_user_roles_aaaaaa_role" => "Set()", "sql_user_roles_aaaaaa_role_is_nil" => "true" },
                        { "sql_user_roles_aaaaaa_row_count" => "1", "sql_user_roles_aaaaaa_role" => "Set(0)", "sql_user_roles_aaaaaa_role_is_nil" => "false" }])

    verdict = Distinguisher.distinguish(facts, "sql_user_roles_aaaaaa_role.contains(0)", "not(sql_user_roles_aaaaaa_role_is_nil) and sql_user_roles_aaaaaa_role.contains(0)")

    assert_equal "equivalent_over_allowed_domain", verdict.fetch("status")
  end

  def test_unsupported_set_size_comparisons_are_reported_not_guessed
    facts = facts_from({ "roles" => "Set[int]" }, [{ "roles" => "Set(0)" }])

    verdict = Distinguisher.distinguish(facts, "roles.size() == 3", "true")

    assert_equal "unsupported", verdict.fetch("status")
  end
  # x > 3 と x >= 3 は観測した値（1 と 2）では区別できないが、境界の 3 では食い違う。
  def test_boundary_values_expose_a_difference_the_observed_values_hide
    facts = { "variables" => [{ "name" => "x", "type" => "int" }],
              "rows" => [{ "example" => "a", "result" => false, "values" => { "x" => "1" } },
                         { "example" => "b", "result" => false, "values" => { "x" => "2" } }] }

    assert_equal "equivalent_over_allowed_domain", Distinguisher.distinguish(facts, "x > 2", "x >= 3").fetch("status")
    result = Distinguisher.distinguish(facts, "x > 2", "x >= 4", integer_domain: :observed_with_boundaries)

    assert_equal "distinguishable", result.fetch("status")
    assert_equal 3, result.fetch("witness").fetch("x")
  end

  def test_full_integer_domain_finds_a_negative_witness_the_observed_domain_hides
    facts = { "variables" => [{ "name" => "x", "type" => "int" }],
              "rows" => [{ "example" => "a", "result" => true, "values" => { "x" => "10" } },
                         { "example" => "b", "result" => true, "values" => { "x" => "20" } }] }

    observed = Distinguisher.distinguish(facts, "x > 0", "x != 0", integer_domain: :observed_with_boundaries)
    full = Distinguisher.distinguish(facts, "x > 0", "x != 0", integer_domain: :full)

    assert_equal "equivalent_over_allowed_domain", observed.fetch("status")
    assert_equal "distinguishable", full.fetch("status")
    assert_operator full.fetch("witness").fetch("x"), :<, 0
  end

  def test_allowed_values_add_unobserved_candidates_without_removing_observed_values
    facts = { "variables" => [{ "name" => "role", "type" => "str" }],
              "rows" => [{ "example" => "a", "result" => false, "values" => { "role" => "\"admin\"" } }] }

    verdict = Distinguisher.distinguish(facts, "role == \"viewer\"", "false",
                                       integer_domain: :observed, allowed_values: { "role" => ["viewer"] })

    assert_equal "distinguishable", verdict.fetch("status")
    assert_equal "viewer", verdict.fetch("witness").fetch("role")
  end

  def test_sat_witness_is_reverified_by_canonical_evaluation
    witness = { "admin" => true, "active" => false }
    verdict = Distinguisher.verify_witness("admin", "admin and active", witness)

    assert_equal "verified", verdict.fetch("status")
    assert_equal true, verdict.fetch("left_value")
    assert_equal false, verdict.fetch("right_value")

    not_concrete = Distinguisher.verify_witness("admin", "admin and active", { "admin" => true, "active" => { "non_empty" => true, "contains" => [] } })
    assert_equal "not_verifiable", not_concrete.fetch("status")
  end

  def test_solver_output_timeout_and_unknown_are_not_equivalence
    translation = Object.new
    timeout = Distinguisher.parse_solver_output("timeout\n", Struct.new(:success?).new(false), translation)
    unknown = Distinguisher.parse_solver_output("unknown\n", Struct.new(:success?).new(true), translation)

    assert_equal "timeout", timeout.fetch("status")
    assert_equal "unknown", unknown.fetch("status")
    refute_equal "equivalent_over_allowed_domain", timeout.fetch("status")
    refute_equal "equivalent_over_allowed_domain", unknown.fetch("status")
  end

  def test_rejects_an_unknown_integer_domain
    assert_raises(ArgumentError) { Distinguisher.distinguish({ "variables" => [], "rows" => [] }, "true", "false", integer_domain: :everything) }
  end
  def test_row_counts_never_go_negative_even_when_probing_boundaries
    facts = { "variables" => [{ "name" => "sql_roles_6f3b0e_row_count", "type" => "int" }],
              "rows" => [{ "example" => "a", "result" => true, "values" => { "sql_roles_6f3b0e_row_count" => "1" } },
                         { "example" => "b", "result" => false, "values" => { "sql_roles_6f3b0e_row_count" => "2" } }] }

    result = Distinguisher.distinguish(facts, "sql_roles_6f3b0e_row_count >= 0", "true", integer_domain: :observed_with_boundaries)

    assert_equal "equivalent_over_allowed_domain", result.fetch("status")
  end
end

# These checks must run even when z3 is absent: fail-closed is the behavior under
# test, not a solver-dependent success.
class PolicyExpressionDistinguisherFailClosedTest < Minitest::Test
  Distinguisher = RailsFormal::PolicyExpressionDistinguisher

  def test_unsupported_syntax_is_reported_without_a_solver
    verdict = Distinguisher.distinguish({ "variables" => [], "rows" => [] }, "exists(x)", "true")
    assert_equal "unsupported", verdict.fetch("status")
    refute_equal "equivalent_over_allowed_domain", verdict.fetch("status")
  end

  def test_a_missing_solver_is_not_equivalence
    original = Distinguisher::Z3_EXECUTABLE
    Distinguisher.send(:remove_const, :Z3_EXECUTABLE)
    Distinguisher.const_set(:Z3_EXECUTABLE, "definitely-not-an-smt-solver")
    facts = { "variables" => [{ "name" => "x", "type" => "int" }],
              "rows" => [{ "example" => "a", "result" => true, "values" => { "x" => "1" } }] }
    verdict = Distinguisher.distinguish(facts, "x > 0", "x > 1")
    assert_equal "solver_unavailable", verdict.fetch("status")
    refute_equal "equivalent_over_allowed_domain", verdict.fetch("status")
  ensure
    Distinguisher.send(:remove_const, :Z3_EXECUTABLE)
    Distinguisher.const_set(:Z3_EXECUTABLE, original)
  end
end
