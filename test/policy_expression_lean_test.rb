# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/policy_expression_lean"

class PolicyExpressionLeanTest < Minitest::Test
  Lean = RailsFormal::PolicyExpressionLean

  def setup
    skip "lean is not installed" unless system("lean --version", out: File::NULL, err: File::NULL)
  end

  def test_proves_that_a_redundant_expression_simplifies_to_the_admin_check
    result = Lean.prove("(admin and operator) or (admin and not(operator))", "admin")

    assert_equal "proved_by_kernel_decide", result.fetch("status")
    assert_empty result.fetch("axioms")
  end

  def test_reports_a_counterexample_assignment_when_expressions_differ
    result = Lean.prove("admin or operator", "admin")

    assert_equal "not_propositionally_equivalent", result.fetch("status")
    assert_equal({ "admin" => false, "operator" => true }, result.fetch("counterexample_atoms"))
  end

  def test_not_equal_and_negated_equal_share_one_atom
    result = Lean.prove("role != \"admin\"", "not(role == \"admin\")")

    assert_equal "proved_by_kernel_decide", result.fetch("status")
    assert_equal 1, result.fetch("atoms").length
  end

  # 原子命題を独立とみなすため、x == 0 と x == 1 が同時に成り立たない関係は使えず、等価と証明できない。
  def test_does_not_use_relations_between_atoms
    result = Lean.prove("(x == 0) and (x == 1)", "false")

    assert_equal "not_propositionally_equivalent", result.fetch("status")
  end

  def test_many_atoms_fall_back_to_the_sat_based_tactic_and_say_so
    names = (2..9).map { "v#{_1}" }
    left = "(v0 and v1) or (v0 and not(v1)) or (#{names.join(' and ')})"
    right = "v0 or (#{names.reverse.join(' and ')})"

    result = Lean.prove(left, right)

    assert_equal "proved_by_bv_decide", result.fetch("status")
    assert result.key?("axioms")
  end
end

# These tests use a synthetic classifier result and do not need Lean. They pin
# the fail-closed axiom rule that the audit found missing.
class PolicyExpressionLeanAxiomTest < Minitest::Test
  Lean = RailsFormal::PolicyExpressionLean
  Status = Struct.new(:success?)

  def emitted
    { atoms: [], source: "theorem policy_expressions_equivalent : True := by trivial\n", used_bv_decide: false }
  end

  def test_rejects_sorry_ax
    result = Lean.classify(emitted, "'policy_expressions_equivalent' depends on axioms: [sorryAx]\n", Status.new(true))

    assert_equal "unsafe_axioms", result.fetch("status")
    assert_includes result.fetch("axioms"), "sorryAx"
  end

  def test_rejects_a_missing_axiom_closure
    result = Lean.classify(emitted, "no axiom output\n", Status.new(true))

    assert_equal "unsafe_axioms", result.fetch("status")
  end

  def test_accepts_a_zero_axiom_closure
    result = Lean.classify(emitted, "'policy_expressions_equivalent' does not depend on any axioms\n", Status.new(true))

    assert_equal "proved_by_kernel_decide", result.fetch("status")
    assert_empty result.fetch("axioms")
  end

  def test_accepts_only_the_standard_axioms
    result = Lean.classify(
      emitted,
      "'policy_expressions_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound]\n",
      Status.new(true)
    )

    assert_equal "proved_by_kernel_decide", result.fetch("status")
    assert_equal %w[propext Classical.choice Quot.sound], result.fetch("axioms")
  end

  def test_rejects_unrelated_ambiguous_or_empty_axiom_reports
    target = "'policy_expressions_equivalent'"
    ["'other' does not depend on any axioms", "#{target} depends on axioms: []",
     "#{target} depends on axioms: [propext, ]",
     "#{target} does not depend on any axioms\n#{target} depends on axioms: [sorryAx]"].each do |output|
      assert_equal "unsafe_axioms", Lean.classify(emitted, output, Status.new(true)).fetch("status")
    end
  end

  def test_checks_the_entire_wrapped_axiom_report
    header = "'policy_expressions_equivalent' depends on axioms: [propext,\n "
    assert_equal %w[propext Quot.sound], Lean.axiom_closure("#{header}Quot.sound]\n")
    refute Lean.standard_axioms?(Lean.axiom_closure("#{header}sorryAx]\n"))
    assert_nil Lean.axiom_closure(header)
  end
end
