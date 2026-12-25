# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/policy_expression_lean_semantics"
require_relative "../lib/rails_formal/policy_expression_backends"

class PolicyExpressionLeanSemanticsTest < Minitest::Test
  Semantics = RailsFormal::PolicyExpressionLeanSemantics

  TYPES = { "x" => "int", "s" => "Set[int]", "role" => "str", "a" => "bool", "b" => "bool", "flags" => "Set[bool]" }.freeze

  def setup
    skip "lake is not installed" unless system("lake --version", out: File::NULL, err: File::NULL)
  end

  def facts_from(variables, rows)
    { "variables" => variables.map { |name, type| { "name" => name, "type" => type } },
      "rows" => rows.map { |values, result| { "example" => "row", "values" => values, "result" => result } } }
  end

  def test_lean_evaluator_agrees_with_the_ruby_evaluator_on_every_row_and_recorded_result
    facts = facts_from({ "x" => "int", "s" => "Set[int]", "role" => "str", "flags" => "Set[bool]" },
                       [[{ "x" => "3", "s" => "Set(1, 2)", "role" => "\"admin\"", "flags" => "Set(true)" }, true],
                        [{ "x" => "0", "s" => "Set()", "role" => "\"viewer\"", "flags" => "Set(false)" }, false],
                        [{ "x" => "-2", "s" => "Set(0)", "role" => "\"a\\\"b\"", "flags" => "Set()" }, false]])
    expression = "(x > 0 and s.contains(1)) or (role == \"admin\" and flags.contains(true))"

    result = Semantics.differential(facts, [expression, "x != 0 and s.size() > 0"])

    assert_equal "agree", result.fetch("status")
    assert result.fetch("expressions").first.fetch("lean_matches_recorded_results")
  end

  # Set equality is extensional on both sides: order and duplicates are ignored.
  def test_set_equality_is_extensional_in_both_evaluators
    facts = facts_from({ "s" => "Set[int]" },
                       [[{ "s" => "Set(1, 2, 1)" }, true]])
    result = Semantics.differential(facts, ["s == Set(2, 1)"])

    assert_equal "agree", result.fetch("status"), result.inspect
    assert result.fetch("expressions").first.fetch("lean_matches_recorded_results")
  end

  def test_empty_set_literal_uses_the_surrounding_type
    facts = facts_from({ "s" => "Set[int]" }, [[{ "s" => "Set()" }, true]])
    result = Semantics.differential(facts, ["s == Set()"])

    assert_equal "agree", result.fetch("status"), result.inspect
  end

  def test_set_size_and_membership_count_distinct_elements
    facts = facts_from({ "s" => "Set[int]" },
                       [[{ "s" => "Set(1, 1, 2, 2)" }, true]])
    result = Semantics.differential(facts, ["s.size() == 2", "s.contains(2)", "not(s.contains(3))"])

    assert_equal "agree", result.fetch("status"), result.inspect
  end

  def test_short_circuit_and_unbound_are_distinguished
    facts = facts_from({ "x" => "int" }, [[{ "x" => "1" }, false]])
    # The left side is false, so the unbound right side is never evaluated.
    short_circuit = Semantics.differential(facts, ["false and missing > 0"])
    assert_equal "agree", short_circuit.fetch("status"), short_circuit.inspect

    assert_equal "F", Semantics.ruby_verdicts(facts, "false and missing > 0")

    # Without short-circuit evaluation the unbound name is an error in both evaluators.
    unbound = Semantics.differential(facts, ["missing > 0"])
    assert_equal "agree", unbound.fetch("status"), unbound.inspect
    refute unbound.fetch("expressions").first.fetch("normal_bool_agreement")
    assert_equal [0], unbound.fetch("expressions").first.fetch("matching_error_rows")
    assert_equal "E", Semantics.ruby_verdicts(facts, "missing > 0")
  end

  def test_empty_membership_non_boolean_results_and_invalid_recordings
    facts = facts_from({ "x" => "int", "xs" => "Set[int]", "ys" => "Set[str]" },
                       [[{ "x" => "42", "xs" => "Set()", "ys" => "Set()" }, false]])
    cases = {
      "xs.contains(false)" => "E", "true or xs.contains(false)" => "T",
      "xs == ys" => "F", "xs != ys" => "T", "xs.contains(x)" => "F",
      "Set().contains(x)" => "F", "Set().contains(true)" => "F",
      'Set().contains("s")' => "F", "Set(1).contains(false)" => "E",
      "Set(true).contains(1)" => "E", "false and Set(1).contains(false)" => "F",
      "x" => "E", "Set(1)" => "E", '""' => "E"
    }
    result = Semantics.differential(facts, cases.keys)
    assert_equal "agree", result.fetch("status"), result.inspect
    result.fetch("expressions").each do |report|
      source = report.fetch("expression")
      verdict = cases.fetch(source)
      assert_equal verdict, Semantics.ruby_verdicts(facts, source), source
      assert_equal verdict != "E", report.fetch("normal_bool_agreement"), source
    end
    [nil, 0, "false"].each do |invalid|
      invalid_facts = facts_from({}, [[{}, invalid]])
      %w[T F].each do |value|
        refute Semantics.compare_one(invalid_facts, "true", value).fetch("lean_matches_recorded_results")
      end
    end
  end

  def test_no_vacuous_or_duplicate_differential_evidence
    facts = facts_from({}, [[{}, true]])
    assert_equal "incomplete", Semantics.differential(facts, []).fetch("status")
    assert_equal "incomplete", Semantics.differential(facts_from({}, []), ["true"]).fetch("status")
    ["0 T\n0 T", "0 TT", "1 T", "0 ?"].each do |text|
      source = "#eval IO.println #{text.dump}\n"
      result = Semantics.differential(facts, ["true"], lean_source: source)
      assert_equal "lean_error", result.fetch("status"), result.inspect
      assert_includes result.fetch("lean_output"), text
    end
  end

  def test_mutated_lean_source_is_still_a_disagreement
    facts = facts_from({ "s" => "Set[int]" }, [[{ "s" => "Set(1)" }, true]])
    source = Semantics.differential_source(facts, ["s == Set(1)"])
    mutated = source.sub("(.cmp .eq", "(.cmp .ne")

    result = Semantics.differential(facts, ["s == Set(1)"], lean_source: mutated)
    assert_equal "disagree", result.fetch("status")
  end

  def test_propositional_equivalence_lifts_to_the_evaluator_semantics
    result = Semantics.prove("(a and b) or (a and not(b))", "a", TYPES)

    assert_equal "proved_propositionally", result.fetch("status")
    assert_equal "normal_bool_equivalence", result.fetch("guarantee")
    assert_equal "not_claimed", result.fetch("error_preservation")
    assert_equal 2, result.fetch("lean_source").scan("WellTyped policyTypes").size
    assert_equal 2, result.fetch("lean_source").scan(".isSome = true").size
    refute_includes result.fetch("axioms"), "sorryAx"
  end

  # x == 0 と x == 1 は同時に成り立たない。原子を独立とみなす証明では示せず、評価器の意味論を展開して初めて示せる。
  def test_semantic_proof_uses_the_meaning_of_the_atoms
    assert_equal "proved_in_semantics", Semantics.prove("(x == 0) and (x == 1)", "false", TYPES).fetch("status")
    assert_equal "proved_in_semantics", Semantics.prove("role != \"admin\"", "not(role == \"admin\")", TYPES).fetch("status")
    assert_equal "proved_in_semantics", Semantics.prove("s.contains(0) and s.size() > 0", "s.contains(0)", TYPES).fetch("status")
  end

  def test_semantic_proof_requires_normal_bool_evaluation
    # Set equality is Bool-typed and extensional in the value semantics. The two
    # syntax trees are different atoms, so this needs the semantic evaluator
    # rather than the propositional reduction.
    set_proof = Semantics.prove("s == Set(1)", "not(s != Set(1))", TYPES)
    assert_equal "proved_in_semantics", set_proof.fetch("status"), set_proof.inspect
    assert_includes set_proof.fetch("lean_source"), "listExtEq xs.eraseDups ys.eraseDups = listExtEq xs ys"

    # Comparing an Int with a String is a type error, so there is no normal Bool
    # proof even though both sides evaluate to the same `none`.
    ill_typed = Semantics.prove("x == 0", "x == 0", { "x" => "str" })
    refute_equal "proved_in_semantics", ill_typed.fetch("status")
  end

  # Two ill-typed sides both evaluate to none. Option equality alone (none = none)
  # must not be reported as normal Bool equivalence.
  def test_semantic_proof_rejects_two_sides_that_are_both_none
    result = Semantics.prove("x == 0", "x == 0", { "x" => "str" })

    assert_equal "unsupported", result.fetch("status")
    assert_match(/not a well-typed Bool/, result.fetch("reason"))
  end

  def test_type_of_matches_the_lean_typing_boundary
    parse = RailsFormal::PolicyExpression.method(:parse)

    assert_equal :bool, Semantics.type_of(parse.call("x > 0 and a"), TYPES)
    assert_equal :bool, Semantics.type_of(parse.call("s.contains(1) or s.size() > 0"), TYPES)
    assert_equal :int, Semantics.type_of(parse.call("s.size()"), TYPES)
    assert_nil Semantics.type_of(parse.call("x == role"), TYPES)
    assert_equal :bool, Semantics.type_of(parse.call("s == Set(1)"), TYPES)
    assert_equal :bool, Semantics.type_of(parse.call("s == Set()"), TYPES)
    assert_nil Semantics.type_of(parse.call("s == 1"), TYPES)
    assert_nil Semantics.type_of(parse.call("x > role"), TYPES)
    assert_nil Semantics.type_of(parse.call("s.contains(role)"), TYPES)
  end

  def test_lean_fact_type_aliases_include_bool_set
    result = Semantics.prove(
      "flags.contains(true) and flags.size() > 0", "flags.contains(true)", { "flags" => "bool_set" }
    )

    assert_equal "proved_in_semantics", result.fetch("status"), result.inspect
  end

  def test_semantic_theorem_concludes_normal_bool_totality
    source = Semantics.semantic_theorem_source(
      RailsFormal::PolicyExpression.parse("x > 0"),
      RailsFormal::PolicyExpression.parse("0 < x"),
      TYPES
    )

    assert_includes source, "(evalBool env (.cmp .gt (.var \"x\") (.lit (.int 0)))).isSome = true"
    assert_includes source, "evalBool env (.cmp .gt"
  end

  def test_inequivalent_expressions_are_not_proved
    assert_equal "not_proved", Semantics.prove("a or b", "a", TYPES).fetch("status")
    assert_equal "not_proved", Semantics.prove("x > 0", "x >= 0", TYPES).fetch("status")
  end

  def test_expressions_over_an_unknown_variable_are_unsupported
    assert_equal "unsupported", Semantics.prove("mystery", "a", TYPES).fetch("status")
  end

  # 型だけでは row_count_is_nil が偽かどうかも分からない。観測由来の制約（nil なら既定値）を前提にして初めて等価になる。
  def test_domain_constraints_make_a_conditionally_equivalent_pair_provable
    count = "sql_role_rows_0a1b2c_count"
    facts = facts_from({ count => "int", "#{count}_is_nil" => "bool" },
                       [[{ count => "1", "#{count}_is_nil" => "false" }, true],
                        [{ count => "0", "#{count}_is_nil" => "false" }, false]])
    types = { count => "int", "#{count}_is_nil" => "bool" }
    left = "not(#{count}_is_nil) and #{count} > 0"
    right = "#{count} > 0"

    assert_equal "not_proved", Semantics.prove(left, right, types).fetch("status")
    conditional = Semantics.prove(left, right, types, facts: facts)

    assert_equal "proved_under_domain_constraints", conditional.fetch("status")
    refute_empty conditional.fetch("assumptions")
  end

  def test_lean_differential_rejects_a_mutated_generated_artifact
    facts = facts_from({ "x" => "int" },
                       [[{ "x" => "1" }, true], [{ "x" => "0" }, false]])
    expression = "x > 0"

    original = Semantics.differential(facts, [expression])
    assert_equal "agree", original.fetch("status")

    source = Semantics.differential_source(facts, [expression])
    mutated = source.sub("(.cmp .gt", "(.cmp .lt")
    refute_equal source, mutated

    result = Semantics.differential(facts, [expression], lean_source: mutated)
    assert_equal "disagree", result.fetch("status")
    refute_empty result.fetch("expressions").first.fetch("rows_where_lean_and_ruby_differ")
  end

  def test_proof_binding_rejects_a_proof_for_a_different_ast
    proof = Semantics.prove("x > 0", "0 < x", TYPES)
    assert_equal "proved_in_semantics", proof.fetch("status")
    assert Semantics.verify_proof_binding(proof, left_source: "x > 0", right_source: "0 < x")
    [
      { "lean_source" => "theorem policy_expressions_equivalent : True := by trivial" },
      { "status" => "proved_by_unrelated_method" }, { "axioms" => nil },
      { "guarantee" => "error_preservation" }, { "assumptions" => ["assume equivalence"] },
      { "variable_types" => TYPES.merge("x" => "str") }
    ].each do |mutation|
      refute Semantics.verify_proof_binding(proof.merge(mutation), left_source: "x > 0",
                                            right_source: "0 < x", variable_types: TYPES), mutation.inspect
    end
    refute Semantics.verify_proof_binding(proof, left_source: "x >= 0", right_source: "0 < x")
    refute Semantics.verify_proof_binding(proof, left_source: "x > 0", right_source: "x >= 0")
    assert_match(/\A[0-9a-f]{64}\z/, proof.fetch("left_sha256"))
    assert_match(/\A[0-9a-f]{64}\z/, proof.fetch("right_sha256"))
  end

  def test_real_quint_lean_and_ruby_set_equality_and_invalid_comparisons
    skip "real Quint required" unless quint_bin

    backend = RailsFormal::PolicyExpressionBackends::QUINT
    expression = "s == Set(2, 1, 2)"
    values = [[1, 2, 1], [2, 1], [1, 1], []]
    expected = [true, true, false, false]
    rows = values.zip(expected).map { |xs, answer| [{ "s" => "Set(#{xs.join(', ')})" }, answer] }
    facts = facts_from({ "s" => "Set[int]" }, rows)
    report = Semantics.differential(facts, [expression])
    assert_equal "agree", report.fetch("status"), report.inspect
    assert report.fetch("expressions").first.fetch("lean_matches_recorded_results")
    result = backend.run(expression, values.map { |xs| { "s" => xs } }, expected, executable: quint_bin)
    assert_equal "consistent", result.fetch("status"), result.inspect
    assert_equal expected, result.fetch("results")

    # Raw equality across constructors returns false in both evaluators.
    # Ordering fails to evaluate. Neither observation is a typed proof.
    untyped = facts_from({}, [[{}, false]])
    invalid = { '1 == "1"' => "F", '1 > "1"' => "E" }
    raw = Semantics.differential(untyped, invalid.keys)
    assert_equal "agree", raw.fetch("status"), raw.inspect
    invalid.each do |source, verdict|
      assert_equal verdict, Semantics.ruby_verdicts(untyped, source)
      assert_equal "unsupported", Semantics.prove(source, source, {}).fetch("status")
      rejected = backend.run(source, [{}], [false], executable: quint_bin)
      assert_equal "unsupported", rejected.fetch("status"), rejected.inspect
      assert_match(/unify|incompatible|type mismatch/i, rejected.fetch("detail"))
    end
  end

  def test_four_way_lean_ruby_quint_smt_differential_on_shared_rows
    skip "real Quint and Z3 are required for the four-way differential" unless quint_bin && z3_bin

    rows = [
      [{ "x" => "1", "role" => "\"admin\"" }, true],
      [{ "x" => "0", "role" => "\"admin\"" }, false],
      [{ "x" => "1", "role" => "\"viewer\"" }, false],
      [{ "x" => "0", "role" => "\"viewer\"" }, false]
    ]
    facts = facts_from({ "x" => "int", "role" => "str" }, rows)
    expression = "x > 0 and role == \"admin\""

    lean = Semantics.differential(facts, [expression])
    assert_equal "agree", lean.fetch("status")

    domains = { "x" => [0, 1], "role" => %w[admin viewer] }
    report = RailsFormal::PolicyExpressionBackends.validate(
      expression, variables: domains.keys, domains: domains,
      quint_executable: quint_bin, z3_executable: z3_bin
    )
    assert_equal "translation_validated", report.fetch("status"), report.inspect
    %w[ruby smt quint quint_executed smt_executed json].each do |backend|
      assert_equal 4, report.fetch("backend_matches").fetch(backend), backend
    end
  end

  private

  def quint_bin
    return ENV["QUINT_BIN"] if ENV["QUINT_BIN"] && !ENV["QUINT_BIN"].empty?

    relative = Gem.win_platform? ? "quint.cmd" : "quint"
    path = File.expand_path("../tools/quint/node_modules/.bin/#{relative}", __dir__)
    File.exist?(path) ? path : nil
  end

  def z3_bin
    return ENV["Z3_BIN"] if ENV["Z3_BIN"] && !ENV["Z3_BIN"].empty?
    return "z3" if system("z3 --version", out: File::NULL, err: File::NULL)

    nil
  end
end
