# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/policy_expression_synthesizer"

class PolicyExpressionSynthesizerTest < Minitest::Test
  Synthesizer = RailsFormal::PolicyExpressionSynthesizer
  ROOT = File.expand_path("..", __dir__)

  def facts_from(variables, rows)
    { "variables" => variables.map { |name, type| { "name" => name, "type" => type } },
      "insufficient_observation_groups" => [],
      "rows" => rows.map { |values, result| { "example" => "row", "values" => values, "result" => result } } }
  end

  # and / or の左右の並びは実装の都合なので、式を構成する原子命題の集合で比べる。
  def atom_names(expression)
    tree = RailsFormal::PolicyExpression.parse(expression)
    RailsFormal::PolicyExpression.atoms(tree).map { RailsFormal::PolicyExpression.to_quint(_1) }.sort
  end

  def test_synthesizes_the_smallest_expression_matching_every_observation
    facts = facts_from({ "admin" => "bool", "operator" => "bool", "active" => "bool" },
                       [[{ "admin" => "true", "operator" => "false", "active" => "true" }, true],
                        [{ "admin" => "false", "operator" => "true", "active" => "true" }, false],
                        [{ "admin" => "false", "operator" => "false", "active" => "true" }, false],
                        [{ "admin" => "true", "operator" => "false", "active" => "false" }, false]])

    result = Synthesizer.synthesize(facts)

    assert_equal "synthesized", result.fetch("status")
    assert_equal %w[active admin], atom_names(result.fetch("expression"))
    assert_equal 3, result.fetch("size")
  end

  def test_constant_results_need_no_search
    facts = facts_from({ "flag" => "bool" }, [[{ "flag" => "true" }, false], [{ "flag" => "false" }, false]])

    assert_equal({ "status" => "constant_result", "expression" => "false", "size" => 1, "candidates" => ["false"], "atom_classes" => 0 },
                 Synthesizer.synthesize(facts))
  end

  def test_contradictory_observations_are_reported_not_searched
    facts = facts_from({ "flag" => "bool" }, [[{ "flag" => "true" }, true]]).merge("insufficient_observation_groups" => [[{ "result" => true }, { "result" => false }]])

    assert_equal "contradictory_observations", Synthesizer.synthesize(facts).fetch("status")
  end

  # 識別子は観測時に匿名の連番へ正規化されている。定数との比較（owner_id == 1）は意味を持たないため、変数どうしの比較を選ぶ。
  def test_prefers_comparing_two_variables_over_comparing_an_anonymised_id_with_a_constant
    facts = facts_from({ "owner_id" => "int", "viewer_id" => "int" },
                       [[{ "owner_id" => "1", "viewer_id" => "1" }, true], [{ "owner_id" => "1", "viewer_id" => "2" }, false],
                        [{ "owner_id" => "2", "viewer_id" => "2" }, true]])

    result = Synthesizer.synthesize(facts)

    assert_equal "(owner_id == viewer_id)", result.fetch("expression")
  end

  def test_lists_observationally_equivalent_alternatives_as_ambiguity
    facts = facts_from({ "has_role" => "bool", "role_row_exists" => "bool" },
                       [[{ "has_role" => "true", "role_row_exists" => "true" }, true], [{ "has_role" => "false", "role_row_exists" => "false" }, false]])

    result = Synthesizer.synthesize(facts)

    assert_equal %w[has_role role_row_exists], result.fetch("candidates").sort
  end

  def test_set_membership_and_string_equality_atoms
    facts = facts_from({ "roles" => "Set[int]", "status" => "str" },
                       [[{ "roles" => "Set(0)", "status" => "\"employed\"" }, true], [{ "roles" => "Set(1)", "status" => "\"employed\"" }, false],
                        [{ "roles" => "Set(0)", "status" => "\"retired\"" }, false]])

    assert_equal ["roles.contains(0)", "(status == \"employed\")"].sort, atom_names(Synthesizer.synthesize(facts).fetch("expression"))
  end

  def test_gives_up_within_a_stated_budget_instead_of_running_forever
    variables = (0..5).to_h { ["v#{_1}", "bool"] }
    parity = (0...64).map { |bits| [(0..5).to_h { |index| ["v#{index}", (bits[index] == 1).to_s] }, bits.to_s(2).count("1").odd?] }

    result = Synthesizer.synthesize(facts_from(variables, parity), max_size: 5)

    assert_equal "no_expression_within_budget", result.fetch("status")
  end
  SQL_ROLE = "sql_role_rows_0a1b2c_role"
  SQL_NIL = "sql_role_rows_0a1b2c_granted_is_nil"

  # 実行の痕跡（SQL が行を返したか）は、結果と完全に相関するが認可の理由ではない。理由になる変数で説明できるならそちらを選ぶ。
  def test_by_tier_prefers_a_domain_reason_over_an_execution_trace
    facts = facts_from({ SQL_ROLE => "Set[int]", SQL_NIL => "bool" },
                       [[{ SQL_ROLE => "Set(0)", SQL_NIL => "false" }, true],
                        [{ SQL_ROLE => "Set(1)", SQL_NIL => "true" }, false],
                        [{ SQL_ROLE => "Set()", SQL_NIL => "true" }, false]])

    plain = Synthesizer.synthesize(facts)
    tiered = Synthesizer.synthesize_by_tier(facts)

    assert_equal "not(#{SQL_NIL})", plain.fetch("expression")
    assert_equal "#{SQL_ROLE}.contains(0)", tiered.fetch("expression")
    assert_equal "sql_result", tiered.fetch("highest_tier_used")
  end

  def test_by_tier_falls_back_to_an_execution_trace_when_nothing_else_explains_the_rows
    facts = facts_from({ SQL_NIL => "bool", "unrelated" => "bool" },
                       [[{ SQL_NIL => "false", "unrelated" => "true" }, true],
                        [{ SQL_NIL => "false", "unrelated" => "false" }, true],
                        [{ SQL_NIL => "true", "unrelated" => "true" }, false]])

    result = Synthesizer.synthesize_by_tier(facts)

    assert_equal "not(#{SQL_NIL})", result.fetch("expression")
    assert_equal "execution_trace", result.fetch("highest_tier_used")
  end

  # 識別子は観測時に匿名の連番になるため、record_id == 8 は規則ではなく観測した入力に固有の偶然。
  def test_by_tier_avoids_comparing_an_anonymised_id_with_a_constant
    facts = facts_from({ "record_id" => "int", "admin" => "bool" },
                       [[{ "record_id" => "8", "admin" => "true" }, true],
                        [{ "record_id" => "5", "admin" => "false" }, false],
                        [{ "record_id" => "6", "admin" => "false" }, false]])

    result = Synthesizer.synthesize_by_tier(facts)

    assert_equal "admin", result.fetch("expression")
    refute result.fetch("id_literals_allowed")
  end

  def test_report_makes_grammar_budget_cost_and_minimality_scope_explicit
    facts = facts_from({ "admin" => "bool", "active" => "bool" },
                       [[{ "admin" => "true", "active" => "true" }, true],
                        [{ "admin" => "false", "active" => "true" }, false]])
    report = Synthesizer.synthesize_with_report(facts, max_size: 5, max_classes: 1000)

    assert_equal "synthesized", report.fetch("status")
    assert_equal %w[not and or], report.dig("grammar", "connectives")
    assert_equal 5, report.dig("budget", "max_expression_size")
    assert_equal 1000, report.dig("budget", "max_equivalence_classes")
    assert_equal 2, report.dig("budget", "observed_rows")
    assert_equal false, report.dig("budget", "truncated")
    assert_equal "minimal_within_declared_grammar_and_budget", report.dig("minimality", "guarantee")
    assert_equal false, report.dig("minimality", "search_truncated")
    assert_operator report.fetch("candidate_semantic_cost"), :>=, report.fetch("size")
    assert_equal "truth_vector_equivalence_classes", report.dig("version_space", "representation")
    assert_equal true, report.dig("version_space", "symbolic")
    assert_operator report.dig("baseline", "majority_accuracy"), :<=, 1.0
  end

  def test_report_marks_size_bound_truncation_instead_of_claiming_nonexistence
    variables = (0..5).to_h { ["v#{_1}", "bool"] }
    parity = (0...64).map { |bits| [(0..5).to_h { |index| ["v#{index}", (bits[index] == 1).to_s] }, bits.to_s(2).count("1").odd?] }
    report = Synthesizer.synthesize_with_report(facts_from(variables, parity), max_size: 5, check_distinguishability: false)

    assert_equal "no_expression_within_budget", report.fetch("status")
    assert_equal true, report.dig("minimality", "search_truncated")
    assert_equal "none_within_budget", report.dig("minimality", "guarantee")
    assert_equal true, report.dig("budget", "truncated")
    assert_equal 5, report.dig("budget", "max_expression_size")
  end

  # #23 Criterion 4: comparable data for the old observational-only baseline
  # and the semantic-cost ranking. The trace shortcut fits every training row
  # and wins on node count, but has the wrong holdout behaviour.
  def test_baseline_comparison_quantifies_semantic_cost_against_the_observational_baseline
    skip "z3 is not installed" unless z3_available?

    variables = [{ "name" => "owner_id", "type" => "int" }, { "name" => "viewer_id", "type" => "int" },
                 { "name" => "sql_roles_abc123_row_count", "type" => "int" }]
    facts = {
      "variables" => variables,
      "insufficient_observation_groups" => [],
      "rows" => [
        { "values" => { "owner_id" => "1", "viewer_id" => "1", "sql_roles_abc123_row_count" => "1" }, "result" => true },
        { "values" => { "owner_id" => "2", "viewer_id" => "1", "sql_roles_abc123_row_count" => "0" }, "result" => false },
        { "values" => { "owner_id" => "2", "viewer_id" => "2", "sql_roles_abc123_row_count" => "2" }, "result" => true },
        { "values" => { "owner_id" => "3", "viewer_id" => "1", "sql_roles_abc123_row_count" => "0" }, "result" => false }
      ]
    }
    holdout = {
      "variables" => variables,
      "rows" => [
        { "values" => { "owner_id" => "4", "viewer_id" => "4", "sql_roles_abc123_row_count" => "0" }, "result" => true },
        { "values" => { "owner_id" => "5", "viewer_id" => "4", "sql_roles_abc123_row_count" => "1" }, "result" => false }
      ]
    }
    report = Synthesizer.synthesize_with_report(facts, max_size: 6, holdout:, check_sygus: true)

    comparison = report.fetch("baseline_comparison")
    assert_equal "(sql_roles_abc123_row_count > 0)", report.fetch("expression")
    assert_equal "observational_size_minimal", comparison.dig("baseline", "name")
    assert_equal "(sql_roles_abc123_row_count > 0)", comparison.dig("baseline", "expression")
    assert_equal 0.0, comparison.dig("baseline", "holdout_accuracy")
    assert_equal "(owner_id == viewer_id)", comparison.dig("semantic_cost_selection", "expression")
    assert_equal 1.0, comparison.dig("semantic_cost_selection", "holdout_accuracy")
    assert_equal true, comparison.dig("semantic_cost_selection", "differs_from_baseline")
    assert_operator comparison.dig("semantic_cost_selection", "semantic_cost_delta_vs_baseline"), :<, 0
    assert_equal 3, report.dig("semantic_selection", "selected", "semantic_cost")
    assert_equal "(owner_id == viewer_id)", report.fetch("recommended_expression")
    assert_equal "semantic_cost_ranking", report.fetch("recommended_selection")
    assert_equal "distinguishable", report.dig("distinguishability", "status")
    assert_equal true, report.dig("distinguishability", "pairs").all? { _1.dig("witness_verification", "status") == "verified" }
    # The integer domain fixture cannot be exported to the boolean SyGuS grammar.
    assert_equal "unsupported", report.dig("sygus", "status")
    assert_equal "not_checked_by_baseline", comparison.dig("semantic_checks", "baseline", "smt")
    assert_equal "unsupported", comparison.dig("semantic_checks", "new", "sygus")
  end

  # #23 Criterion 4: a truncated search must not look like a minimality proof.
  def test_cutoff_comparison_separates_search_truncation_from_minimality_scope
    variables = (0..5).to_h { ["v#{_1}", "bool"] }
    parity = (0...64).map { |bits| [(0..5).to_h { |index| ["v#{index}", (bits[index] == 1).to_s] }, bits.to_s(2).count("1").odd?] }
    report = Synthesizer.synthesize_with_report(facts_from(variables, parity), max_size: 5,
                                                 check_distinguishability: false, check_sygus: false)

    assert_equal "no_expression_within_budget", report.fetch("status")
    assert_equal true, report.dig("minimality", "search_truncated")
    assert_equal "none_within_budget", report.dig("minimality", "guarantee")
    assert_equal true, report.dig("budget", "truncated")
    comparison = report.fetch("baseline_comparison")
    assert_equal "no_expression_within_budget", comparison.dig("baseline", "status")
    assert_equal false, comparison.dig("baseline", "reports_truncation_scope")
    assert_equal true, comparison.dig("cutoff", "new_reports_search_truncated")
    assert_equal "none_within_budget", comparison.dig("cutoff", "new_guarantee")
  end

  def test_sygus_candidate_is_added_only_when_it_matches_the_observations
    binary = ENV["CVC5_BIN"].to_s
    skip "set CVC5_BIN to a cvc5 binary to run the real SyGuS comparison" if binary.empty?
    if Synthesizer::SyGuS.wsl_required?(binary)
      skip "WSL is unavailable for the Linux cvc5 binary" unless system("wsl", "-e", "test", "-x", binary, out: File::NULL, err: File::NULL)
    elsif !system(binary, "--version", out: File::NULL, err: File::NULL)
      skip "cvc5 binary is not runnable"
    end

    facts = facts_from({ "x" => "bool", "y" => "bool" },
                       [[{ "x" => "true", "y" => "false" }, true],
                        [{ "x" => "false", "y" => "true" }, true],
                        [{ "x" => "true", "y" => "true" }, false],
                        [{ "x" => "false", "y" => "false" }, false]])
    report = Synthesizer.synthesize_with_report(facts, check_distinguishability: false, check_sygus: true)

    assert_equal "candidate", report.dig("sygus", "status"), report.dig("sygus", "detail")
    candidate = report.dig("sygus", "expression")
    assert_equal true, report.dig("semantic_selection", "includes_sygus_candidate")
    record = report.dig("semantic_selection", "ranking").find { _1.fetch("source") == "sygus_candidate" }
    assert_equal candidate, record.fetch("expression")
    facts.fetch("rows").each do |row|
      assert_equal row.fetch("result"), RailsFormal::PolicyExpression.evaluate_row(RailsFormal::PolicyExpression.parse(candidate), row.fetch("values"))
    end
  end

  def test_non_boolean_sygus_export_is_explicitly_unsupported
    facts = facts_from({ "used" => "int" }, [[{ "used" => "0" }, false], [{ "used" => "2" }, true]])
    report = Synthesizer.synthesize_with_report(facts, check_distinguishability: false, check_sygus: true)

    assert_equal "unsupported", report.dig("sygus", "status")
    assert_includes report.dig("sygus", "reason"), "non-boolean"
    refute_equal "candidate", report.dig("sygus", "status")
  end

  def test_report_exposes_ambiguity_and_handles_a_missing_smt_solver_without_overclaiming
    facts = facts_from({ "has_role" => "bool", "role_row_exists" => "bool" },
                       [[{ "has_role" => "true", "role_row_exists" => "true" }, true],
                        [{ "has_role" => "false", "role_row_exists" => "false" }, false]])
    report = Synthesizer.synthesize_with_report(facts, check_distinguishability: true)

    assert_operator report.fetch("candidates").length, :>, 1
    assert_includes %w[distinguishable equivalent_over_allowed_domain distinguishable_unverified solver_unavailable unknown],
                    report.dig("distinguishability", "status")
    assert_equal report.fetch("candidates").length, report.dig("version_space", "consistent_candidates")
    assert_equal 2, report.dig("version_space", "row_count")
  end

  def test_baseline_is_reported_so_a_high_raw_accuracy_is_not_treated_as_synthesis_success
    facts = facts_from({ "flag" => "bool" }, [[{ "flag" => "true" }, true]] * 9 + [[{ "flag" => "false" }, false]])
    report = Synthesizer.synthesize_with_report(facts, check_distinguishability: false)

    assert_equal 0.9, report.dig("baseline", "majority_accuracy")
    assert_equal true, report.dig("baseline", "majority_constant")
  end

  def z3_available?
    executable = ENV["Z3_BIN"] || "z3"
    system(executable, "--version", out: File::NULL, err: File::NULL)
  end

  # #23 The report must be backed by a real SMT call, not only a status label.
  def test_real_z3_finds_a_concrete_witness_between_consistent_candidates
    skip "z3 is not installed" unless z3_available?

    facts = facts_from({ "has_role" => "bool", "role_row_exists" => "bool" },
                       [[{ "has_role" => "true", "role_row_exists" => "true" }, true],
                        [{ "has_role" => "false", "role_row_exists" => "false" }, false]])
    report = Synthesizer.synthesize_with_report(facts, check_distinguishability: true)

    assert_equal "synthesized", report.fetch("status")
    assert_equal "distinguishable", report.dig("distinguishability", "status")
    pair = report.dig("distinguishability", "pairs").first
    assert_equal "distinguishable", pair.fetch("status")
    witness = pair.fetch("witness")
    left = RailsFormal::PolicyExpression.evaluate_row(RailsFormal::PolicyExpression.parse(pair.fetch("left")), witness.transform_values(&:to_s))
    right = RailsFormal::PolicyExpression.evaluate_row(RailsFormal::PolicyExpression.parse(pair.fetch("right")), witness.transform_values(&:to_s))
    refute_equal left, right
    assert_equal true, report.dig("version_space", "symbolic")
  end

  # #23 Real SyGuS: cvc5 solves the exported boolean grammar independently of
  # the enumerative search. It is a cross-check, not the source of the
  # minimality guarantee.
  def test_solver_exit_and_response_must_support_the_claim
    ok = Struct.new(:success?).new(true)
    failed = Struct.new(:success?).new(false)
    candidate = "((define-fun f () Bool true))"
    parser = Synthesizer::SyGuS
    assert_equal "solver_error", parser.parse_output(candidate, failed).fetch("status")
    ["", "unexpected", candidate.chop, candidate + " trailing"].each do |output|
      assert_equal "solver_error", parser.parse_output(output, ok).fetch("status")
    end
    assert_equal "candidate", parser.parse_output(candidate, ok).fetch("status")
    %w[unknown fail].each { |text| assert_equal "unknown", parser.parse_output(text, ok).fetch("status") }
    assert_equal "no_solution", parser.parse_output("infeasible", ok).fetch("status")
  end

  def test_solver_candidate_is_checked_against_the_grammar_and_observations
    facts = { "variables" => [{ "name" => "admin", "type" => "bool" }],
              "rows" => [{ "values" => { "admin" => "true" }, "result" => true }] }
    status = Struct.new(:success?).new(true)
    ["false", "(or admin undeclared)"].each do |body|
      output = "((define-fun f ((admin Bool)) Bool #{body}))"
      result = Synthesizer::SyGuS.parse_output(output, status, facts: facts)
      assert_equal "solver_error", result.fetch("status")
      refute result.key?("expression")
    end
  end

  def test_captured_cvc5_sygus_output_is_parsed_into_the_declared_grammar
    output = File.read(File.join(ROOT, "test/fixtures/sygus/cvc5_boolean_candidate.txt"))
    status = Struct.new(:success?).new(true)
    parsed = Synthesizer::SyGuS.parse_output(output, status)
    assert_equal "candidate", parsed.fetch("status")
    assert_equal "admin", parsed.fetch("expression")
  end

  def test_captured_sygus_timeout_is_not_reported_as_a_candidate_or_a_proof
    status = Struct.new(:success?).new(false)
    parsed = Synthesizer::SyGuS.parse_output("cvc5 interrupted by timeout.\n", status)

    assert_equal "timeout", parsed.fetch("status")
    assert_nil parsed["expression"]
  end

  def test_real_sygus_nullary_function_and_contradictory_observations
    skip "set CVC5_BIN for real SyGuS" if ENV["CVC5_BIN"].to_s.empty?
    facts = { "variables" => [], "rows" => [{ "values" => {}, "result" => true }] }
    candidate = Synthesizer::SyGuS.solve(facts)
    assert_equal "candidate", candidate.fetch("status")
    assert_equal "true", candidate.fetch("expression")
    facts.fetch("rows") << { "values" => {}, "result" => false }
    assert_equal "no_solution", Synthesizer::SyGuS.solve(facts).fetch("status")
  end

  def test_real_sygus_solver_synthesizes_within_the_declared_boolean_grammar
    binary = ENV["CVC5_BIN"].to_s
    skip "set CVC5_BIN to a cvc5 binary to run the real SyGuS check" if binary.empty?
    if Synthesizer::SyGuS.wsl_required?(binary)
      skip "WSL is unavailable for the Linux cvc5 binary" unless system("wsl", "-e", "test", "-x", binary, out: File::NULL, err: File::NULL)
    elsif !system(binary, "--version", out: File::NULL, err: File::NULL)
      skip "cvc5 binary is not runnable"
    end

    facts = facts_from({ "x" => "bool", "y" => "bool" },
                       [[{ "x" => "true", "y" => "false" }, true],
                        [{ "x" => "false", "y" => "true" }, true],
                        [{ "x" => "true", "y" => "true" }, false],
                        [{ "x" => "false", "y" => "false" }, false]])
    report = Synthesizer.synthesize_with_report(facts, check_sygus: true, check_distinguishability: false)

    assert_equal "candidate", report.dig("sygus", "status"), report.dig("sygus", "detail")
    expression = report.dig("sygus", "expression")
    assert_equal(Synthesizer::SyGuS.wsl_required?(binary) ? "cvc5-wsl" : "cvc5", report.dig("sygus", "solver"))
    node = RailsFormal::PolicyExpression.parse(expression)
    facts.fetch("rows").each do |row|
      assert_equal row.fetch("result"), RailsFormal::PolicyExpression.evaluate_row(node, row.fetch("values")), "SyGuS candidate #{expression} disagrees on #{row.inspect}"
    end
    refute_match(/ite|let/, expression)
  end

  def test_substitutions_and_class_admission_respect_explicit_limits
    facts = facts_from({ "a" => "bool", "b" => "int" },
                       [[{ "a" => "true", "b" => "1" }, true], [{ "a" => "false", "b" => "0" }, false]])
    result = Synthesizer.synthesize(facts, max_size: 1)
    assert_equal ["a"], result.fetch("candidates")
    assert_includes Synthesizer.synthesize(facts, max_size: 3).fetch("candidates"), "(b > 0)"

    flags = facts_from({ "a" => "bool", "b" => "bool" },
                       [[{ "a" => "true", "b" => "false" }, false],
                        [{ "a" => "false", "b" => "true" }, true],
                        [{ "a" => "false", "b" => "false" }, false]])
    report = Synthesizer.synthesize_with_report(flags, max_classes: 1, check_sygus: false)
    assert_equal "no_expression_within_budget", report.fetch("status")
    assert_equal 1, report.dig("budget", "registered_classes")
    assert_equal true, report.dig("budget", "truncated")
    assert_equal "no_candidates", report.dig("distinguishability", "status")
    assert_equal "b", Synthesizer.synthesize(flags, max_classes: 2).fetch("expression")
    assert_raises(ArgumentError) { Synthesizer.synthesize(flags, max_size: 0) }
    assert_raises(ArgumentError) { Synthesizer.synthesize(flags, max_classes: 0) }

    flags.fetch("rows").each { |row| row["result"] = row.fetch("values").fetch("a") == "true" }
    early = Synthesizer.synthesize_with_report(flags, max_classes: 1, check_sygus: false)
    assert_equal "a", early.fetch("expression")
    assert_equal 1, early.dig("minimality", "minimal_size")
    assert_equal true, early.dig("budget", "truncated")
    assert_equal 1, early.dig("budget", "registered_classes")
  end

  def test_all_two_input_boolean_functions_against_unpruned_enumeration
    # Enumerate ordered syntax trees, retaining even identical results and
    # symmetric operands. This oracle never uses the synthesizer's vectors.
    inputs = [false, true].repeated_permutation(2).to_a
    trees = { 1 => inputs.transpose + [[true] * 4, [false] * 4] }
    (2..9).each do |size|
      trees[size] = trees.fetch(size - 1).map { |values| values.map { |v| !v } }
      (1..size - 2).each do |width|
        trees.fetch(width).product(trees.fetch(size - 1 - width)) do |left, right|
          trees[size] << left.zip(right).map { |a, b| a && b }
          trees[size] << left.zip(right).map { |a, b| a || b }
        end
      end
    end
    [false, true].repeated_permutation(4) do |target|
      minimum = trees.find { |_, values| values.include?(target) }.first
      rows = inputs.zip(target).map { |(x, y), label| [{ "x" => x.to_s, "y" => y.to_s }, label] }
      facts = facts_from({ "x" => "bool", "y" => "bool" }, rows)
      result = Synthesizer.synthesize(facts, max_size: minimum)
      assert_equal minimum, result.fetch("size"), target.inspect
      assert Synthesizer.consistent_on_rows?(facts, result.fetch("expression"))
      next if minimum == 1

      cutoff = Synthesizer.synthesize(facts, max_size: minimum - 1)
      assert_equal "no_expression_within_budget", cutoff.fetch("status")
    end
  end

  def test_observation_integrity_precedes_minimality
    facts = facts_from({ "x" => "bool" }, [[{ "x" => "true" }, "false"], [{ "x" => "true" }, true]])
    assert_raises(ArgumentError) { Synthesizer.synthesize(facts) }
    facts.fetch("rows").first["result"] = false
    report = Synthesizer.synthesize_with_report(facts, check_sygus: false)
    assert_equal "contradictory_observations", report.fetch("status")
    assert_equal false, report.dig("budget", "truncated")
    assert_equal "inconsistent_observations", report.dig("minimality", "guarantee")
  end

  def test_disabled_distinguishing_check_is_not_a_singleton_claim
    facts = facts_from({ "a" => "bool", "b" => "bool" },
                       [[{ "a" => "true", "b" => "true" }, true], [{ "a" => "false", "b" => "false" }, false]])
    report = Synthesizer.synthesize_with_report(facts, check_sygus: false, check_distinguishability: false)
    assert_equal "not_requested", report.dig("distinguishability", "status")
    assert_nil report.dig("distinguishability", "any_distinguishable")
    assert_equal "single_candidate", Synthesizer.distinguish_candidates(facts, ["a"]).fetch("status")
    assert_equal "no_candidates", Synthesizer.distinguish_candidates(facts, []).fetch("status")
  end
end
