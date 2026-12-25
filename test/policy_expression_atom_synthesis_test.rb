# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/policy_expression_atom_synthesis"

class PolicyExpressionAtomSynthesisTest < Minitest::Test
  Synthesis = RailsFormal::PolicyExpressionAtomSynthesis
  Synthesizer = RailsFormal::PolicyExpressionSynthesizer
  E = RailsFormal::PolicyExpressionEvaluation
  PE = RailsFormal::PolicyExpression
  SQL = "sql_orders_0a1b2c"

  def facts_from(variables, rows)
    { "variables" => variables.map { |name, type| { "name" => name, "type" => type } },
      "insufficient_observation_groups" => [],
      "rows" => rows.map { |values, result| { "example" => "row", "values" => values, "result" => result } } }
  end

  # 行為者 ID が所有者集合に含まれるときだけ true。機械側の原子は contains(観測した定数) と ID == ID だけなので、
  # 「集合が変数を含む」は 3 通りの (ID == 定数 and contains(定数)) を or でつなぐ大きな式にしかならない。
  def ownership_facts
    rows = [[1, [1], true], [2, [2], true], [3, [3], true], [1, [2], false], [2, [1], false], [3, [1], false], [1, [3], false]]
    facts_from({ "actor_user_id" => "int", "owner_user_id" => "Set[int]" },
               rows.map { |actor, owners, result| [{ "actor_user_id" => actor.to_s, "owner_user_id" => "Set(#{owners.join(', ')})" }, result] })
  end

  def atom(source) = PE.parse(source)

  def test_without_extra_atoms_it_returns_exactly_what_synthesize_by_tier_returns
    facts = facts_from({ "admin" => "bool", "operator" => "bool", "actor_user_id" => "int", "owner_user_id" => "int", "#{SQL}_one" => "bool" },
                       [[{ "admin" => "true", "operator" => "false", "actor_user_id" => "1", "owner_user_id" => "1", "#{SQL}_one" => "true" }, true],
                        [{ "admin" => "false", "operator" => "true", "actor_user_id" => "1", "owner_user_id" => "2", "#{SQL}_one" => "true" }, false],
                        [{ "admin" => "false", "operator" => "false", "actor_user_id" => "2", "owner_user_id" => "2", "#{SQL}_one" => "false" }, true],
                        [{ "admin" => "true", "operator" => "false", "actor_user_id" => "2", "owner_user_id" => "1", "#{SQL}_one" => "false" }, true]])

    baseline = Synthesizer.synthesize_by_tier(facts)
    wrapped = Synthesis.synthesize_by_tier(facts, [])

    assert_equal "synthesized", baseline.fetch("status")
    assert_equal baseline.slice("status", "expression", "size", "candidates", "max_tier_allowed", "highest_tier_used", "id_literals_allowed"),
                 wrapped.slice("status", "expression", "size", "candidates", "max_tier_allowed", "highest_tier_used", "id_literals_allowed")
    assert_empty wrapped.fetch("extra_atoms_used")
  end

  def test_an_extra_atom_makes_an_otherwise_unreachable_expression_small
    facts = ownership_facts

    without_atom = Synthesis.synthesize_by_tier(facts, [], max_size: 9)
    with_atom = Synthesis.synthesize_by_tier(facts, [atom("owner_user_id.contains(actor_user_id)")], max_size: 9)

    assert_equal "no_expression_within_budget", without_atom.fetch("status")
    assert_equal "synthesized", with_atom.fetch("status")
    assert_equal "owner_user_id.contains(actor_user_id)", with_atom.fetch("expression")
    assert_equal 3, with_atom.fetch("size")
    assert_equal ["owner_user_id.contains(actor_user_id)"], with_atom.fetch("extra_atoms_used")
    assert_equal "domain_state", with_atom.fetch("highest_tier_used")
    assert_equal false, with_atom.fetch("id_literals_allowed")
  end

  def test_an_extra_atom_above_the_allowed_tier_is_used_only_when_the_tier_is_reached
    facts = facts_from({ "actor_user_id" => "int", "#{SQL}_member" => "Set[int]", "other" => "bool" },
                       [[{ "actor_user_id" => "1", "#{SQL}_member" => "Set(1)", "other" => "false" }, true],
                        [{ "actor_user_id" => "2", "#{SQL}_member" => "Set(1)", "other" => "false" }, false],
                        [{ "actor_user_id" => "2", "#{SQL}_member" => "Set(2)", "other" => "true" }, true],
                        [{ "actor_user_id" => "1", "#{SQL}_member" => "Set(2)", "other" => "true" }, false]])
    sql_atom = atom("#{SQL}_member.contains(actor_user_id)")

    result = Synthesis.synthesize_by_tier(facts, [sql_atom], max_size: 3)

    assert_equal "sql_result", result.fetch("max_tier_allowed")
    assert_equal "sql_result", result.fetch("highest_tier_used")
    assert_equal [PE.to_quint(sql_atom)], result.fetch("extra_atoms_used")
  end

  def test_an_emptiness_check_of_a_sql_result_is_gated_as_an_execution_trace
    facts = facts_from({ "#{SQL}_member" => "Set[int]", "other" => "bool" },
                       [[{ "#{SQL}_member" => "Set(1)", "other" => "false" }, true], [{ "#{SQL}_member" => "Set()", "other" => "false" }, false],
                        [{ "#{SQL}_member" => "Set(2)", "other" => "true" }, true], [{ "#{SQL}_member" => "Set()", "other" => "true" }, false]])
    reversed = atom("0 < #{SQL}_member.size()")

    result = Synthesis.synthesize_by_tier(facts, [reversed], max_size: 5)

    assert_equal "execution_trace", result.fetch("max_tier_allowed")
    assert_equal "execution_trace", result.fetch("strict_highest_tier_used")
  end

  def test_an_extra_atom_with_the_same_observations_as_a_smaller_machine_atom_does_not_change_the_expression
    facts = facts_from({ "admin" => "bool", "operator" => "bool" },
                       [[{ "admin" => "true", "operator" => "false" }, true], [{ "admin" => "false", "operator" => "true" }, false],
                        [{ "admin" => "false", "operator" => "false" }, false]])

    machine_only = Synthesis.synthesize_by_tier(facts, [])
    with_longer_twin = Synthesis.synthesize_by_tier(facts, [atom("admin == true")])

    assert_equal "admin", machine_only.fetch("expression")
    assert_equal "admin", with_longer_twin.fetch("expression")
    assert_empty with_longer_twin.fetch("extra_atoms_used")
  end

  # 結果列が WHERE の絞り込みキー（行為者の ID）を含むのは SQL が行を返したときだけ。名前の上では sql_result の所属関係に見えるが、
  # 観測の上では row_count > 0 と同じ真偽列で、実行の痕跡と区別できない。
  def sql_mirror_facts
    rows = [[1, [1], 1, true], [2, [2], 1, true], [3, [], 0, false], [4, [], 0, false]]
    facts_from({ "actor_user_id" => "int", "#{SQL}_member" => "Set[int]", "#{SQL}_row_count" => "int" },
               rows.map { |actor, members, count, result| [{ "actor_user_id" => actor.to_s, "#{SQL}_member" => "Set(#{members.join(', ')})", "#{SQL}_row_count" => count.to_s }, result] })
  end

  def test_an_atom_that_mirrors_a_sql_existence_check_is_gated_as_an_execution_trace
    mirror = atom("#{SQL}_member.contains(actor_user_id)")

    gated = Synthesis.synthesize_by_tier(sql_mirror_facts, [mirror])
    ungated = Synthesis.synthesize_by_tier(sql_mirror_facts, [mirror], gate_on_sql_existence_mirrors: false)

    refute_equal PE.to_quint(mirror), gated.fetch("expression")
    assert_empty gated.fetch("extra_atoms_used")
    assert_operator gated.fetch("size"), :>, 3
    assert_equal PE.to_quint(mirror), ungated.fetch("expression")
    assert_equal "sql_result", ungated.fetch("highest_tier_used")
    assert_equal [PE.to_quint(mirror)], ungated.fetch("sql_existence_mirrors_in_expression")
  end

  def test_an_atom_without_sql_variables_is_never_gated_even_when_its_truth_column_matches_an_existence_check
    facts = sql_mirror_facts
    facts["variables"] << { "name" => "employed", "type" => "bool" }
    facts["rows"].each { |row| row["values"]["employed"] = row["result"].to_s }

    result = Synthesis.synthesize_by_tier(facts, [atom("employed == true")])

    assert_empty result.fetch("sql_existence_mirrors_in_expression")
    assert_equal "employed", result.fetch("expression")
    assert_equal false, result.fetch("expression_mirrors_sql_existence")
  end

  def test_extra_atom_that_cannot_be_evaluated_on_the_observations_stops_the_synthesis
    assert_raises(ArgumentError) { Synthesis.synthesize_by_tier(ownership_facts, [atom("owner_user_id.contains(actor_user_id)"), atom("actor_user_id.contains(1)")]) }
  end

  def test_report_makes_the_atom_wrapper_grammar_budget_and_semantic_cost_explicit
    facts = facts_from({ "admin" => "bool", "operator" => "bool" },
                       [[{ "admin" => "true", "operator" => "false" }, true], [{ "admin" => "false", "operator" => "true" }, false]])
    result = Synthesis.synthesize_by_tier(facts, [], max_size: 9)

    assert_equal "synthesized", result.fetch("status")
    assert_equal %w[not and or], result.dig("grammar", "connectives")
    assert_equal 9, result.dig("budget", "max_expression_size")
    assert_operator result.fetch("candidate_semantic_cost"), :>=, result.fetch("size")
    assert_equal "minimal_within_declared_grammar_and_budget", result.dig("minimality", "guarantee")
    assert_equal false, result.dig("minimality", "search_truncated")
    assert_empty result.fetch("extra_atoms_considered")
  end

  def test_independent_comparison_does_not_treat_a_reused_holdout_as_independent
    facts = ownership_facts
    extra = [atom("owner_user_id.contains(actor_user_id)")]

    unverified = Synthesis.compare_with_holdout(facts, extra, holdout: nil)
    assert_equal "unverified_incomplete_split", unverified.fetch("status")
    assert_equal false, unverified.fetch("independent")
    assert_equal "not_observed", unverified.dig("intervention", "status")
    assert_equal %w[llm_only mixed pure_machine], unverified.fetch("metrics").keys.sort

    reused = ownership_facts
    leaked = Synthesis.compare_with_holdout(facts, extra, holdout: reused)
    assert_equal false, leaked.fetch("independent")
    assert_equal "unverified_leaked_split", leaked.fetch("status")
    assert_equal "leaked", leaked.dig("split", "status")
    assert(leaked.dig("split", "issues").any? { _1.include?("same dataset digest") || _1.include?("reuse") })
  end

  def test_a_verified_disjoint_split_compares_all_three_methods_with_provenance
    facts = ownership_facts
    holdout = facts_from({ "actor_user_id" => "int", "owner_user_id" => "Set[int]" },
                         [[{ "actor_user_id" => "4", "owner_user_id" => "Set(4)" }, true],
                          [{ "actor_user_id" => "5", "owner_user_id" => "Set(4)" }, false]])
    extra = [atom("owner_user_id.contains(actor_user_id)")]
    access = { "generation_used_holdout_labels" => false, "selection_used_holdout_labels" => false,
               "evaluation_used_holdout_labels" => true }
    manifest = E.build_manifest(training: facts, holdout: holdout, seed: 11,
                                provenance: { "fixture" => "neutral ownership" }, access: access)

    report = Synthesis.compare_with_holdout(
      facts, extra, holdout: holdout, split_manifest: manifest, access: access,
      seed: 11, llm_provenance: { "model" => "neutral-fixture-llm", "budget" => { "tokens" => 64 } }
    )

    assert_equal "verified", report.dig("split", "status")
    assert_equal true, report.fetch("independent")
    assert_equal 11, report.dig("method_provenance", "llm", "seed")
    assert_equal "neutral-fixture-llm", report.dig("method_provenance", "llm", "model")
    assert_equal({ "tokens" => 64 }, report.dig("method_provenance", "llm", "budget"))
    assert_equal %w[llm_only mixed pure_machine], report.fetch("metrics").keys.sort
    refute_nil report.dig("metrics", "mixed", "holdout_accuracy")
    assert_equal 2, report.dig("metrics", "mixed", "holdout_rows")
    assert_equal 0, report.dig("metrics", "mixed", "unscored_rows")
    assert_includes %w[no_holdout_difference mixed_better_on_holdout mixed_better_than_llm_only pure_machine_better_on_holdout],
                    report.fetch("status")
    assert_equal false, report.dig("promotion", "allowed")
  end

  def test_synthetic_llm_provenance_is_recorded_without_a_superiority_claim
    facts = ownership_facts
    holdout = facts_from({ "actor_user_id" => "int", "owner_user_id" => "Set[int]" },
                         [[{ "actor_user_id" => "4", "owner_user_id" => "Set(4)" }, true],
                          [{ "actor_user_id" => "5", "owner_user_id" => "Set(4)" }, false]])
    access = { "generation_used_holdout_labels" => false, "selection_used_holdout_labels" => false,
               "evaluation_used_holdout_labels" => true }
    manifest = E.build_manifest(training: facts, holdout: holdout, seed: 3,
                                provenance: { "fixture" => "neutral ownership" }, access: access)
    report = Synthesis.compare_with_holdout(
      facts, [atom("owner_user_id.contains(actor_user_id)")], holdout: holdout, split_manifest: manifest,
      access: access, seed: 3, llm_provenance: { "model" => "synthetic-atoms", "budget" => { "tokens" => 1 }, "synthetic" => true }
    )
    assert_equal "evaluated_synthetic_llm_no_superiority_claim", report.fetch("status")
    assert_equal false, report.fetch("superiority_claimed")
  end

  def test_a_proxy_extra_atom_is_reported_as_proxy_even_when_the_expression_fits
    facts = ownership_facts
    extra = [atom("owner_user_id.contains(actor_user_id)")]
    report = Synthesis.compare_with_holdout(
      facts, extra, holdout: ownership_facts,
      intervention_support: { "owner_user_id.contains(actor_user_id)" => { "status" => "proxy" } }
    )
    assert_equal "proxy_atom_used", report.dig("intervention", "status")
  end

  def test_a_missing_holdout_cannot_be_promoted_to_a_mixed_better_verdict
    facts = ownership_facts
    report = Synthesis.compare_with_holdout(facts, [atom("owner_user_id.contains(actor_user_id)")], holdout: nil)
    refute_equal "mixed_better_on_holdout", report.fetch("status")
    assert_equal "unverified_incomplete_split", report.fetch("status")
  end
end
