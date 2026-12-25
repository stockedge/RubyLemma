# frozen_string_literal: true

require "digest"
require "minitest/autorun"
require_relative "../lib/rails_formal/domain_synthesis"

class DomainSynthesisTest < Minitest::Test
  D = RailsFormal::DomainSynthesis

  def vocabulary
    [
      { "name" => "actor_role", "concept" => "actor", "type" => "enum", "relation" => "attribute", "provenance" => "reviewed:domain-model", "evaluation_point" => "pre_state" },
      { "name" => "owner_id", "concept" => "owner", "type" => "int", "relation" => "entity", "provenance" => "reviewed:domain-model", "evaluation_point" => "pre_state", "entity_reference" => true },
      { "name" => "used", "concept" => "balance", "type" => "int", "relation" => "attribute", "provenance" => "reviewed:domain-model", "evaluation_point" => "pre_state" },
      { "name" => "request_key", "concept" => "request", "type" => "string", "relation" => "attribute", "provenance" => "reviewed:domain-model", "evaluation_point" => "pre_state", "identifier_constant" => true },
      { "name" => "created_at", "concept" => "audit", "type" => "time", "relation" => "attribute", "provenance" => "reviewed:domain-model", "evaluation_point" => "post_decision" }
    ]
  end

  def test_domain_layer_excludes_identifiers_and_post_decision_features
    report = D::DomainSemanticLayer.new(vocabulary).filter(%w[actor_role owner_id used request_key created_at missing])
    assert_equal %w[actor_role owner_id used], report.fetch("eligible")
    excluded = report.fetch("excluded").to_h { |row| [row.fetch("feature"), row.fetch("status")] }
    assert_equal "excluded_identifier_constant", excluded.fetch("request_key")
    assert_equal "excluded_post_decision", excluded.fetch("created_at")
    assert_equal "unknown", excluded.fetch("missing")
    assert_equal "valid", report.dig("vocabulary_status", "status")
  end

  def test_vocabulary_requires_concept_type_relation_provenance_and_evaluation_time
    incomplete = D::DomainSemanticLayer.new([{ "name" => "role", "type" => "enum", "evaluation_point" => "pre_state" }]).validate_vocabulary
    assert_equal "invalid", incomplete.fetch("status")
    assert(incomplete.fetch("issues").any? { |issue| issue.include?("concept") })
    assert(incomplete.fetch("issues").any? { |issue| issue.include?("provenance") })

    duplicate = vocabulary + [vocabulary.first.merge("concept" => "other")]
    assert(D::DomainSemanticLayer.new(duplicate).validate_vocabulary.fetch("issues").any? { |issue| issue.include?("duplicated") })
  end

  def test_post_outcome_and_unknown_evaluation_points_are_excluded
    layer = D::DomainSemanticLayer.new([
      { "name" => "approved_at", "concept" => "outcome", "type" => "time", "relation" => "attribute", "provenance" => "human", "evaluation_point" => "post_outcome" },
      { "name" => "mystery", "concept" => "unknown", "type" => "int", "relation" => "attribute", "provenance" => "human", "evaluation_point" => "unknown" }
    ])
    assert_equal "excluded_post_decision", layer.classify("approved_at").fetch("status")
    assert_equal "excluded_unknown_point", layer.classify("mystery").fetch("status")
  end

  def test_sql_trace_to_pre_state_predicate_and_unsupported_operator
    layer = D::DomainSemanticLayer.new(vocabulary)
    mapped = layer.sql_trace_to_predicate(
      "operation" => "select", "table" => "employees", "columns" => ["leave_used"],
      "evaluation_point" => "pre_state",
      "filters" => [{ "column" => "id", "operator" => "=", "value" => "actor_id" }]
    )
    assert_equal "mapped", mapped.fetch("status")
    assert_equal true, mapped.fetch("eligible_for_synthesis")
    assert_includes mapped.fetch("predicate"), "employees.leave_used"
    assert_equal "pre_state", mapped.fetch("evaluation_point")

    unsupported = layer.sql_trace_to_predicate("operation" => "insert", "table" => "employees")
    assert_equal "unsupported", unsupported.fetch("status")
    assert_equal false, unsupported.fetch("eligible_for_synthesis")
  end

  def test_sql_aggregates_and_post_decision_traces_are_diagnostic_only
    layer = D::DomainSemanticLayer.new(vocabulary)
    aggregate = layer.sql_trace_to_predicate("operation" => "select", "table" => "orders", "columns" => ["count(*)"], "evaluation_point" => "pre_state")
    assert_equal "diagnostic_only", aggregate.fetch("status")
    assert_equal false, aggregate.fetch("eligible_for_synthesis")

    post = layer.sql_trace_to_predicate("operation" => "select", "table" => "orders", "columns" => ["id"], "evaluation_point" => "post_decision")
    assert_equal "diagnostic_only", post.fetch("status")
    assert_includes post.fetch("reason"), "pre-state"
  end

  def test_sql_inner_join_is_mapped_but_outer_join_is_diagnostic_only
    layer = D::DomainSemanticLayer.new(vocabulary)
    joined = layer.sql_trace_to_predicate(
      "operation" => "select", "table" => "roles", "columns" => ["role"],
      "evaluation_point" => "pre_state",
      "filters" => [{ "column" => "role", "operator" => "=", "value" => "\"admin\"" }],
      "joins" => [{ "table" => "users", "kind" => "inner", "on" => [["id", "user_id"]] }]
    )
    assert_equal "mapped", joined.fetch("status")
    assert_includes joined.fetch("predicate"), "exists users()"
    assert_includes joined.fetch("predicate"), "users.id = roles.user_id"

    outer = layer.sql_trace_to_predicate(
      "operation" => "select", "table" => "roles", "columns" => ["role"],
      "evaluation_point" => "pre_state",
      "joins" => [{ "table" => "users", "kind" => "left", "on" => [["id", "user_id"]] }]
    )
    assert_equal "diagnostic_only", outer.fetch("status")
  end

  def verified_intervention_run(knob:, baseline_outcome: true, intervened_outcome: false)
    payload = {
      "knob" => knob,
      "fixed_conditions" => { "active" => true },
      "isolated" => true,
      "before_state" => { knob => true },
      "after_state" => { knob => false },
      "baseline_outcome" => baseline_outcome,
      "intervened_outcome" => intervened_outcome,
      "comparison_target" => "baseline-run-1"
    }
    payload.merge("evidence_sha256" => RailsFormal::DomainSemanticVerifier.sha256_of(payload))
  end

  def test_candidate_labels_never_promote_training_fit_alone
    training = { "variables" => [{ "name" => "admin", "type" => "bool" }, { "name" => "active", "type" => "bool" }, { "name" => "early", "type" => "bool" }],
                 "rows" => [{ "values" => { "admin" => "true", "active" => "true", "early" => "true" }, "result" => true },
                            { "values" => { "admin" => "false", "active" => "true", "early" => "false" }, "result" => false }] }
    holdout = { "variables" => training.fetch("variables"),
                "rows" => [{ "values" => { "admin" => "true", "active" => "false", "early" => "false" }, "result" => true },
                           { "values" => { "admin" => "false", "active" => "false", "early" => "true" }, "result" => false }] }
    interventions = { "admin" => { "used_knobs" => ["admin"], "causal_knobs" => ["admin"], "evidence" => [verified_intervention_run(knob: "admin")] } }

    only_training = D::DomainSemanticLayer.new(vocabulary).label_candidates(["admin"], training:).first
    assert_equal "unverified", only_training.fetch("label")
    assert_equal false, only_training.fetch("promotion_allowed")
    assert_equal "not_observed", only_training.dig("axes", "holdout_transfer")

    with_both = D::DomainSemanticLayer.new(vocabulary).label_candidates(["admin"], training:, holdout:, interventions:).first
    assert_equal "business_rule_candidate", with_both.fetch("label")
    assert_equal true, with_both.fetch("promotion_allowed")

    coincidence = D::DomainSemanticLayer.new(vocabulary).label_candidates(["early"], training:, holdout:, interventions: { "early" => { "used_knobs" => ["early"], "causal_knobs" => ["early"], "evidence" => [verified_intervention_run(knob: "early")] } }).first
    assert_equal "coincidence", coincidence.fetch("label")
    refute coincidence.fetch("promotion_allowed")
  end

  def test_execution_trace_or_non_causal_conditions_are_labelled_as_proxy
    training = { "variables" => [{ "name" => "sql_rows_0a1b2c_one", "type" => "bool" }],
                 "rows" => [{ "values" => { "sql_rows_0a1b2c_one" => "true" }, "result" => true },
                            { "values" => { "sql_rows_0a1b2c_one" => "false" }, "result" => false }] }
    holdout = training
    layer = D::DomainSemanticLayer.new(vocabulary)
    trace = layer.label_candidates(["sql_rows_0a1b2c_one"], training:, holdout:).first
    assert_equal "proxy", trace.fetch("label")
    assert_equal "execution_trace", trace.fetch("highest_atom_tier")
    refute trace.fetch("promotion_allowed")

    non_causal = layer.label_candidates(["sql_rows_0a1b2c_one"], training:, holdout:, interventions: { "sql_rows_0a1b2c_one" => { "used_knobs" => ["trace"], "causal_knobs" => [] } }).first
    assert_equal "proxy", non_causal.fetch("label")
  end

  def test_version_space_reports_ambiguous_and_unique_candidates
    rows = [{ "values" => { "x" => 0 }, "result" => false },
            { "values" => { "x" => 1 }, "result" => true },
            { "values" => { "x" => 2 }, "result" => true }]
    ambiguous = D::VersionSpace.new(expressions: ["x > 0", "x >= 1", "x == 1"], rows: rows).analyze
    assert_equal "multiple_cost_minimal_candidates", ambiguous.fetch("status")
    assert_equal "multiple_cost_minimal_candidates", ambiguous.dig("cost_minimality", "status")
    assert_equal ["x > 0", "x >= 1"], ambiguous.fetch("minimal_candidates")
    assert_equal true, ambiguous.fetch("ambiguous")
    assert_equal "supplied_candidate_set_only", ambiguous.dig("minimality", "scope")
    assert_equal "guaranteed_minimal_within_supplied_candidates", ambiguous.dig("minimality", "guarantee")
    assert_equal false, ambiguous.dig("minimality", "search_truncated")
    assert_equal "pairwise_equivalent_over_allowed_domain", ambiguous.dig("semantic_uniqueness", "status")
    assert_equal false, ambiguous.dig("semantic_uniqueness", "any_distinguishable")
    assert_equal "multiple_cost_minima_pairwise_equivalent", ambiguous.fetch("combined_status")

    unique = D::VersionSpace.new(expressions: ["x > 0", "not(x == 0)"], rows: rows).analyze
    assert_equal "unique_cost_minimum", unique.fetch("status")
    assert_equal ["x > 0"], unique.fetch("minimal_candidates")
    # A unique cost minimum is not semantic uniqueness.
    assert_equal "unique_cost_minimum_but_semantically_distinct", unique.fetch("combined_status")
  end

  def test_version_space_fails_closed_when_the_smt_solver_is_unavailable
    rows = [{ "values" => { "x" => 0 }, "result" => false }, { "values" => { "x" => 1 }, "result" => true }]
    distinguisher = RailsFormal::PolicyExpressionDistinguisher
    original = distinguisher.const_get(:Z3_EXECUTABLE)
    distinguisher.send(:remove_const, :Z3_EXECUTABLE)
    distinguisher.const_set(:Z3_EXECUTABLE, "definitely-not-an-smt-solver")
    report = D::VersionSpace.new(expressions: ["x > 0", "x >= 1"], rows: rows).analyze
    assert_equal "solver_unavailable", report.fetch("semantic_status")
    assert_equal false, report.dig("unobserved_difference", "any_distinguishable")
  ensure
    distinguisher.send(:remove_const, :Z3_EXECUTABLE)
    distinguisher.const_set(:Z3_EXECUTABLE, original)
  end

  def test_version_space_keeps_solver_timeout_distinct_from_equivalence
    rows = [{ "values" => { "x" => 0 }, "result" => false }, { "values" => { "x" => 1 }, "result" => true }]
    fake = Object.new
    def fake.distinguish(*) = { "status" => "timeout", "reason" => "tlimit reached" }
    report = D::VersionSpace.new(expressions: ["x > 0", "x >= 1"], rows: rows, distinguisher: fake).analyze

    assert_equal "timeout", report.fetch("semantic_status")
    assert_equal false, report.dig("semantic_uniqueness", "any_distinguishable")
    assert_equal "multiple_cost_minima_semantic_unverified", report.fetch("combined_status")
  end

  def test_version_space_does_not_promote_an_unknown_solver_answer
    rows = [{ "values" => { "x" => 0 }, "result" => false }, { "values" => { "x" => 1 }, "result" => true }]
    fake = Object.new
    def fake.distinguish(*) = { "status" => "unknown", "reason" => "incomplete" }
    report = D::VersionSpace.new(expressions: ["x > 0", "x >= 1"], rows: rows, distinguisher: fake).analyze

    assert_equal "unknown", report.fetch("semantic_status")
    assert_equal false, report.dig("semantic_uniqueness", "any_distinguishable")
    assert_equal "multiple_cost_minima_semantic_unverified", report.fetch("combined_status")
  end

  def test_version_space_downgrades_a_sat_witness_that_fails_canonical_evaluation
    rows = [
      { "values" => { "admin" => false, "active" => true }, "result" => false },
      { "values" => { "admin" => true, "active" => true }, "result" => true }
    ]
    fake = Object.new
    # Both candidates evaluate to true on this witness, so it does not
    # distinguish them even though the fake solver said SAT.
    def fake.distinguish(*) = { "status" => "distinguishable", "witness" => { "admin" => true, "active" => true } }
    report = D::VersionSpace.new(expressions: ["admin", "admin and active"], rows: rows, distinguisher: fake).analyze

    pair = report.dig("semantic_uniqueness", "pairs").first
    assert_equal "witness_verification_failed", pair.fetch("status")
    assert_equal "failed", pair.dig("witness_verification", "status")
    assert_equal "witness_verification_failed", report.fetch("semantic_status")
    assert_equal false, report.dig("semantic_uniqueness", "any_distinguishable")
    assert_equal "unique_cost_minimum_semantic_unverified", report.fetch("combined_status")
  end

  def test_version_space_uses_smt_to_find_unobserved_differences
    z3 = ENV["Z3_BIN"] || "z3"
    skip "z3 is not installed" unless system(z3, "--version", out: File::NULL, err: File::NULL)

    rows = [
      { "values" => { "admin" => false, "active" => true }, "result" => false },
      { "values" => { "admin" => true, "active" => true }, "result" => true }
    ]
    report = D::VersionSpace.new(expressions: ["admin", "admin and active"], rows: rows).analyze
    # #59 exact regression: both candidates agree on every observed row, but the
    # full allowed boolean domain contains (admin=true, active=false).
    assert_equal ["admin", "admin and active"], report.fetch("consistent")
    assert_equal "bool", report.fetch("variable_types").fetch("admin")
    assert_equal %w[not and or], report.dig("grammar", "connectives")
    assert_operator report.dig("budget", "max_pairs"), :>=, 1
    assert_equal 2, report.fetch("searched_candidates").length
    assert_empty report.fetch("excluded_candidates")
    assert_equal "unique_cost_minimum", report.dig("cost_minimality", "status")
    assert_equal ["admin"], report.fetch("minimal_candidates")
    assert_equal "distinguishable_over_allowed_domain", report.fetch("semantic_status")
    assert_equal "distinguishable_over_allowed_domain", report.dig("semantic_uniqueness", "status")
    assert_equal true, report.dig("semantic_uniqueness", "any_distinguishable")
    assert_equal "unique_cost_minimum_but_semantically_distinct", report.fetch("combined_status")
    pair = report.dig("semantic_uniqueness", "pairs").first
    assert_equal({ "admin" => true, "active" => false }, pair.fetch("witness"))
    assert_equal "verified", pair.dig("witness_verification", "status")
    assert_equal true, pair.dig("witness_verification", "left_value")
    assert_equal false, pair.dig("witness_verification", "right_value")
    assert_equal "z3", pair.fetch("solver")
    refute_empty pair.fetch("script_sha256")
    assert_equal "supplied_candidates_over_allowed_domain", report.dig("semantic_uniqueness", "scope")
  end

  # #59 R1/R2: the observed finite domain and the declared allowed domain are
  # separate scopes. The same pair is equivalent over observed values and
  # distinguishable when the allowed integer domain is used.
  def test_version_space_separates_observed_domain_from_the_declared_allowed_domain
    z3 = ENV["Z3_BIN"] || "z3"
    skip "z3 is not installed" unless system(z3, "--version", out: File::NULL, err: File::NULL)

    rows = [{ "values" => { "x" => 2 }, "result" => false }]
    observed = D::VersionSpace.new(
      expressions: ["x == 0", "x == 1"], rows: rows,
      allowed_domain: { "integer_domain" => "observed" }
    ).analyze
    full = D::VersionSpace.new(
      expressions: ["x == 0", "x == 1"], rows: rows,
      allowed_domain: { "integer_domain" => "full", "values" => { "x" => [0, 1, 2] },
                        "database_constraints" => ["x is an application integer"],
                        "business_assumptions" => ["x may be 0 or 1 outside the observed rows"] }
    ).analyze

    assert_equal "pairwise_equivalent_over_allowed_domain", observed.dig("semantic_uniqueness", "status")
    assert_equal false, observed.dig("semantic_uniqueness", "any_distinguishable")
    assert_equal "observed_values_only", observed.dig("allowed_domain", "scope")
    assert_equal "distinguishable_over_allowed_domain", full.dig("semantic_uniqueness", "status")
    assert_equal true, full.dig("semantic_uniqueness", "any_distinguishable")
    assert_equal "unbounded_integers_with_declared_string_and_set_abstraction", full.dig("allowed_domain", "scope")
    assert_equal ["x is an application integer"], full.fetch("constraints")
    assert_equal ["x may be 0 or 1 outside the observed rows"], full.fetch("assumptions")
  end

  def test_version_space_pair_budget_truncation_is_not_equivalence
    z3 = ENV["Z3_BIN"] || "z3"
    skip "z3 is not installed" unless system(z3, "--version", out: File::NULL, err: File::NULL)

    rows = [{ "values" => { "x" => 0 }, "result" => false }, { "values" => { "x" => 1 }, "result" => true }]
    report = D::VersionSpace.new(expressions: ["x > 0", "not(not(x > 0))", "not(x == 0)"], rows: rows,
                                 budget: { "max_pairs" => 1 }).analyze

    assert_equal 1, report.dig("semantic_uniqueness", "pairs_checked")
    assert_equal 3, report.dig("semantic_uniqueness", "pairs_total")
    assert_equal true, report.dig("semantic_uniqueness", "budget_truncated")
    assert_equal "inconclusive_budget", report.dig("semantic_uniqueness", "status")
    assert_equal false, report.dig("semantic_uniqueness", "any_distinguishable")
    assert_equal "unique_cost_minimum_semantic_unverified", report.fetch("combined_status")
  end

  def test_version_space_reports_unsupported_candidates_without_guessing
    rows = [{ "values" => { "x" => 0 }, "result" => false }, { "values" => { "x" => 1 }, "result" => true }]
    report = D::VersionSpace.new(expressions: ["x > 0", "exists(y)"], rows: rows).analyze

    assert_equal ["x > 0"], report.fetch("consistent")
    assert_equal ["exists(y)"], report.fetch("inconsistent")
    excluded = report.fetch("excluded_candidates").first
    assert_equal "unsupported", excluded.fetch("status")
    assert_includes excluded.fetch("reason"), "Unsupported"
  end

  def test_version_space_closes_the_loop_with_a_concrete_unobserved_witness
    z3 = ENV["Z3_BIN"] || "z3"
    skip "z3 is not installed" unless system(z3, "--version", out: File::NULL, err: File::NULL)

    rows = [
      { "values" => { "admin" => false, "active" => true }, "result" => false },
      { "values" => { "admin" => true, "active" => true }, "result" => true }
    ]
    expressions = ["admin", "admin and active"]
    first = D::VersionSpace.new(expressions: expressions, rows: rows).analyze
    witness = first.dig("semantic_uniqueness", "pairs").first.fetch("witness")
    assert_equal({ "admin" => true, "active" => false }, witness)

    observed = rows + [{ "values" => witness, "result" => true }]
    second = D::VersionSpace.new(expressions: expressions, rows: observed).analyze
    assert_includes second.fetch("inconsistent"), "admin and active"
    assert_equal ["admin"], second.fetch("minimal_candidates")
    assert_equal "unique_cost_minimum", second.fetch("status")
    assert_equal "single_consistent_candidate", second.fetch("semantic_status")
    assert_equal "unique_consistent_candidate", second.fetch("combined_status")
  end

  def test_assumption_graph_detects_cycles_and_blocks_unsafe_promotion
    graph = D::AssumptionGraph.new([
      { "id" => "a", "kind" => "observed", "provenance" => "trace", "depends_on" => ["b"] },
      { "id" => "b", "kind" => "type", "provenance" => "RBS", "depends_on" => ["a"] }
    ])
    report = graph.to_h
    assert_equal "invalid", report.fetch("status")
    assert(report.fetch("issues").any? { |issue| issue.match?(/cycle/) })
    assert_raises(D::UnsafePromotion) { graph.promote("a", to: "proved") }
  end

  def test_assumption_classification_covers_type_db_approval_proof_observation_and_llm
    nodes = [
      { "id" => "t", "kind" => "type", "provenance" => "RBS signature" },
      { "id" => "d", "kind" => "db_enforced", "provenance" => "migration constraint" },
      { "id" => "a", "kind" => "approval_required", "provenance" => "review record" },
      { "id" => "p", "kind" => "proved", "provenance" => "Lean theorem", "proof_ref" => "Rails.Proof", "proof_status" => "proved", "unconditional" => true },
      { "id" => "o", "kind" => "observed", "provenance" => "trial run" },
      { "id" => "l", "kind" => "llm_hypothesis", "provenance" => { "source" => "model" } }
    ]
    report = D::AssumptionGraph.new(nodes).to_h
    assert_equal "valid", report.fetch("status")
    assert_equal %w[approval database_constraint llm_hypothesis observation proof type], report.fetch("classifications").map { _1.fetch("category") }.sort
    assert_equal %w[p], report.fetch("unconditional")
  end

  def test_observation_derived_assumptions_are_never_promoted_to_unconditional
    graph = D::AssumptionGraph.new([
      { "id" => "obs", "kind" => "observed", "provenance" => "trace", "proof_status" => "unproved" }
    ])
    proof = { "ref" => "solver:model", "result" => "passed" }
    assert_raises(D::UnsafePromotion) { graph.promote("obs", to: "proved", proof:) }

    asserted = D::AssumptionGraph.new([
      { "id" => "obs", "kind" => "observed", "provenance" => "trace", "unconditional" => true, "proof_status" => "proved", "proof_ref" => "solver:model" }
    ]).to_h
    assert_equal "invalid", asserted.fetch("status")
    assert(asserted.fetch("issues").any? { |issue| issue.include?("observed-derived") })
    assert_equal false, asserted.fetch("classifications").first.fetch("promotion_allowed")
  end

  def test_promotion_can_succeed_only_with_a_proof_record_for_a_provable_kind
    graph = D::AssumptionGraph.new([
      { "id" => "db", "kind" => "db_enforced", "provenance" => "migration" }
    ])
    assert_raises(D::UnsafePromotion) { graph.promote("db", to: "proved") }
    assert_raises(D::UnsafePromotion) { graph.promote("db", to: "proved", proof: { "ref" => "x", "result" => "failed" }) }
    promoted = graph.promote("db", to: "proved", proof: { "ref" => "schema:digest", "result" => "passed" })
    assert_equal "proved", promoted.fetch("kind")
    assert_equal true, promoted.fetch("unconditional")
  end

  def test_unconditional_assumptions_with_incompatible_claims_are_unsatisfiable
    graph = D::AssumptionGraph.new([
      { "id" => "eq", "kind" => "proved", "provenance" => "proof", "proof_ref" => "a", "proof_status" => "proved", "unconditional" => true,
        "claim" => { "variable" => "used", "operator" => "=", "value" => 0 } },
      { "id" => "neq", "kind" => "proved", "provenance" => "proof", "proof_ref" => "b", "proof_status" => "proved", "unconditional" => true,
        "claim" => { "variable" => "used", "operator" => "!=", "value" => 0 } }
    ])
    report = graph.to_h
    assert_equal false, report.fetch("satisfiable")
    assert_equal "invalid", report.fetch("status")
    assert(report.fetch("contradictions").any? { |issue| issue.include?("incompatible") })
  end

  def test_revalidation_marks_changed_assumptions_and_all_dependents_stale
    previous = [
      { "id" => "root", "kind" => "observed", "provenance" => "trace", "version" => "1" },
      { "id" => "middle", "kind" => "type", "provenance" => "RBS", "depends_on" => ["root"] },
      { "id" => "leaf", "kind" => "proved", "provenance" => "proof", "proof_ref" => "x", "proof_status" => "proved", "depends_on" => ["middle"] }
    ]
    current = previous.map(&:dup)
    current[0]["version"] = "2"
    result = D::AssumptionGraph.new(current).revalidate(previous)
    assert_equal "revalidation_required", result.fetch("status")
    assert_equal %w[root], result.fetch("changed")
    assert_equal %w[leaf middle root], result.fetch("stale")
    refute_empty result.fetch("required_actions")

    unchanged = D::AssumptionGraph.new(previous).revalidate(previous)
    assert_equal "unchanged", unchanged.fetch("status")
    assert_empty unchanged.fetch("stale")
  end

  def domain_reviewer_keys
    { "reviewer" => { "key" => "neutral-domain-review-key-0001",
                      "authority" => ["normative_requirement_approval"],
                      "scope" => ["demo"], "active" => true } }
  end

  def domain_approval(normative, reason: "reviewed requirement", key: "neutral-domain-review-key-0001",
                      reviewer: "reviewer", version: nil, formal: nil, natural: nil, **extra)
    formal_text = normative["expression"].to_s
    natural_text = normative["natural_language"].to_s
    record = {
      "kind" => "normative_spec", "approval_id" => "domain-appr-1", "reviewer" => reviewer,
      "requirement_id" => normative["id"] || normative["requirement_id"], "requirement_version" => version || normative["version"],
      "formal_sha256" => formal || Digest::SHA256.hexdigest(formal_text),
      "natural_language_sha256" => natural || Digest::SHA256.hexdigest(natural_text),
      "reason" => reason, "issued_at" => "2026-12-09T00:00:00Z", "expires_at" => "2030-01-01T00:00:00Z",
      "revoked" => false
    }.merge(extra)
    RailsFormal::TrustedApproval.sign(record, key: key)
  end

  def test_normative_governance_requires_authenticated_approval_and_separation
    descriptive = { "version" => "1", "source" => "observed", "expression" => "x == 1" }
    normative = { "id" => "demo", "version" => "1", "source" => "requirement", "expression" => "x == 1",
                  "natural_language" => "x is one" }
    normative["approval"] = domain_approval(normative)
    report = D::NormativeGovernance.new(descriptive: descriptive, normative: normative,
                                        reviewer_keys: domain_reviewer_keys,
                                        now: Time.iso8601("2026-12-11T00:00:00Z")).audit
    assert_equal "approved", report.fetch("status")
    assert_equal true, report.fetch("same_expression")

    bad = D::NormativeGovernance.new(descriptive: descriptive, normative: normative.merge("approval" => nil),
                                     reviewer_keys: domain_reviewer_keys).audit
    assert_equal "invalid", bad.fetch("status")
    assert_includes bad.fetch("issues").join(" "), "signed approval"

    fake = D::NormativeGovernance.new(descriptive: descriptive, normative: normative,
                                      reviewer_keys: {}, now: Time.iso8601("2026-12-11T00:00:00Z")).audit
    assert_equal "invalid", fake.fetch("status")

    policy = D::NormativeGovernance.new(descriptive: descriptive, normative: normative)
    assert_raises(D::UnsafePromotion) do
      policy.review_change({ "id" => "demo", "version" => "2", "changes_normative" => true }, approvals: [])
    end
    signed_change = { "id" => "demo", "version" => "2", "changes_normative" => true,
                      "expression" => "x == 1", "natural_language" => "x is one" }
    change_approval = domain_approval(signed_change, version: "2")
    approved = policy.review_change(signed_change, approvals: [change_approval], reviewer_keys: domain_reviewer_keys,
                                    now: Time.iso8601("2026-12-11T00:00:00Z"))
    assert_equal "approved", approved.fetch("status")
    assert_equal true, approved.fetch("human_approval")
  end

  def test_normative_governance_uses_semantic_diff_not_string_equality
    descriptive = { "version" => "1", "source" => "observed", "expression" => "x == 1" }
    normative = { "id" => "demo", "version" => "1", "source" => "requirement", "expression" => "x > 0",
                  "natural_language" => "x is positive" }
    normative["approval"] = domain_approval(normative)
    keys = domain_reviewer_keys
    at = Time.iso8601("2026-12-11T00:00:00Z")
    report = D::NormativeGovernance.new(descriptive:, normative:, domains: { "x" => [0, 1, 2] },
                                        reviewer_keys: keys, now: at).audit
    assert_equal false, report.fetch("same_expression")
    assert_equal "differences_found", report.dig("semantic_difference", "status")
    assert_equal true, report.dig("semantic_difference", "witnesses").any? { _1.dig("environment", "x") == 2 }

    z3 = ENV["Z3_BIN"] || "z3"
    if system(z3, "--version", out: File::NULL, err: File::NULL)
      assert_equal "distinguishable", report.dig("semantic_difference", "smt", "status")
      assert report.dig("semantic_difference", "smt", "witness").key?("x")
    end

    same_normative = normative.merge("expression" => "x == 1")
    same_normative["approval"] = domain_approval(same_normative)
    same = D::NormativeGovernance.new(descriptive: descriptive, normative: same_normative,
                                      domains: { "x" => [0, 1, 2] }, reviewer_keys: keys, now: at).audit
    assert_equal "no_observed_difference", same.dig("semantic_difference", "status")
    assert_equal "equivalent_over_allowed_domain", same.dig("semantic_difference", "smt", "status") if system(z3, "--version", out: File::NULL, err: File::NULL)

    without_domains = D::NormativeGovernance.new(descriptive:, normative:, reviewer_keys: keys, now: at).audit
    assert_equal "domain_not_supplied", without_domains.dig("semantic_difference", "status")
  end

  def test_liveness_requires_fairness_and_bounds
    report = D::LivenessReport.new([
      { "id" => "eventually_approved", "kind" => "liveness", "fairness" => "weak", "bounds" => { "steps" => 30 }, "result" => "unknown" },
      { "id" => "within_balance", "kind" => "safety", "result" => "proved" }
    ]).evaluate
    assert_equal "well_formed", report.fetch("status")
    assert_equal "bounded_liveness_or_unknown", report.fetch("properties").first.fetch("status")
    assert_equal "proved_safety", report.fetch("properties").last.fetch("status")

    incomplete = D::LivenessReport.new([{ "id" => "eventually", "kind" => "liveness", "result" => "proved" }]).evaluate
    assert_equal "incomplete", incomplete.fetch("status")
    assert_includes incomplete.fetch("issues").join(" "), "fairness"
  end

  def transition_observations
    [
      { "id" => "o1", "operation" => "create", "enabledness" => "enabled", "outcome" => "success",
        "disabled_operations" => ["approve"],
        "snapshot_before" => { "admin" => true, "pending" => false, "used" => 0 },
        "snapshot_after" => { "admin" => true, "pending" => true, "used" => 2 }, "result" => "ok", "effects" => ["insert:request"] },
      { "id" => "o2", "operation" => "create", "enabledness" => "enabled", "outcome" => "success",
        "disabled_operations" => ["approve"],
        "snapshot_before" => { "admin" => true, "pending" => false, "used" => 28 },
        "snapshot_after" => { "admin" => true, "pending" => true, "used" => 30 }, "result" => "ok", "effects" => ["insert:request"] },
      { "id" => "o3", "operation" => "reject", "enabledness" => "enabled", "outcome" => "success",
        "disabled_operations" => %w[create approve],
        "snapshot_before" => { "admin" => false, "pending" => false, "used" => 0 },
        "snapshot_after" => { "admin" => false, "pending" => false, "used" => 0 }, "result" => "denied", "effects" => [] },
      { "id" => "o4", "operation" => "approve", "enabledness" => "enabled", "outcome" => "success",
        "disabled_operations" => ["create"],
        "snapshot_before" => { "admin" => true, "pending" => true, "used" => 2 },
        "snapshot_after" => { "admin" => true, "pending" => false, "used" => 2 }, "result" => "ok", "effects" => ["update:request"] }
    ]
  end

  def transition_ir(observations = transition_observations)
    D::TransitionIR.from_observations(observations)
  end

  def test_transition_ir_normalizes_pre_post_result_exception_and_effects
    ir = transition_ir
    assert_equal %w[approve create reject], ir.fetch("operations")
    assert_equal "o1", ir.fetch("observations").first.fetch("id")
    assert_raises(D::InvalidDomain) { D::TransitionIR.from_observations([{ "operation" => "x" }]) }
    assert_raises(D::InvalidDomain) do
      D::TransitionIR.from_observations([transition_observations.first.merge("result" => "ok", "exception" => "boom")])
    end
  end

  def test_transition_synthesis_separates_guards_frames_updates_and_effects
    model = D::TransitionSynthesis.new(transition_ir).synthesize
    create = model.fetch("operations").fetch("create")
    assert_equal "synthesized", create.fetch("guard_status")
    assert_includes create.fetch("guard").fetch("expression"), "admin"
    assert_includes create.fetch("guard").fetch("expression"), "pending"
    assert_equal "frame", create.dig("updates", "admin", "kind")
    assert_equal "set_constant", create.dig("updates", "pending", "kind")
    assert_equal true, create.dig("updates", "pending", "value")
    assert_equal "increment", create.dig("updates", "used", "kind")
    assert_equal 2, create.dig("updates", "used", "delta")
    assert_equal ["insert:request"], create.fetch("effects")
    reject = model.fetch("operations").fetch("reject")
    assert_equal %w[admin pending used], reject.fetch("frames")
    assert_empty reject.fetch("effects")
  end

  def test_transition_synthesis_reports_a_nondeterministic_update_instead_of_inventing_a_rule
    observations = transition_observations.map(&:dup)
    observations << { "id" => "o5", "operation" => "create", "snapshot_before" => { "admin" => true, "pending" => false, "used" => 0 },
                      "snapshot_after" => { "admin" => true, "pending" => true, "used" => 5 }, "result" => "ok", "effects" => ["insert:request"] }
    model = D::TransitionSynthesis.new(transition_ir(observations)).synthesize
    assert_equal "nondeterministic", model.dig("operations", "create", "updates", "used", "kind")
    assert_includes model.fetch("operations").fetch("create").fetch("nondeterministic_variables"), "used"
  end

  def test_existing_tests_are_checked_for_logical_inclusion_and_non_vacuity
    synthesis = D::TransitionSynthesis.new(transition_ir)
    entailed = synthesis.check_test_inclusion("create", "(admin and not(pending))")
    assert_equal "entailed", entailed.fetch("status")
    assert_equal true, entailed.fetch("non_vacuous")

    broader = synthesis.check_test_inclusion("create", "admin")
    assert_equal "entailed", broader.fetch("status")
    assert_equal true, broader.fetch("non_vacuous")

    disjoint = synthesis.check_test_inclusion("create", "pending")
    assert_equal "disjoint", disjoint.fetch("status")
  end

  def test_neutral_workflow_replays_only_observed_steps_and_reports_mismatches_or_blocks
    model = D::TransitionSynthesis.new(transition_ir).synthesize
    workflow = [
      { "operation" => "create", "before" => { "admin" => true, "pending" => false, "used" => 0 } },
      { "operation" => "approve", "before" => { "admin" => true, "pending" => true, "used" => 2 } }
    ]
    plan = D::NeutralWorkflowReplay.plan(model, workflow)
    assert_equal %w[enabled enabled], plan.fetch("steps").map { _1.fetch("status") }
    assert_equal true, plan.dig("steps", 0, "planned_after", "pending")
    assert_equal 2, plan.dig("steps", 0, "planned_after", "used")

    replayed = D::NeutralWorkflowReplay.replay(plan, executor: ->(operation, _before, step) do
      { "status" => "observed", "after" => step.fetch("planned_after"), "effects" => step.fetch("effect_sequence") }
    end)
    assert_equal "replayed_or_blocked", replayed.fetch("status")
    assert_equal %w[replayed replayed], replayed.fetch("steps").map { _1.fetch("replay_status") }

    mismatched = D::NeutralWorkflowReplay.replay(plan, executor: ->(operation, _before, _step) do
      after = operation == "approve" ? { "admin" => true, "pending" => true, "used" => 2 } : { "admin" => true, "pending" => true, "used" => 2 }
      { "status" => "observed", "after" => after, "effects" => [] }
    end)
    assert_equal "mismatch", mismatched.fetch("status")
    assert_equal [false, true], mismatched.fetch("steps").map { _1.fetch("replay_status") == "mismatch" }
  end

  def test_neutral_workflow_does_not_turn_a_failed_run_into_a_pass
    model = D::TransitionSynthesis.new(transition_ir).synthesize
    plan = D::NeutralWorkflowReplay.plan(model, [{ "operation" => "create", "before" => { "admin" => true, "pending" => false, "used" => 0 } }])
    blocked = D::NeutralWorkflowReplay.replay(plan, executor: ->(*) { { "status" => "timeout" } })
    assert_equal "blocked", blocked.dig("steps", 0, "replay_status")
    refute_equal "replayed", blocked.dig("steps", 0, "replay_status")
  end

  def updr_model
    { "path" => "rails_example/quint/rails_core.qnt", "sha256" => "a" * 64,
      "state_variables" => %w[usedDays requests], "actions" => %w[create approve],
      "properties" => %w[within_balance] }
  end

  def updr_property(approved: true, expression: "usedDays <= totalDays")
    {
      "id" => "within_balance", "kind" => "safety", "expression" => expression,
      "approval" => approved ? { "status" => "accepted", "reviewer" => "reviewer", "reason" => "approved safety property" } : nil
    }
  end

  def updr_certificate(model: updr_model, property: "usedDays <= totalDays")
    { "kernel_checked" => true, "standard_axioms_only" => true, "model_sha256" => model["sha256"],
      "property" => property, "property_sha256" => Digest::SHA256.hexdigest(property.gsub(/\s+/, " ").strip),
      "axioms" => %w[propext Classical.choice Quot.sound], "theorem" => "updr_strengthening.ic3_safe",
      "output_sha256" => Digest::SHA256.hexdigest(property), "tool_version" => "0.35.0",
      "artifact" => { "path" => "proofs/within_balance.lean", "sha256" => Digest::SHA256.hexdigest("proof") },
      "path" => "proofs/within_balance.lean" }
  end

  def updr_obligations
    D::UpdrSynthesis::OBLIGATIONS.map do |name|
      { "name" => name, "status" => "passed", "basis" => "veil_inductive_check",
        "output_sha256" => Digest::SHA256.hexdigest(name),
        "command" => ["veil", "verify", name],
        "artifact" => { "path" => "logs/#{name}.log", "sha256" => Digest::SHA256.hexdigest("log #{name}") } }
    end
  end

  def updr_mapping
    { "state_variables" => [["usedDays", "usedDays"], ["requests", "requests"]], "actions" => [["create", "create"], ["approve", "approve"]],
      "properties" => ["within_balance"] }
  end

  def test_updr_synthesis_is_never_run_for_unapproved_properties
    called = false
    report = D::UpdrSynthesis.synthesize(
      properties: [updr_property(approved: false)], model: updr_model,
      runner: ->(**) { called = true; raise "must not run" }
    )
    assert_equal false, called
    assert_equal 1, report.dig("summary", "rejected")
    assert_equal 0, report.dig("summary", "approved")
    assert_empty report.fetch("results")
  end

  def test_updr_requires_kernel_certificate_all_obligations_and_reduced_model_preservation
    runner = ->(model:, property:) do
      { "exit_status" => 0, "output" => "Found an inductive invariant: certificate", "certificate" => updr_certificate(model:, property: property["expression"]),
        "obligations" => updr_obligations, "resource_usage" => { "veil_solver_calls" => 3 },
        "execution" => { "command" => ["veil"], "exit_status" => 0, "timed_out" => false } }
    end
    reduced_runner = ->(model:, property:) do
      { "exit_status" => 0, "output" => "Found an inductive invariant: certificate",
        "certificate" => updr_certificate(model:, property: property["expression"]) }
    end
    report = D::UpdrSynthesis.synthesize(properties: [updr_property], model: updr_model, runner:,
                                         reduced_model: updr_model, mapping: updr_mapping, reduced_runner:)
    result = report.fetch("results").first
    assert_equal "invariant_found", result.fetch("classification")
    assert_equal "unsupported", result.fetch("status")
    assert_equal "invalid", result.dig("certificate", "status")
    assert_equal "passed", result.dig("obligations", "status")
    assert_equal "unsupported", result.dig("preservation", "status")
    assert_equal false, result.dig("preservation", "proof_checked")
    assert(result.dig("preservation", "issues").any? { |issue| issue.include?("binding") || issue.include?("execution") })
    assert_equal 0, report.dig("summary", "proved")
    assert_match(/certificate is not valid|structural_only/, result.fetch("reason"))
  end

  def test_updr_reduced_model_without_its_own_proof_is_not_proved
    runner = ->(model:, property:) do
      { "exit_status" => 0, "output" => "Found an inductive invariant: certificate",
        "certificate" => updr_certificate(model:, property: property["expression"]),
        "obligations" => updr_obligations }
    end
    result = D::UpdrSynthesis.synthesize(properties: [updr_property], model: updr_model, runner:,
                                         reduced_model: updr_model, mapping: updr_mapping).fetch("results").first
    assert_equal "structural_only", result.dig("preservation", "status")
    assert_equal "unsupported", result.fetch("status")
    refute_equal "proved", result.fetch("status")
  end

  def test_updr_reduced_model_proof_for_a_different_property_is_rejected
    runner = ->(model:, property:) do
      { "exit_status" => 0, "output" => "Found an inductive invariant: certificate",
        "certificate" => updr_certificate(model:, property: property["expression"]),
        "obligations" => updr_obligations }
    end
    reduced_runner = ->(model:, property:) do
      { "exit_status" => 0, "output" => "Found an inductive invariant: certificate",
        "certificate" => updr_certificate(model:, property: "usedDays <= totalDays + 1") }
    end
    result = D::UpdrSynthesis.synthesize(properties: [updr_property], model: updr_model, runner:,
                                         reduced_model: updr_model, mapping: updr_mapping,
                                         reduced_runner:).fetch("results").first
    assert_equal "unsupported", result.dig("preservation", "status")
    assert(result.dig("preservation", "issues").any? { |issue| issue.include?("property digest") })
    refute_equal "proved", result.fetch("status")
  end

  def test_updr_without_a_kernel_certificate_is_unverified_not_proved
    runner = ->(model:, property:) do
      { "exit_status" => 0, "output" => "Found an inductive invariant", "certificate" => nil, "obligations" => updr_obligations }
    end
    result = D::UpdrSynthesis.synthesize(properties: [updr_property], model: updr_model, runner:).fetch("results").first
    assert_equal "unverified", result.fetch("status")
    assert_equal "unverified", result.dig("certificate", "status")
    refute_equal "proved", result.fetch("status")
  end

  def test_updr_distinguishes_cti_reachable_violation_unknown_and_unsupported
    outputs = {
      "cti" => [1, "counterexample to induction: not inductive"],
      "reachable_violation" => [1, "counterexample reachable and invariant violated"],
      "unknown" => [124, "timeout"],
      "unsupported" => [1, "unsupported action form"]
    }
    outputs.each do |expected, (exit_status, output)|
      runner = ->(model:, property:) { { "exit_status" => exit_status, "output" => output, "certificate" => updr_certificate(model:, property: property["expression"]), "obligations" => updr_obligations } }
      result = D::UpdrSynthesis.synthesize(properties: [updr_property], model: updr_model, runner:).fetch("results").first
      assert_equal expected, result.fetch("classification")
      assert_equal expected, result.fetch("status")
      refute_equal "proved", result.fetch("status")
    end
  end

  def test_updr_certificate_digest_binding_is_checked
    wrong = updr_certificate.tap { _1["model_sha256"] = "b" * 64 }
    runner = ->(model:, property:) { { "exit_status" => 0, "output" => "Found an inductive invariant", "certificate" => wrong, "obligations" => updr_obligations } }
    result = D::UpdrSynthesis.synthesize(properties: [updr_property], model: updr_model, runner:).fetch("results").first
    assert_equal "invalid", result.dig("certificate", "status")
    assert(result.dig("certificate", "issues").any? { |issue| issue.include?("model digest") })
    assert_equal "unverified", result.fetch("status")
  end

  def test_updr_obligations_missing_or_failed_are_not_a_proof
    runner = ->(model:, property:) do
      { "exit_status" => 0, "output" => "Found an inductive invariant", "certificate" => updr_certificate(model:, property: property["expression"]),
        "obligations" => [updr_obligations.first] }
    end
    result = D::UpdrSynthesis.synthesize(properties: [updr_property], model: updr_model, runner:).fetch("results").first
    assert_equal "failed", result.dig("obligations", "status")
    assert_equal %w[inductive_closure safety_implication], result.dig("obligations", "missing_or_failed").sort
    assert_equal "unverified", result.fetch("status")
  end

  def test_reduced_model_preservation_requires_every_variable_action_and_property_mapping
    full = updr_model
    reduced = { "path" => "reduced.qnt", "sha256" => "c" * 64, "state_variables" => %w[usedDays], "actions" => %w[create], "properties" => [] }
    report = D::UpdrSynthesis::ReducedModelPreservation.audit(
      full_model: full, reduced_model: reduced,
      mapping: { "state_variables" => [["usedDays", "usedDays"]], "actions" => [["create", "create"]], "properties" => ["within_balance"] }
    )
    assert_equal "unsupported", report.fetch("status")
    assert(report.fetch("issues").any? { |issue| issue.include?("requests") })
    assert(report.fetch("issues").any? { |issue| issue.include?("approve") })
    assert(report.fetch("issues").any? { |issue| issue.include?("target properties") })

    erased = D::UpdrSynthesis::ReducedModelPreservation.audit(
      full_model: full, reduced_model: reduced,
      mapping: { "state_variables" => [["usedDays", "usedDays"]], "erased" => ["requests"],
                 "erased_justification" => ["history is not needed for the balance property"],
                 "actions" => [["create", "create"]], "erased_actions" => ["approve"], "properties" => [] }
    )
    assert_equal "structural_only", erased.fetch("status")
    assert_equal false, erased.fetch("proof_checked")
  end

  def test_conditional_proof_keeps_cycles_missing_constraints_and_unknown_solver_as_conditional
    cyclic = [
      { "id" => "a", "kind" => "type", "provenance" => "RBS", "depends_on" => ["b"],
        "expression" => "x > 0", "variables" => int_variables("x") },
      { "id" => "b", "kind" => "type", "provenance" => "RBS", "depends_on" => ["a"],
        "expression" => "x < 3", "variables" => int_variables("x") }
    ]
    graph = D::AssumptionGraph.new(cyclic)
    ir = graph.to_h.fetch("constraint_ir")
    ids = ir.fetch("constraints").map { _1.fetch("id") }
    digest = D::ConstraintCanon.digest(ir.fetch("constraints").map { |constraint| [constraint["id"], constraint["digest"]] })
    proof = { "ref" => "smt", "result" => "passed", "assumption_ids" => %w[a b],
              "constraint_ids" => ids, "constraint_digest" => digest }
    cycle = graph.conditional_proof(assumption_ids: %w[a b], constraint_ids: ids, proof: proof)
    assert_equal "invalid", cycle.fetch("status")
    assert(cycle.fetch("issues").any? { _1.include?("cycle") })

    missing = graph.conditional_proof(assumption_ids: %w[a b], constraint_ids: ["nope"], proof: proof)
    assert_equal "invalid", missing.fetch("status")
    assert(missing.fetch("issues").any? { _1.include?("unknown checked constraints") })

    conditional_nodes = [
      { "id" => "unproved", "kind" => "type", "provenance" => "RBS", "proof_status" => "unproved",
        "expression" => "x > 0", "variables" => int_variables("x") }
    ]
    conditional_graph = D::AssumptionGraph.new(conditional_nodes)
    conditional_ir = conditional_graph.to_h.fetch("constraint_ir")
    conditional_ids = conditional_ir.fetch("constraints").map { _1.fetch("id") }
    conditional_digest = D::ConstraintCanon.digest(conditional_ir.fetch("constraints").map { |constraint| [constraint["id"], constraint["digest"]] })
    conditional_proof = { "ref" => "smt", "result" => "passed", "assumption_ids" => ["unproved"],
                          "constraint_ids" => conditional_ids, "constraint_digest" => conditional_digest }
    conditional = conditional_graph.conditional_proof(assumption_ids: ["unproved"], constraint_ids: conditional_ids,
                                                      proof: conditional_proof)
    assert_equal "conditional", conditional.fetch("status")

    contradictory = [
      constraint_node("a", "x < 0"),
      constraint_node("b", "x > 1")
    ]
    contradictory_graph = D::AssumptionGraph.new(contradictory)
    contradictory_ir = contradictory_graph.to_h.fetch("constraint_ir")
    contradictory_ids = contradictory_ir.fetch("constraints").map { _1.fetch("id") }
    contradictory_digest = D::ConstraintCanon.digest(contradictory_ir.fetch("constraints").map { |constraint| [constraint["id"], constraint["digest"]] })
    contradictory_proof = { "ref" => "smt", "result" => "passed", "assumption_ids" => %w[a b],
                            "constraint_ids" => contradictory_ids, "constraint_digest" => contradictory_digest }
    unsat = contradictory_graph.conditional_proof(assumption_ids: %w[a b], constraint_ids: contradictory_ids,
                                                  proof: contradictory_proof)
    assert_equal "unsat", unsat.dig("satisfiability", "status")
    assert_equal "conditional", unsat.fetch("status")

    unknown_solver = Object.new
    def unknown_solver.check(_script) = ["unknown", true]
    unknown_graph = D::AssumptionGraph.new([constraint_node("a", "x < 3")], solver: unknown_solver)
    unknown_ir = unknown_graph.to_h.fetch("constraint_ir")
    unknown_ids = unknown_ir.fetch("constraints").map { _1.fetch("id") }
    unknown_digest = D::ConstraintCanon.digest(unknown_ir.fetch("constraints").map { |constraint| [constraint["id"], constraint["digest"]] })
    unknown_proof = { "ref" => "smt", "result" => "passed", "assumption_ids" => ["a"],
                      "constraint_ids" => unknown_ids, "constraint_digest" => unknown_digest }
    unknown = unknown_graph.conditional_proof(assumption_ids: ["a"], constraint_ids: unknown_ids, proof: unknown_proof)
    assert_equal "conditional", unknown.fetch("status")
  end

  def test_updr_reduced_model_failure_blocks_the_proved_status
    runner = ->(model:, property:) do
      { "exit_status" => 0, "output" => "Found an inductive invariant", "certificate" => updr_certificate(model:, property: property["expression"]),
        "obligations" => updr_obligations }
    end
    reduced = { "path" => "reduced.qnt", "sha256" => "c" * 64, "state_variables" => %w[usedDays], "actions" => %w[create], "properties" => [] }
    result = D::UpdrSynthesis.synthesize(properties: [updr_property], model: updr_model, runner:, reduced_model: reduced,
                                         mapping: { "state_variables" => [["usedDays", "usedDays"]], "actions" => [["create", "create"]], "properties" => [] }).fetch("results").first
    assert_equal "unsupported", result.dig("preservation", "status")
    assert_equal "unsupported", result.fetch("status")
  end

  def int_variables(*names)
    names.map { |name| { "name" => name, "type" => "int" } }
  end

  def constraint_node(id, expression, variables: int_variables("x"), **extra)
    {
      "id" => id, "kind" => "proved", "provenance" => "neutral fixture proof",
      "proof_ref" => "ref:#{id}", "proof_status" => "proved", "unconditional" => true,
      "expression" => expression, "variables" => variables
    }.merge(extra)
  end

  def test_constraint_ir_records_origin_subject_scope_approval_proof_and_dependency_digest
    nodes = [
      { "id" => "root", "kind" => "type", "provenance" => { "source" => "RBS signature" },
        "subject" => "used", "scope" => "employee pre-state" },
      { "id" => "obs", "kind" => "observed", "provenance" => "neutral trace", "depends_on" => ["root"],
        "claim" => { "variable" => "used", "operator" => ">=", "value" => 0 } },
      { "id" => "appr", "kind" => "approval_required", "provenance" => "review record",
        "approval" => { "status" => "approved" }, "claim" => { "variable" => "used", "operator" => "<=", "value" => 30 } }
    ]
    report = D::AssumptionGraph.new(nodes).to_h
    assert_equal "rails_formal_typed_constraint_ir", report.dig("constraint_ir", "kind")
    ir_assumptions = report.dig("constraint_ir", "assumptions").to_h { [_1.fetch("id"), _1] }
    assert_equal "RBS signature", ir_assumptions.dig("root", "origin", "source")
    assert_equal "employee pre-state", ir_assumptions.dig("root", "scope")
    assert_equal "observation", ir_assumptions.dig("obs", "category")
    assert_equal "approved", ir_assumptions.dig("appr", "approval_status")
    assert_match(/\A[0-9a-f]{64}\z/, ir_assumptions.dig("obs", "dependency_digest"))
    assert_equal "unproved", ir_assumptions.dig("obs", "proof_status")
    refute report.fetch("satisfiable").nil?
  end

  def test_constraint_ir_rejects_unknown_constraint_forms_instead_of_treating_them_as_satisfied
    report = D::AssumptionGraph.new([
      { "id" => "mystery", "kind" => "observed", "provenance" => "neutral trace",
        "claim" => { "unexpected" => "shape" } }
    ]).to_h
    assert_equal "unsupported", report.dig("satisfiability", "status")
    assert_equal false, report.fetch("satisfiable")
    refute_equal "valid", report.fetch("status")
    assert(report.dig("constraint_ir", "issues").any? { _1.include?("unknown constraint object shape") })
  end

  def test_smt_detects_interval_and_equality_contradictions_with_an_unsat_core
    cases = {
      "interval" => [constraint_node("a", "x < 3"), constraint_node("b", "x > 5")],
      "equality" => [constraint_node("a", "x = 1"), constraint_node("b", "x = 2")]
    }
    cases.each do |name, nodes|
      report = D::AssumptionGraph.new(nodes).to_h
      assert_equal "unsat", report.dig("satisfiability", "status"), name
      assert_equal false, report.fetch("satisfiable"), name
      assert_equal "invalid", report.fetch("status"), name
      assert_equal %w[a#0 b#0], report.fetch("unsat_core").sort, name
      assert(report.fetch("contradictions").any? { _1.include?("satisfiability") || _1.include?("incompatible") }, name)
    end
  end

  def test_smt_detects_multi_variable_correlation_and_three_way_only_contradictions
    variables = int_variables("x", "y", "z")
    correlation = [
      constraint_node("a", "x == y", variables: variables),
      constraint_node("b", "y == z", variables: variables),
      constraint_node("c", "x != z", variables: variables)
    ]
    correlation_report = D::AssumptionGraph.new(correlation).to_h
    assert_equal "unsat", correlation_report.dig("satisfiability", "status")
    assert_equal %w[a#0 b#0 c#0], correlation_report.fetch("unsat_core").sort

    three_way = [
      constraint_node("a", "x < y", variables: variables),
      constraint_node("b", "y < z", variables: variables),
      constraint_node("c", "z <= x", variables: variables)
    ]
    three_way_report = D::AssumptionGraph.new(three_way).to_h
    assert_equal "unsat", three_way_report.dig("satisfiability", "status")
    assert_equal %w[a#0 b#0 c#0], three_way_report.fetch("unsat_core").sort

    pair = D::AssumptionGraph.new(three_way.first(2)).to_h
    assert_equal "sat", pair.dig("satisfiability", "status")
  end

  def test_smt_rejects_type_mismatches_and_keeps_unknown_timeout_and_missing_solver_unsafe
    mismatch = D::AssumptionGraph.new([
      { "id" => "bad", "kind" => "proved", "provenance" => "neutral", "proof_ref" => "r",
        "proof_status" => "proved", "unconditional" => true, "expression" => "x < \"a\"" }
    ]).to_h
    assert_equal "unsupported", mismatch.dig("satisfiability", "status")
    assert_equal false, mismatch.fetch("satisfiable")
    assert(mismatch.dig("constraint_ir", "issues").any? { _1.include?("ill-typed") || _1.include?("ordering") })

    timeout_solver = Object.new
    def timeout_solver.check(_script) = ["timeout", false]
    timeout = D::AssumptionGraph.new([constraint_node("a", "x < 3")], solver: timeout_solver).to_h
    assert_equal "timeout", timeout.dig("satisfiability", "status")
    assert_equal false, timeout.fetch("satisfiable")
    assert_equal "needs_review", timeout.fetch("status")

    unknown_solver = Object.new
    def unknown_solver.check(_script) = ["unknown", true]
    unknown = D::AssumptionGraph.new([constraint_node("a", "x < 3")], solver: unknown_solver).to_h
    assert_equal "unknown", unknown.dig("satisfiability", "status")
    assert_equal false, unknown.fetch("satisfiable")

    missing = D::AssumptionGraph.new([constraint_node("a", "x < 3")],
                                     solver: "definitely-not-an-smt-solver").to_h
    assert_equal "solver_unavailable", missing.dig("satisfiability", "status")
    assert_equal false, missing.fetch("satisfiable")
    refute_equal "sat", missing.dig("satisfiability", "status")
  end

  def test_sat_model_is_re_evaluated_and_a_bad_model_is_not_sat
    fake = Object.new
    def fake.check(_script)
      ["sat\n(define-fun v_x () Int 99)\n", true]
    end
    report = D::AssumptionGraph.new([constraint_node("a", "x < 3")], solver: fake).to_h
    assert_equal "witness_verification_failed", report.dig("satisfiability", "status")
    assert_equal false, report.fetch("satisfiable")
    assert_equal "invalid", report.fetch("status")
  end

  def test_positive_sat_model_and_downgrade_when_a_contradiction_is_added
    z3 = ENV["Z3_BIN"] || "z3"
    skip "z3 is not installed" unless system(z3, "--version", out: File::NULL, err: File::NULL)

    satisfiable = [
      constraint_node("lower", "x > 1"),
      constraint_node("upper", "x < 3")
    ]
    report = D::AssumptionGraph.new(satisfiable).to_h
    assert_equal "sat", report.dig("satisfiability", "status")
    assert_equal true, report.fetch("satisfiable")
    assert_equal "valid", report.fetch("status")
    assert_equal "verified", report.dig("satisfiability", "witness_verification", "status")
    assert_equal 2, report.dig("satisfiability", "model", "x")

    degraded = D::AssumptionGraph.new(satisfiable + [constraint_node("contradiction", "x == 1")]).to_h
    assert_equal "unsat", degraded.dig("satisfiability", "status")
    assert_equal false, degraded.fetch("satisfiable")
    assert_equal "invalid", degraded.fetch("status")
    assert_includes degraded.fetch("unsat_core").sort, "contradiction#0"
  end

  def test_conditional_proof_binds_assumptions_and_constraints_and_never_launders_observations
    nodes = [
      constraint_node("a", "x > 0", variables: int_variables("x")),
      constraint_node("b", "x < 3", variables: int_variables("x"))
    ]
    graph = D::AssumptionGraph.new(nodes)
    ir = graph.to_h.fetch("constraint_ir")
    selected = ir.fetch("constraints").map { _1.fetch("id") }
    digest = D::ConstraintCanon.digest(ir.fetch("constraints").map { |constraint| [constraint["id"], constraint["digest"]] })
    proof = { "ref" => "smt:neutral", "result" => "passed", "assumption_ids" => %w[a b],
              "constraint_ids" => selected, "constraint_digest" => digest }

    proved = graph.conditional_proof(assumption_ids: %w[a b], constraint_ids: selected, proof: proof)
    assert_equal "proved", proved.fetch("status")

    wrong = graph.conditional_proof(assumption_ids: %w[a], constraint_ids: selected, proof: proof)
    assert_equal "invalid", wrong.fetch("status")
    assert(wrong.fetch("issues").any? { _1.include?("assumption closure") || _1.include?("constraint") })

    observed = D::AssumptionGraph.new([
      { "id" => "o", "kind" => "observed", "provenance" => "trace", "proof_status" => "proved",
        "proof_ref" => "self-claimed", "unconditional" => true, "expression" => "x > 0", "variables" => int_variables("x") }
    ])
    observed_ir = observed.to_h.fetch("constraint_ir")
    observed_proof = proof.merge("assumption_ids" => ["o"], "constraint_ids" => observed_ir.fetch("constraints").map { _1["id"] },
                                 "constraint_digest" => D::ConstraintCanon.digest(observed_ir.fetch("constraints").map { |constraint| [constraint["id"], constraint["digest"]] }))
    laundered = observed.conditional_proof(assumption_ids: ["o"],
                                           constraint_ids: observed_ir.fetch("constraints").map { _1["id"] },
                                           proof: observed_proof)
    assert_equal "invalid", laundered.fetch("status")
    assert(laundered.fetch("issues").any? { _1.include?("observed-derived") })
  end

  def test_revalidation_detects_removed_assumptions_and_changed_dependencies
    previous = [
      { "id" => "root", "kind" => "type", "provenance" => "RBS" },
      { "id" => "middle", "kind" => "type", "provenance" => "RBS", "depends_on" => ["root"] },
      { "id" => "leaf", "kind" => "proved", "provenance" => "proof", "proof_ref" => "x", "proof_status" => "proved", "depends_on" => ["middle"] }
    ]
    removed = previous.reject { _1["id"] == "root" }
    removal = D::AssumptionGraph.new(removed).revalidate(previous)
    assert_equal "revalidation_required", removal.fetch("status")
    assert_equal ["root"], removal.fetch("removed")
    assert_includes removal.fetch("stale"), "middle"
    assert_includes removal.fetch("stale"), "leaf"

    changed_dependency = previous.map(&:dup)
    changed_dependency[1]["depends_on"] = []
    dependency = D::AssumptionGraph.new(changed_dependency).revalidate(previous)
    assert_equal "revalidation_required", dependency.fetch("status")
    assert_includes dependency.fetch("changed"), "middle"
  end
end
