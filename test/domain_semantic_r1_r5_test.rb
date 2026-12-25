# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/domain_synthesis"
require_relative "../lib/rails_formal/domain_semantic_verifier"

class DomainSemanticR1R5Test < Minitest::Test
  D = RailsFormal::DomainSynthesis
  V = RailsFormal::DomainSemanticVerifier

  def valid_vocabulary
    [
      { "name" => "admin", "concept" => "actor_role", "type" => "bool", "relation" => "attribute",
        "provenance" => { "source" => "model:User", "revision" => "rev-1", "evaluation_point" => "pre_state" },
        "evaluation_point" => "pre_state" },
      { "name" => "active", "concept" => "account_status", "type" => "bool", "relation" => "attribute",
        "provenance" => { "source" => "model:User", "revision" => "rev-1", "evaluation_point" => "pre_state" },
        "evaluation_point" => "pre_state" }
    ]
  end

  def verified_run(knob:, baseline_outcome: true, intervened_outcome: false, isolated: true, tamper_hash: false)
    payload = {
      "knob" => knob,
      "fixed_conditions" => { "active" => true },
      "isolated" => isolated,
      "before_state" => { knob => true },
      "after_state" => { knob => false },
      "baseline_outcome" => baseline_outcome,
      "intervened_outcome" => intervened_outcome,
      "comparison_target" => "baseline-001"
    }
    digest = tamper_hash ? ("0" * 64) : V.sha256_of(payload)
    payload.merge("evidence_sha256" => digest)
  end

  # 22.R5 Counterexample A:
  # SQL trace without evaluation_point/observed_at MUST NOT default to pre_state.
  def test_counterexample_a_rejects_omitted_or_contradictory_evaluation_point
    layer = D::DomainSemanticLayer.new(valid_vocabulary)
    omitted = layer.sql_trace_to_predicate(
      "operation" => "select",
      "table" => "approvals",
      "columns" => ["id"],
      "filters" => [{ "column" => "request_id", "operator" => "=", "value" => "request_id" }]
    )
    assert_equal "diagnostic_only", omitted.fetch("status")
    assert_equal true, omitted.fetch("diagnostic_only")
    assert_equal false, omitted.fetch("eligible_for_synthesis")
    assert_equal "unknown", omitted.fetch("evaluation_point")

    # Contradictory provenance evaluation_point vs trace evaluation_point
    contradictory = layer.sql_trace_to_predicate(
      "operation" => "select",
      "table" => "approvals",
      "columns" => ["id"],
      "evaluation_point" => "pre_state",
      "provenance" => { "evaluation_point" => "post_decision", "source" => "sql_log" },
      "filters" => [{ "column" => "request_id", "operator" => "=", "value" => "request_id" }]
    )
    assert_equal "diagnostic_only", contradictory.fetch("status")
    assert_equal false, contradictory.fetch("eligible_for_synthesis")

    # Unverified provenance flag
    unverified = layer.sql_trace_to_predicate(
      "operation" => "select",
      "table" => "approvals",
      "columns" => ["id"],
      "evaluation_point" => "pre_state",
      "provenance_verified" => false,
      "filters" => [{ "column" => "request_id", "operator" => "=", "value" => "request_id" }]
    )
    assert_equal "diagnostic_only", unverified.fetch("status")
    assert_equal false, unverified.fetch("eligible_for_synthesis")
  end

  # 22.R5 Counterexample B:
  # Identical training/holdout rows + bare self-declared interventions MUST NOT promote.
  def test_counterexample_b_rejects_holdout_leakage_and_unverified_interventions
    rows = [
      { "observation_id" => "obs-1", "values" => { "admin" => "true" }, "result" => true },
      { "observation_id" => "obs-2", "values" => { "admin" => "false" }, "result" => false }
    ]
    training = { "split" => "train", "variables" => [{ "name" => "admin", "type" => "bool" }], "rows" => rows }
    leaked_holdout = { "split" => "holdout", "variables" => training["variables"], "rows" => rows }
    bare_interventions = { "admin" => { "used_knobs" => ["admin"], "causal_knobs" => ["admin"] } }

    layer = D::DomainSemanticLayer.new(valid_vocabulary)
    result = layer.label_candidates(["admin"], training: training, holdout: leaked_holdout, interventions: bare_interventions).first
    assert_equal false, result.fetch("promotion_allowed")
    refute_equal "business_rule_candidate", result.fetch("label")
    assert_equal "leakage_detected", result.dig("axes", "holdout_transfer")
    assert_equal "unverified_self_declared", result.dig("axes", "intervention_support")
    assert_equal 2, result.dig("denominators", "overlapping_rows")

    # Even with independent holdout, bare self-declared interventions MUST NOT promote
    indep_train = {
      "split" => "train",
      "variables" => [{ "name" => "admin", "type" => "bool" }, { "name" => "active", "type" => "bool" }],
      "rows" => [
        { "observation_id" => "t1", "values" => { "admin" => "true", "active" => "true" }, "result" => true },
        { "observation_id" => "t2", "values" => { "admin" => "false", "active" => "true" }, "result" => false }
      ]
    }
    indep_holdout = {
      "split" => "holdout",
      "variables" => indep_train["variables"],
      "rows" => [
        { "observation_id" => "h1", "values" => { "admin" => "true", "active" => "false" }, "result" => true },
        { "observation_id" => "h2", "values" => { "admin" => "false", "active" => "false" }, "result" => false }
      ]
    }
    bare_only = layer.label_candidates(["admin"], training: indep_train, holdout: indep_holdout, interventions: bare_interventions).first
    assert_equal "transfers", bare_only.dig("axes", "holdout_transfer")
    assert_equal "unverified_self_declared", bare_only.dig("axes", "intervention_support")
    assert_equal false, bare_only.fetch("promotion_allowed")

    # Tampered evidence_sha256 or non-isolated run MUST also fail
    tampered_int = { "admin" => { "used_knobs" => ["admin"], "causal_knobs" => ["admin"],
                                  "evidence" => [verified_run(knob: "admin", tamper_hash: true)] } }
    tampered_res = layer.label_candidates(["admin"], training: indep_train, holdout: indep_holdout, interventions: tampered_int).first
    assert_equal "invalid_evidence", tampered_res.dig("axes", "intervention_support")
    assert_equal false, tampered_res.fetch("promotion_allowed")

    # Empty holdout MUST NOT count as transfer
    empty_holdout = { "split" => "holdout", "variables" => indep_train["variables"], "rows" => [] }
    valid_int = { "admin" => { "used_knobs" => ["admin"], "causal_knobs" => ["admin"],
                               "evidence" => [verified_run(knob: "admin")] } }
    empty_res = layer.label_candidates(["admin"], training: indep_train, holdout: empty_holdout, interventions: valid_int).first
    assert_equal "empty_holdout", empty_res.dig("axes", "holdout_transfer")
    assert_equal false, empty_res.fetch("promotion_allowed")

    # Valid positive case: independent holdout + verified #25 intervention -> business_rule_candidate
    good_res = layer.label_candidates(["admin"], training: indep_train, holdout: indep_holdout, interventions: valid_int).first
    assert_equal "business_rule_candidate", good_res.fetch("label")
    assert_equal true, good_res.fetch("promotion_allowed")
    assert_equal "supported", good_res.dig("axes", "intervention_support")
  end

  # 22.R5 Counterexample C:
  # Invalid vocabulary (missing concept/relation/provenance) MUST fail closed and yield no eligible candidates.
  def test_counterexample_c_invalid_vocabulary_fails_closed
    bad_vocab = [
      { "name" => "admin", "type" => "bool", "evaluation_point" => "pre_state" }
    ]
    layer = D::DomainSemanticLayer.new(bad_vocab)
    report = layer.filter(["admin"])
    assert_equal "invalid", report.dig("vocabulary_status", "status")
    assert_empty report.fetch("eligible")
    assert_equal "excluded_invalid_vocabulary_entry", report.fetch("excluded").first.fetch("status")

    # Even if one entry is valid and another entry in the same vocabulary is invalid,
    # filter must fail closed for the whole vocabulary.
    mixed_vocab = valid_vocabulary + [{ "name" => "broken", "type" => "int", "evaluation_point" => "pre_state" }]
    mixed_report = D::DomainSemanticLayer.new(mixed_vocab).filter(["admin", "broken"])
    assert_equal "invalid", mixed_report.dig("vocabulary_status", "status")
    assert_empty mixed_report.fetch("eligible")

    # Independent pre-state snapshot verification (22.R1)
    snap_report = D::DomainSemanticLayer.new(valid_vocabulary).filter(["admin", "active"], pre_state_snapshot: { "admin" => true })
    assert_equal ["admin"], snap_report.fetch("eligible")
    assert_equal "excluded_not_in_pre_state", snap_report.fetch("excluded").first.fetch("status")
  end

  # 22.R5 Counterexample D & 22.R2:
  # SQL NULL 3-valued logic, ambiguous join columns, unknown expressions, and differential oracle validation.
  def test_counterexample_d_typed_sql_ir_3vl_and_differential_validation
    layer = D::DomainSemanticLayer.new(valid_vocabulary)
    schema = {
      "roles" => %w[id user_id role],
      "users" => %w[id active]
    }

    # Comparison with NULL must be rejected (SQL = NULL is UNKNOWN in 3VL)
    null_cmp = layer.sql_trace_to_predicate(
      { "operation" => "select", "table" => "roles", "columns" => ["role"], "evaluation_point" => "pre_state",
        "filters" => [{ "column" => "role", "operator" => "=", "value" => nil }] },
      pre_state_schema: schema
    )
    assert_equal "diagnostic_only", null_cmp.fetch("status")
    assert_includes null_cmp.fetch("reason"), "3-valued logic"

    # Ambiguous unqualified column across joined tables must be rejected
    ambiguous = layer.sql_trace_to_predicate(
      { "operation" => "select", "table" => "roles", "columns" => ["role"], "evaluation_point" => "pre_state",
        "joins" => [{ "table" => "users", "kind" => "inner", "on" => [["id", "user_id"]] }],
        "filters" => [{ "column" => "id", "operator" => "=", "value" => 1 }] },
      pre_state_schema: schema
    )
    assert_equal "diagnostic_only", ambiguous.fetch("status")
    assert_includes ambiguous.fetch("reason"), "ambiguous"

    # Raw/unsafe SQL expression must be rejected
    raw_expr = layer.sql_trace_to_predicate(
      { "operation" => "select", "table" => "roles", "columns" => ["role"], "evaluation_point" => "pre_state",
        "filters" => [{ "column" => "role", "operator" => "=", "value" => "1 OR 1=1" }] },
      pre_state_schema: schema
    )
    assert_equal "diagnostic_only", raw_expr.fetch("status")

    # Valid qualified inner join + 3VL evaluation + differential oracle check
    mapped = layer.sql_trace_to_predicate(
      { "operation" => "select", "table" => "roles", "columns" => ["role"], "evaluation_point" => "pre_state",
        "joins" => [{ "table" => "users", "kind" => "inner", "on" => [["id", "user_id"]] }],
        "filters" => [
          { "table" => "users", "column" => "id", "operator" => "=", "value" => "actor_id" },
          { "table" => "roles", "column" => "role", "operator" => "=", "value" => "\"admin\"" }
        ] },
      pre_state_schema: schema
    )
    assert_equal "mapped", mapped.fetch("status")
    ir = mapped.fetch("predicate_ir")
    assert_equal "sql_three_valued_false_for_unknown", ir.dig("semantics", "null_logic")

    db = {
      "users" => [{ "id" => 1, "active" => true }, { "id" => nil, "active" => true }],
      "roles" => [{ "id" => 10, "user_id" => 1, "role" => "admin" }, { "id" => 11, "user_id" => nil, "role" => "admin" }]
    }
    # Independent reference oracle (matches SQL INNER JOIN + WHERE 3VL)
    oracle = lambda do |_pred_ir, state_db, binds|
      actor = binds["actor_id"]
      next false if actor.nil?

      state_db["roles"].any? do |r|
        state_db["users"].any? do |u|
          !u["id"].nil? && !r["user_id"].nil? && u["id"] == r["user_id"] &&
            u["id"] == actor && r["role"] == "admin"
        end
      end
    end

    eq_hit = V.validate_sql_predicate_equivalence(ir, pre_state_db: db, bindings: { "actor_id" => 1 }, oracle: oracle)
    assert_equal "equivalent", eq_hit.fetch("status")
    assert_equal true, eq_hit.fetch("ir_result")

    # NULL bind variable -> 3VL UNKNOWN -> EXISTS returns false (never matches NULL user_id!)
    eq_null = V.validate_sql_predicate_equivalence(ir, pre_state_db: db, bindings: { "actor_id" => nil }, oracle: oracle)
    assert_equal "equivalent", eq_null.fetch("status")
    assert_equal false, eq_null.fetch("ir_result")
  end
end
