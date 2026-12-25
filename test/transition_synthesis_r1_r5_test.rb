# frozen_string_literal: true

require "minitest/autorun"
require "set"
require_relative "../lib/rails_formal/domain_synthesis"
require_relative "../lib/rails_formal/transition_verifier"

class TransitionSynthesisR1R5Test < Minitest::Test
  D = RailsFormal::DomainSynthesis
  TV = RailsFormal::TransitionVerifier

  # 27.R4 Counterexample A:
  # Identical pre-state {admin: true, pending: true} with Approve success AND
  # View success. Both operations MUST be simultaneously enabled; choosing View
  # MUST NOT be treated as a negative label for Approve.
  def test_counterexample_a_simultaneously_enabled_operations_do_not_contradict
    observations = [
      {
        "id" => "a1", "operation" => "approve", "enabledness" => "enabled", "outcome" => "success",
        "enabled_operations" => %w[approve view],
        "snapshot_before" => { "admin" => true, "pending" => true },
        "snapshot_after" => { "admin" => true, "pending" => false },
        "result" => "approved", "effects" => ["update:request"]
      },
      {
        "id" => "a2", "operation" => "view", "enabledness" => "enabled", "outcome" => "success",
        "enabled_operations" => %w[approve view],
        "snapshot_before" => { "admin" => true, "pending" => true },
        "snapshot_after" => { "admin" => true, "pending" => true },
        "result" => "shown", "effects" => []
      },
      {
        "id" => "a3", "operation" => "approve", "enabledness" => "disabled", "outcome" => "business_rejection",
        "rejection_reason" => "non_admin_cannot_approve",
        "enabled_operations" => ["view"],
        "disabled_operations" => ["approve"],
        "snapshot_before" => { "admin" => false, "pending" => true },
        "snapshot_after" => { "admin" => false, "pending" => true },
        "result" => "forbidden", "effects" => []
      }
    ]
    ir = D::TransitionIR.from_observations(observations)
    assert_empty ir.fetch("diagnostics")
    assert_equal "business_rejection", ir.fetch("observations")[2].fetch("outcome")
    assert_equal "non_admin_cannot_approve", ir.fetch("observations")[2].fetch("rejection_reason")

    model = D::TransitionSynthesis.new(ir).synthesize
    approve = model.fetch("operations").fetch("approve")
    view = model.fetch("operations").fetch("view")
    assert_equal "synthesized", approve.fetch("guard_status")
    assert_equal "synthesized", view.fetch("guard_status")

    # Both approve and view are enabled in {admin: true, pending: true}
    pre = { "admin" => true, "pending" => true }
    assert_equal true, TV.evaluate_guard(approve.dig("guard", "expression"), pre).fetch("value")
    assert_equal true, TV.evaluate_guard(view.dig("guard", "expression"), pre).fetch("value")
    # In {admin: false, pending: true}, approve is disabled while view remains enabled
    pre_non_admin = { "admin" => false, "pending" => true }
    assert_equal false, TV.evaluate_guard(approve.dig("guard", "expression"), pre_non_admin).fetch("value")
    assert_equal true, TV.evaluate_guard(view.dig("guard", "expression"), pre_non_admin).fetch("value")
    assert_equal "consistent", model.dig("observation_replay", "status")
  end

  # 27.R4 Counterexample B:
  # Missing `admin` in one observation MUST NOT be imputed as `false` via default_literal.
  def test_counterexample_b_missing_pre_state_variable_is_not_imputed_as_false
    observations = [
      {
        "id" => "b1", "operation" => "approve", "enabledness" => "enabled", "outcome" => "success",
        "snapshot_before" => { "admin" => true, "pending" => true },
        "snapshot_after" => { "admin" => true, "pending" => false },
        "result" => "ok", "effects" => ["update:request"]
      },
      {
        "id" => "b2", "operation" => "approve", "enabledness" => "disabled", "outcome" => "business_rejection",
        "rejection_reason" => "not_pending",
        "snapshot_before" => { "pending" => false }, # `admin` is MISSING, NOT false!
        "snapshot_after" => { "pending" => false },
        "result" => "denied", "effects" => []
      }
    ]
    ir = D::TransitionIR.from_observations(observations)
    assert_equal "partial", ir.fetch("observations")[1].fetch("observation_completeness")
    assert_equal ["admin"], ir.fetch("observations")[1].fetch("missing_before_keys")
    assert_equal "missing", ir.fetch("observations")[1].dig("typed_snapshot_before", "admin", "type")
    assert_equal false, ir.fetch("observations")[1].dig("typed_snapshot_before", "admin", "present")

    model = D::TransitionSynthesis.new(ir).synthesize
    guard = model.dig("operations", "approve", "guard")
    assert_equal "unknown_partial_observation", guard.fetch("status")
    assert_nil guard.fetch("expression")
    assert_equal ["admin"], guard.fetch("missing_variables")
    refute_respond_to D::TransitionSynthesis.new(ir), :default_literal
  end

  # 27.R4 Counterexample C:
  # Missing key in snapshot_before/after MUST NOT be treated as nil or become a frame/update.
  # Meanwhile, an explicit known nil (present: true, value: nil) IS distinct from missing.
  def test_counterexample_c_missing_key_never_becomes_frame_while_known_nil_is_distinct
    observations = [
      {
        "id" => "c1", "operation" => "approve", "enabledness" => "enabled", "outcome" => "success",
        "snapshot_before" => { "admin" => true, "note" => nil, "count" => 0, "tags" => Set.new },
        "snapshot_after" => { "admin" => true, "note" => nil, "count" => 0, "tags" => Set.new },
        "result" => "ok", "effects" => []
      },
      {
        "id" => "c2", "operation" => "approve", "enabledness" => "enabled", "outcome" => "success",
        "snapshot_before" => { "admin" => true, "note" => nil, "count" => 0, "tags" => Set.new, "audit_flag" => false },
        "snapshot_after" => { "admin" => true, "note" => nil, "count" => 0, "tags" => Set.new }, # audit_flag missing after!
        "result" => "ok", "effects" => []
      }
    ]
    ir = D::TransitionIR.from_observations(observations)
    # Typed distinction: missing vs null vs false vs 0 vs empty Set
    typed0 = ir.fetch("observations")[0].fetch("typed_snapshot_before")
    assert_equal "missing", typed0.dig("audit_flag", "type")
    assert_equal "null", typed0.dig("note", "type")
    assert_equal "int", typed0.dig("count", "type")
    assert_equal "Set[empty]", typed0.dig("tags", "type")
    assert_equal "bool", ir.fetch("observations")[1].dig("typed_snapshot_before", "audit_flag", "type")

    model = D::TransitionSynthesis.new(ir).synthesize
    updates = model.dig("operations", "approve", "updates")
    assert_equal "unknown_partial_observation", updates.dig("audit_flag", "kind")
    refute_includes model.dig("operations", "approve", "frames"), "audit_flag"
    assert_includes model.dig("operations", "approve", "unknown_update_variables"), "audit_flag"

    # Known nil, 0, and empty Set present on both sides ARE valid frames
    assert_equal "frame", updates.dig("note", "kind")
    assert_equal "null", updates.dig("note", "value_type")
    assert_equal "frame", updates.dig("count", "kind")
    assert_equal "frame", updates.dig("tags", "kind")
  end

  # 27.R4 Counterexample D:
  # Guard evaluation errors or unsynthesized guards MUST NOT silently become false
  # and MUST NOT allow search_unobserved to report complete_over_synthesized_model.
  def test_counterexample_d_guard_errors_never_report_complete_over_synthesized_model
    observations = [
      {
        "id" => "d1", "operation" => "approve", "enabledness" => "enabled", "outcome" => "success",
        "snapshot_before" => { "admin" => true, "pending" => true },
        "snapshot_after" => { "admin" => true, "pending" => false },
        "result" => "ok", "effects" => []
      },
      {
        "id" => "d1_neg", "operation" => "approve", "enabledness" => "disabled", "outcome" => "business_rejection",
        "rejection_reason" => "requires_admin",
        "snapshot_before" => { "admin" => false, "pending" => true },
        "snapshot_after" => { "admin" => false, "pending" => true },
        "result" => "forbidden", "effects" => []
      },
      {
        "id" => "d2", "operation" => "cancel", "enabledness" => "enabled", "outcome" => "success",
        "snapshot_before" => { "pending" => true }, # missing `admin`!
        "snapshot_after" => { "pending" => false },
        "result" => "ok", "effects" => []
      }
    ]
    ir = D::TransitionIR.from_observations(observations)
    model = D::TransitionSynthesis.new(ir).synthesize
    search = model.fetch("unobserved_transitions")

    # When evaluating approve's guard on d2's pre-state (missing `admin`), or if any guard is unknown,
    # search must NEVER claim complete_over_synthesized_model!
    refute_equal "complete_over_synthesized_model", search.fetch("status")
    assert_equal "incomplete_unknown_guards", search.fetch("status")
    assert_operator search.fetch("unknown_guard_count"), :>, 0
    assert_operator search.fetch("uninspected_transitions"), :>, 0
  end

  # 27.R4 Counterexample E:
  # unobserved_transitions(limit: 1) MUST honor the caller's budget instead of hardcoded 64.
  def test_counterexample_e_unobserved_transitions_enforces_caller_limit_budget
    observations = [
      {
        "id" => "e1", "operation" => "step", "enabledness" => "enabled", "outcome" => "success",
        "snapshot_before" => { "active" => true, "count" => 0 },
        "snapshot_after" => { "active" => true, "count" => 1 },
        "result" => "ok", "effects" => ["inc"]
      },
      {
        "id" => "e2", "operation" => "step", "enabledness" => "enabled", "outcome" => "success",
        "snapshot_before" => { "active" => true, "count" => 1 },
        "snapshot_after" => { "active" => true, "count" => 2 },
        "result" => "ok", "effects" => ["inc"]
      }
    ]
    ir = D::TransitionIR.from_observations(observations)
    synthesis = D::TransitionSynthesis.new(ir)

    bounded = synthesis.unobserved_transitions(limit: 1)
    assert_equal 1, bounded.fetch("limit")
    assert_equal 1, bounded.dig("search_budget", "limit")
    assert_equal "truncated", bounded.fetch("status")
    assert_equal true, bounded.dig("search_budget", "exhausted")
    assert_operator bounded.fetch("states_explored"), :<=, 1
    assert_operator bounded.fetch("transitions").length, :<=, 1

    bounded3 = synthesis.unobserved_transitions(limit: 3)
    assert_equal 3, bounded3.fetch("limit")
    assert_equal "truncated", bounded3.fetch("status")
    assert_operator bounded3.fetch("states_explored"), :<=, 3
  end

  # 27.R3 & 27.R5: Logical inclusion direction, contradictory diagnostics, and multi-op workflow replay.
  def test_logical_inclusion_direction_diagnostics_and_multi_op_workflow_replay
    observations = [
      {
        "id" => "w1", "operation" => "submit", "enabledness" => "enabled", "outcome" => "success",
        "enabled_operations" => ["submit"], "disabled_operations" => ["approve"],
        "snapshot_before" => { "admin" => true, "pending" => false, "used" => 0 },
        "snapshot_after" => { "admin" => true, "pending" => true, "used" => 2 },
        "result" => "ok", "effects" => ["insert:request"]
      },
      {
        "id" => "w2", "operation" => "approve", "enabledness" => "enabled", "outcome" => "success",
        "enabled_operations" => %w[approve view], "disabled_operations" => ["submit"],
        "snapshot_before" => { "admin" => true, "pending" => true, "used" => 2 },
        "snapshot_after" => { "admin" => true, "pending" => false, "used" => 2 },
        "result" => "ok", "effects" => ["update:request"]
      },
      {
        "id" => "w3", "operation" => "approve", "enabledness" => "disabled", "outcome" => "business_rejection",
        "rejection_reason" => "requires_admin",
        "enabled_operations" => ["view"], "disabled_operations" => %w[approve submit],
        "snapshot_before" => { "admin" => false, "pending" => true, "used" => 2 },
        "snapshot_after" => { "admin" => false, "pending" => true, "used" => 2 },
        "result" => "forbidden", "effects" => []
      },
      {
        "id" => "w4", "operation" => "view", "enabledness" => "enabled", "outcome" => "success",
        "enabled_operations" => %w[approve view], "disabled_operations" => ["submit"],
        "snapshot_before" => { "admin" => true, "pending" => true, "used" => 2 },
        "snapshot_after" => { "admin" => true, "pending" => true, "used" => 2 },
        "result" => "ok", "effects" => []
      }
    ]
    ir = D::TransitionIR.from_observations(observations)
    synthesis = D::TransitionSynthesis.new(ir)
    model = synthesis.synthesize

    inclusion = synthesis.check_test_inclusion("approve", "admin")
    assert_equal "entailed", inclusion.fetch("status")
    assert_equal "synthesized_guard_implies_test_guard", inclusion.fetch("direction")
    assert_equal true, inclusion.fetch("non_vacuous")

    # Multi-op workflow replay: same state has both approve & view enabled, while non-admin approve is disabled
    workflow = [
      { "operation" => "view", "before" => { "admin" => true, "pending" => true, "used" => 2 } },
      { "operation" => "approve", "before" => { "admin" => true, "pending" => true, "used" => 2 } },
      { "operation" => "approve", "before" => { "admin" => false, "pending" => true, "used" => 2 } },
      { "operation" => "approve", "before" => { "pending" => true } } # missing `admin` -> guard_evaluation_error!
    ]
    plan = D::NeutralWorkflowReplay.plan(model, workflow)
    assert_equal %w[enabled enabled disabled guard_evaluation_error], plan.fetch("steps").map { _1.fetch("status") }

    replayed = D::NeutralWorkflowReplay.replay(plan, executor: lambda do |op, before, _step|
      case op
      when "view"
        { "status" => "observed", "after" => before.dup, "effects" => [] }
      when "approve"
        { "status" => "observed", "after" => before.merge("pending" => false), "effects" => ["update:request"] }
      end
    end)
    assert_equal "replayed_or_blocked", replayed.fetch("status")
    assert_equal %w[replayed replayed skipped skipped], replayed.fetch("steps").map { _1.fetch("replay_status") }
  end
end
