# frozen_string_literal: true

require "digest"
require "json"
require "minitest/autorun"
require_relative "../lib/rails_formal/spec_views"
require_relative "../lib/rails_formal/verification_portfolio"

class SpecMap39Test < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  V = RailsFormal::SpecViews
  P = RailsFormal::VerificationPortfolio

  def base_model(projection: nil, transitions: nil, invariants: nil, concepts: nil, initial: nil, initial_states: nil)
    model = {
      "schema_version" => 1,
      "workflow" => "neutral_workflow",
      "source" => "test/fixtures/neutral_model.json",
      "concepts" => concepts || [{ "id" => "counter", "kind" => "entity", "description" => "Bounded counter" }],
      "states" => %w[pending done],
      "transitions" => transitions || [
        { "from" => "pending", "to" => "done", "operation" => "step1", "guard" => "x == 1" }
      ],
      "invariants" => invariants || [
        { "id" => "bounded_x", "description" => "x <= 2" }
      ],
      "boundaries" => ["Neutral fixture boundary."]
    }
    model["quint_projection"] = projection if projection
    model["initial"] = initial if initial
    model["initial_states"] = initial_states if initial_states
    model
  end

  def base_refinement
    {
      "abstract_state" => { "x" => "int" },
      "observations" => [],
      "effect_contract" => {},
      "operations" => {
        "step0" => { "summary" => "advance 0->1" },
        "step1" => { "summary" => "advance 1->2" }
      }
    }
  end

  def base_plan(properties: nil)
    {
      "properties" => properties || [
        { "id" => "bounded_x", "status" => "not_run", "required_methods" => ["quint"] }
      ],
      "declared_gaps" => [],
      "gaps" => []
    }
  end

  def neutral_auth_ir(approve_rule: nil, evaluator: nil)
    owner = { "label" => "owner", "employee_id" => 99, "role" => { "kind" => "Member", "department" => "eng" } }
    actors = [
      { "label" => "admin", "employee_id" => 1, "role" => { "kind" => "Admin" } },
      { "label" => "member same dept", "employee_id" => 11, "role" => { "kind" => "Member", "department" => "eng" } },
      owner
    ]
    {
      "kind" => "typed_authorization_ir",
      "schema_version" => 1,
      "source" => "test/fixtures/neutral_auth.rb",
      "source_sha256" => Digest::SHA256.hexdigest("neutral_auth"),
      "types" => {
        "Role" => ["Admin", "Manager(department)", "Member(department)"],
        "LeaveAction" => %w[View Request Approve],
        "LeaveParty" => { "employee_id" => "Nat", "role" => "Role" }
      },
      "domain" => { "owner" => owner, "actors" => actors },
      "rules" => {
        "View" => {
          "op" => "or",
          "args" => [
            { "op" => "eq", "left" => "actor.employee_id", "right" => "owner.employee_id" },
            { "op" => "supervises", "supervisor" => "actor.role", "subordinate" => "owner.role" }
          ]
        },
        "Request" => { "op" => "eq", "left" => "actor.employee_id", "right" => "owner.employee_id" },
        "Approve" => approve_rule || {
          "op" => "and",
          "args" => [
            { "op" => "neq", "left" => "actor.employee_id", "right" => "owner.employee_id" },
            { "op" => "supervises", "supervisor" => "actor.role", "subordinate" => "owner.role" }
          ]
        }
      },
      "evaluator" => evaluator
    }
  end

  # Counterexample A (39.R1, 39.R2, 39.R4):
  # Concrete states x=0 and x=1 both project to label "pending".
  # Full concrete-state visited exploration must explore x=1 and discover
  # pending -> done via step1, with concrete witnesses and modality="may".
  def test_counterexample_a_explores_distinct_concrete_states_sharing_a_label
    quint_src = <<~QNT
      module counterexample_a {
        var x: int

        action init = all {
          x' = 0
        }

        action step0 = if (x == 0) {
          all { x' = 1 }
        }

        action step1 = if (x == 1) {
          all { x' = 2 }
        }

        action step = any { step0, step1 }

        invariant bounded_x = x <= 2
      }
    QNT
    quint = V::QuintModel.parse(quint_src, path: "test/fixtures/counterexample_a.qnt")
    assert_equal "parsed", quint.fetch("parse_status"), quint.fetch("errors").inspect

    projection = {
      "state_variables" => ["x"],
      "domains" => { "x" => [0, 1, 2] },
      "labels" => [
        { "id" => "pending", "predicate" => "x < 2" },
        { "id" => "done", "predicate" => "x == 2" }
      ]
    }
    spec_map = V::SpecificationMap.new(
      model: base_model(projection: projection),
      refinement: base_refinement,
      plan: base_plan,
      quint: quint,
      authorization_ir: neutral_auth_ir
    )
    data = spec_map.to_h
    qsm = data.fetch("quint_state_model")

    assert_equal "complete", qsm.fetch("completeness")
    assert_equal [{ "x" => 0 }, { "x" => 1 }, { "x" => 2 }], qsm.fetch("concrete_states")
    assert_equal 3, qsm.fetch("concrete_state_count")
    assert_equal %w[pending done], qsm.fetch("states")
    assert_equal ["pending"], qsm.fetch("initial_labels")

    # pending -> pending (non-stuttering abstract self-loop from x=0 to x=1)
    p_to_p = qsm.fetch("transitions").find { |t| t["from"] == "pending" && t["to"] == "pending" && t["operation"] == "step0" }
    refute_nil p_to_p
    assert_equal true, p_to_p.fetch("self_loop")
    assert_equal false, p_to_p.fetch("stutter_only")
    assert_equal({ "x" => 0 }, p_to_p.fetch("from_concrete"))
    assert_equal({ "x" => 1 }, p_to_p.fetch("to_concrete"))
    assert_equal({ "x" => 0 }, p_to_p.fetch("guard_bindings"))
    assert_equal "may", p_to_p.fetch("modality")

    # pending -> done (dropped by old label-visited implementation!)
    p_to_d = qsm.fetch("transitions").find { |t| t["from"] == "pending" && t["to"] == "done" && t["operation"] == "step1" }
    refute_nil p_to_d, "pending -> done transition must be discovered via concrete state x=1"
    assert_equal "step1", p_to_d.fetch("action")
    assert_equal({ "x" => 1 }, p_to_d.fetch("from_concrete"))
    assert_equal({ "x" => 2 }, p_to_d.fetch("to_concrete"))
    assert_equal({ "x" => 1 }, p_to_d.fetch("guard_bindings"))
    assert_equal quint.fetch("sha256"), p_to_d.fetch("source_sha256")
    assert_equal "may", p_to_d.fetch("modality")
    assert_equal 1, p_to_d.fetch("witness_count")
    assert_equal({ "x" => 1 }, p_to_d.fetch("witnesses").first.fetch("from_concrete"))
    assert_equal({ "x" => 2 }, p_to_d.fetch("witnesses").first.fetch("to_concrete"))

    # Differential check against independent reference IR (39.R2)
    diff = spec_map.diff_with_reference_ir(
      "concrete_states" => [{ "x" => 0 }, { "x" => 1 }, { "x" => 2 }],
      "abstract_edges" => [
        { "from" => "pending", "to" => "pending", "operation" => "step0" },
        { "from" => "pending", "to" => "done", "operation" => "step1" }
      ]
    )
    assert_equal true, diff.fetch("matched"), diff.inspect
  end

  # Counterexample B (39.R3, 39.R4):
  # Mermaid initial arrows must come from real init (never hardcoded `[*] --> none`).
  def test_counterexample_b_initial_states_derived_from_real_init_and_multi_init
    quint_done = V::QuintModel.parse(<<~QNT, path: "test/fixtures/init_done.qnt")
      module init_done {
        var x: int
        action init = all { x' = 2 }
        action noop = all { x' = x }
      }
    QNT
    projection = {
      "state_variables" => ["x"],
      "domains" => { "x" => [0, 1, 2] },
      "labels" => [
        { "id" => "pending", "predicate" => "x < 2" },
        { "id" => "done", "predicate" => "x == 2" }
      ]
    }
    md_done = V::SpecificationMap.new(
      model: base_model(projection: projection),
      refinement: base_refinement,
      plan: base_plan,
      quint: quint_done,
      authorization_ir: neutral_auth_ir
    ).to_markdown
    assert_includes md_done, "  [*] --> done"
    refute_includes md_done, "  [*] --> none"

    # Non-deterministic multi-init producing both pending and done
    quint_multi = V::QuintModel.parse(<<~QNT, path: "test/fixtures/multi_init.qnt")
      module multi_init {
        var x: int
        action init = any {
          all { x' = 0 },
          all { x' = 2 }
        }
        action step0 = if (x == 0) { all { x' = 2 } }
      }
    QNT
    map_multi = V::SpecificationMap.new(
      model: base_model(projection: projection),
      refinement: base_refinement,
      plan: base_plan,
      quint: quint_multi,
      authorization_ir: neutral_auth_ir
    )
    data_multi = map_multi.to_h
    assert_equal %w[pending done], data_multi.dig("quint_state_model", "initial_labels")
    md_multi = map_multi.to_markdown
    assert_includes md_multi, "  [*] --> pending"
    assert_includes md_multi, "  [*] --> done"
    refute_includes md_multi, "  [*] --> none"

    # Curated-only model without declared initial state emits `[*] --> unknown`, never `none`
    md_curated = V::SpecificationMap.new(
      model: base_model(projection: nil),
      refinement: base_refinement,
      plan: base_plan,
      quint: nil,
      authorization_ir: neutral_auth_ir
    ).to_markdown
    assert_includes md_curated, "  [*] --> unknown"
    refute_includes md_curated, "  [*] --> none"
  end

  def test_missing_or_empty_init_fails_closed
    projection = {
      "state_variables" => ["x"],
      "domains" => { "x" => [0, 1] },
      "labels" => [{ "id" => "zero", "predicate" => "x == 0" }]
    }

    no_init = V::QuintModel.parse("module no_init { var x: int\n action step0 = all { x' = 1 }\n }")
    assert_raises(V::InvalidModel) do
      V::SpecificationMap.new(
        model: base_model(projection: projection),
        refinement: base_refinement,
        plan: base_plan,
        quint: no_init,
        authorization_ir: neutral_auth_ir
      ).to_h
    end

    empty_init = V::QuintModel.parse("module empty_init { var x: int\n action init = all { }\n }")
    assert_raises(V::InvalidModel) do
      V::SpecificationMap.new(
        model: base_model(projection: projection),
        refinement: base_refinement,
        plan: base_plan,
        quint: empty_init,
        authorization_ir: neutral_auth_ir
      ).to_h
    end
  end

  # Counterexample C (39.R3, 39.R4):
  # Authorization table must derive conditions from typed IR, cross-check
  # against execution, detect mismatches, and reject untyped raw-string hacks.
  def test_counterexample_c_typed_authorization_ir_changes_and_mismatch_detection
    # 1. Changed typed IR (Approve always false) updates both condition and results.
    deny_all_ir = neutral_auth_ir(approve_rule: { "op" => "const", "value" => false })
    data_denied = V::SpecificationMap.new(
      model: base_model,
      refinement: base_refinement,
      plan: base_plan,
      authorization_ir: deny_all_ir
    ).to_h
    pm_denied = data_denied.fetch("permission_matrix")
    assert_equal "consistent_on_sampled_domain", pm_denied.fetch("consistency_status")
    assert_empty pm_denied.fetch("mismatches")
    assert_equal "finite_sampled_domain_only", pm_denied.fetch("domain_scope")
    assert_equal false, pm_denied.fetch("general_guarantee")
    admin_row = pm_denied.fetch("rows").find { |r| r["actor"] == "admin" }
    assert_equal false, admin_row.dig("actions", "Approve")
    assert_equal "false", admin_row.dig("conditions", "Approve")

    # 2. Mismatch between typed IR condition and runtime evaluator is detected!
    mismatched_ir = neutral_auth_ir(evaluator: lambda do |actor, action, owner|
      return false if action == "Approve" # Runtime denies Approve even though IR allows admin!
      return actor["employee_id"] == owner["employee_id"] if action == "Request"

      true
    end)
    data_mismatch = V::SpecificationMap.new(
      model: base_model,
      refinement: base_refinement,
      plan: base_plan,
      authorization_ir: mismatched_ir
    ).to_h
    pm_mismatch = data_mismatch.fetch("permission_matrix")
    assert_equal "mismatch_detected", pm_mismatch.fetch("consistency_status")
    assert(pm_mismatch.fetch("mismatches").any? { |m| m["actor"] == "admin" && m["action"] == "Approve" })
    assert_includes data_mismatch.dig("verification", "unverified_requirements"), "permission_matrix:mismatch_detected"

    # 3. Raw string hack in authorization_ir is rejected (fail closed).
    raw_string_ir = neutral_auth_ir
    raw_string_ir["rules"]["Approve"] = "actor.employee_id != owner.employee_id"
    assert_raises(V::InvalidModel) do
      V::SpecificationMap.new(
        model: base_model,
        refinement: base_refinement,
        plan: base_plan,
        authorization_ir: raw_string_ir
      ).to_h
    end
  end

  # Counterexample D (39.R4, 39.R5):
  # Name-only Quint action match or bare self-declared plan `status: "passed"`
  # must NEVER be promoted to verified.
  def test_counterexample_d_rejects_name_only_transition_match_and_self_declared_passed
    quint = V::QuintModel.parse(<<~QNT, path: "test/fixtures/counterexample_d.qnt")
      module counterexample_d {
        var x: int
        action init = all { x' = 0 }
        action step1 = if (x == 0) { all { x' = 1 } }
        invariant bounded_x = x <= 2
      }
    QNT
    projection = {
      "state_variables" => ["x"],
      "domains" => { "x" => [0, 1, 2] },
      "labels" => [
        { "id" => "pending", "predicate" => "x < 2" },
        { "id" => "done", "predicate" => "x == 2" }
      ]
    }
    # Curated transition claims `pending -> done` via `step1`, but Quint `step1`
    # only goes `x=0 -> x=1` (`pending -> pending`).
    # Plan claims `bounded_x` is `passed` with NO verified evidence.
    plan_self_declared = base_plan(properties: [
      { "id" => "bounded_x", "status" => "passed", "required_methods" => ["quint"] }
    ])
    data = V::SpecificationMap.new(
      model: base_model(projection: projection),
      refinement: base_refinement,
      plan: plan_self_declared,
      quint: quint,
      authorization_ir: neutral_auth_ir
    ).to_h

    curated_tr = data.fetch("curated_transitions").first
    assert_equal "unverified_name_only_mismatch", curated_tr.fetch("verification_status")
    assert_includes data.dig("verification", "unverified_requirements"), "transition:step1:pending->done"

    inv = data.fetch("invariants").first
    assert_equal "unverified_self_declared_plan", inv.fetch("verification_status")
    assert_includes data.dig("verification", "rejected_self_declared_passed"), "bounded_x"
    assert_includes data.dig("verification", "unverified_requirements"), "invariant:bounded_x"

    # With actual verified evidence (valid 64-hex sha256 + verified=true + passed),
    # the property IS promoted to verified_with_evidence.
    plan_verified = base_plan(properties: [
      {
        "id" => "bounded_x",
        "status" => "passed",
        "required_methods" => ["quint"],
        "evidence" => [{ "verified" => true, "status" => "passed", "sha256" => "a" * 64 }]
      }
    ])
    data_verified = V::SpecificationMap.new(
      model: base_model(projection: projection),
      refinement: base_refinement,
      plan: plan_verified,
      quint: quint,
      authorization_ir: neutral_auth_ir
    ).to_h
    assert_equal "verified_with_evidence", data_verified.fetch("invariants").first.fetch("verification_status")
    assert_empty data_verified.dig("verification", "rejected_self_declared_passed")
  end

  # 39.R1 / 39.R4: Budget truncation, out-of-domain updates, unsupported
  # composition, overlapping labels, and unclassified states are all explicit.
  def test_truncation_out_of_domain_unsupported_composition_and_label_issues
    quint = V::QuintModel.parse(<<~QNT, path: "test/fixtures/edge_cases.qnt")
      module edge_cases {
        var x: int
        action init = all { x' = 0 }
        action inc = if (x < 3) { all { x' = x + 1 } }
        action overflow = if (x == 0) { all { x' = 99 } }
        action step = any { inc, overflow, ghost_action }
      }
    QNT
    projection = {
      "state_variables" => ["x"],
      "domains" => { "x" => [0, 1, 2, 3] },
      "labels" => [
        { "id" => "low", "predicate" => "x <= 1" },
        { "id" => "small", "predicate" => "x == 0" }
      ]
    }
    # Full exploration (no truncation): detects out-of-domain, unsupported composition,
    # overlapping labels (x=0 matches low & small), and unclassified states (x=2,3).
    full = V::SpecificationMap.new(
      model: base_model(projection: projection),
      refinement: base_refinement,
      plan: base_plan,
      quint: quint,
      authorization_ir: neutral_auth_ir
    ).to_h.fetch("quint_state_model")
    assert_equal "incomplete", full.fetch("completeness")
    assert_equal false, full.fetch("truncated")
    refute_empty full.fetch("out_of_domain_transitions")
    refute_empty full.fetch("unsupported_actions")
    refute_empty full.fetch("overlapping_labels")
    refute_empty full.fetch("unclassified_states")

    # Tight budget (max_states: 2): explicitly reports truncation.
    truncated = V::SpecificationMap.new(
      model: base_model(projection: projection),
      refinement: base_refinement,
      plan: base_plan,
      quint: quint,
      authorization_ir: neutral_auth_ir,
      max_states: 2
    ).to_h.fetch("quint_state_model")
    assert_equal "truncated", truncated.fetch("completeness")
    assert_equal true, truncated.fetch("truncated")
    assert_includes truncated.fetch("truncation_reason"), "state budget exceeded"
  end

  # Positive end-to-end test on the real rails_example Quint & Authorization IR.
  def test_positive_real_rails_example_quint_and_authorization_ir
    model = JSON.parse(File.read(File.join(ROOT, "rails_formal/assurance/spec_model.json")))
    refinement = JSON.parse(File.read(File.join(ROOT, "rails_example/formal/refinement.json")))
    plan = P.verification_plan(JSON.parse(File.read(File.join(ROOT, "rails_formal/assurance/verification_plan.json"))))
    quint = V::QuintModel.parse(File.read(File.join(ROOT, "rails_example/quint/rails_core.qnt")), path: "rails_example/quint/rails_core.qnt")

    spec_map = V::SpecificationMap.new(
      model: model, refinement: refinement, plan: plan,
      proof_bindings: refinement.fetch("proof_bindings", {}),
      quint: quint, root: ROOT
    )
    data = spec_map.to_h
    qsm = data.fetch("quint_state_model")

    assert_equal ["none"], qsm.fetch("initial_labels")
    assert_operator qsm.fetch("concrete_state_count"), :>=, 5
    qsm.fetch("transitions").each do |edge|
      refute_empty edge.fetch("witnesses")
      assert_kind_of Hash, edge.fetch("from_concrete")
      assert_kind_of Hash, edge.fetch("to_concrete")
      assert_kind_of Hash, edge.fetch("guard_bindings")
      assert_includes %w[may must], edge.fetch("modality")
      assert_equal quint.fetch("sha256"), edge.fetch("source_sha256")
    end

    pm = data.fetch("permission_matrix")
    assert_equal "consistent_on_sampled_domain", pm.fetch("consistency_status")
    assert_empty pm.fetch("mismatches")
    assert_equal "typed_authorization_ir", pm.dig("typed_ir", "kind")
  end
end
