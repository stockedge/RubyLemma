# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/spec_views"
require_relative "../lib/rails_formal/policy_expression_distinguisher"
require_relative "../lib/rails_formal/verification_portfolio"

class SpecViewsTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  V = RailsFormal::SpecViews
  P = RailsFormal::VerificationPortfolio

  def fixture(name)
    JSON.parse(File.read(File.join(ROOT, "test/fixtures/spec_views", name)))
  end

  def reviewer_keys
    fixture("reviewer_keys.json")
  end

  def now = Time.iso8601("2026-12-11T00:00:00Z")

  def signed_approval(entry, reason: "Reviewed against the requirement.", key: reviewer_keys.fetch("alice (requirements owner)").fetch("key"),
                      reviewer: "alice (requirements owner)", version: entry["version"], formal: nil, natural: nil,
                      issued_at: "2026-12-09T00:00:00Z", expires_at: "2030-01-01T00:00:00Z", **extra)
    record = {
      "status" => "approved", "kind" => "normative_spec", "approval_id" => extra.delete("approval_id") || "appr-test",
      "reviewer" => reviewer, "requirement_id" => entry["id"], "requirement_version" => version,
      "formal_sha256" => formal || V::SpecificationRegistry.formal_hash(entry),
      "natural_language_sha256" => natural || V::SpecificationRegistry.natural_language_hash(entry),
      "reason" => reason, "issued_at" => issued_at, "expires_at" => expires_at, "revoked" => false
    }.merge(extra)
    RailsFormal::TrustedApproval.sign(record, key: key)
  end

  def map(quint: nil)
    model = JSON.parse(File.read(File.join(ROOT, "rails_formal/assurance/spec_model.json")))
    refinement = JSON.parse(File.read(File.join(ROOT, "rails_example/formal/refinement.json")))
    plan = P.verification_plan(JSON.parse(File.read(File.join(ROOT, "rails_formal/assurance/verification_plan.json"))))
    V::SpecificationMap.new(model: model, refinement: refinement, plan: plan,
                            proof_bindings: refinement.fetch("proof_bindings", {}), quint: quint, root: ROOT)
  end

  def test_spec_map_has_permission_rows_and_mermaid
    data = map.to_h
    assert_equal "leave_approval", data.fetch("workflow")
    assert_operator data.fetch("permission_matrix").fetch("rows").length, :>=, 5
    admin = data.fetch("permission_matrix").fetch("rows").find { |row| row.fetch("actor") == "admin" }
    assert_equal true, admin.fetch("actions").fetch("Approve")
    assert_equal "actor.employee_id != owner.employee_id and supervises(actor.role, owner.role)",
                 admin.dig("conditions", "Approve")
    member = data.fetch("permission_matrix").fetch("rows").find { |row| row.fetch("actor") == "member same dept" }
    assert_equal false, member.fetch("actions").fetch("Approve")
    assert data.fetch("permission_matrix").fetch("conditional")
    assert_equal "generated_ir_execution", data.dig("permission_matrix", "basis", "kind")
    markdown = map.to_markdown
    assert_includes markdown, "```mermaid"
    assert_includes markdown, "stateDiagram-v2"
    assert_includes markdown, "within_balance"
    assert_includes markdown, "Basis and assurance scope"
  end

  # RF39.W1: one map view exposes business terms (concepts), permission
  # matrix, state transitions, and rule -> source/test/proof links derived from
  # the actual model, Quint source, and verification-plan evidence.
  def test_spec_map_generates_rule_links_to_source_tests_and_proofs
    quint_path = File.join(ROOT, "rails_example/quint/rails_core.qnt")
    quint = V::QuintModel.parse(File.read(quint_path), path: quint_path)
    data = map(quint: quint).to_h
    refute_empty data.fetch("concepts")
    refute_empty data.fetch("permission_matrix").fetch("rows")
    refute_empty data.fetch("transitions")

    within = data.fetch("rule_links").find { |rule| rule["id"] == "within_balance" }
    refute_nil within
    assert_equal "invariant", within.fetch("kind")
    assert_equal "used <= total", within.fetch("expression")
    assert_equal false, within.fetch("verified")
    assert_equal "unverified_requirement", within.fetch("verification_status")
    quint_link = within.fetch("source_links").find { |link| link["role"] == "quint_source" }
    refute_nil quint_link
    assert_equal "rails_example/quint/rails_core.qnt", quint_link.fetch("path")
    assert_equal Digest::SHA256.hexdigest(File.read(quint_path)), quint_link.fetch("sha256")
    assert_equal true, quint_link.fetch("digest_matches_declared")

    balance = data.fetch("rule_links").find { |rule| rule["id"] == "leave_balance_preservation" }
    refute_nil balance
    assert_equal "property", balance.fetch("kind")
    assert_equal false, balance.fetch("verified")
    test_link = balance.fetch("test_links").find do |link|
      link["path"] == "test/fixtures/pbt/generated_leave_balance_test.rb"
    end
    refute_nil test_link
    assert_equal true, test_link.fetch("exists")
    assert_equal Digest::SHA256.file(File.join(ROOT, test_link.fetch("path"))).hexdigest,
                 test_link.fetch("sha256")
    assert_equal "passed", test_link.fetch("declared_result")
    assert_equal "linked_file_digest", test_link.fetch("verification_status")
    proof_link = balance.fetch("proof_links").find { |link| link["path"] == "Rails/LeaveApprovalRefinement.lean" }
    refute_nil proof_link
    assert_equal "theorem", proof_link.fetch("method")
    assert_equal true, proof_link.fetch("exists")

    markdown = map(quint: quint).to_markdown
    assert_includes markdown, "## Concepts"
    assert_includes markdown, "## Permission matrix"
    assert_includes markdown, "## State transitions"
    assert_includes markdown, "## Rule links: source, tests, and proofs"
    assert_includes markdown, "leave_balance_preservation"
    assert_includes markdown, "declared result=passed (not verified)"
  end

  def test_rule_links_report_missing_files_and_require_bound_evidence_for_verified
    model = {
      "schema_version" => 1,
      "workflow" => "neutral",
      "source" => "test/fixtures/missing_source.json",
      "concepts" => [],
      "states" => ["s"],
      "transitions" => [],
      "invariants" => [],
      "boundaries" => ["Neutral boundary"]
    }
    refinement = { "abstract_state" => {}, "observations" => [], "effect_contract" => {}, "operations" => {} }
    property = {
      "id" => "rule_x", "description" => "Neutral rule", "status" => "passed",
      "required_methods" => ["theorem"],
      "method_evidence" => {
        "theorem" => { "path" => "Rails/MissingTheorem.lean", "command" => "lean missing", "result" => "passed" },
        "normal_test" => { "path" => "test/missing_test.rb", "command" => "ruby missing", "result" => "passed" }
      }
    }
    plan = { "properties" => [property], "declared_gaps" => [], "gaps" => [] }
    view = V::SpecificationMap.new(model: model, refinement: refinement, plan: plan, root: ROOT)
    data = view.to_h
    rule = data.fetch("rule_links").first
    assert_equal "unverified_self_declared_plan", rule.fetch("verification_status")
    assert_equal false, rule.fetch("verified")
    assert_equal "passed", rule.fetch("declared_status")
    source = rule.fetch("source_links").first
    assert_equal "test/fixtures/missing_source.json", source.fetch("path")
    assert_equal false, source.fetch("exists")
    assert_nil source.fetch("sha256")
    test_link = rule.fetch("test_links").first
    assert_equal false, test_link.fetch("exists")
    assert_equal "missing_file_unverified", test_link.fetch("verification_status")
    proof_link = rule.fetch("proof_links").first
    assert_equal false, proof_link.fetch("exists")
    assert_includes view.to_markdown, "missing/unverified"
    assert_includes view.to_markdown, "not verified"

    property["evidence"] = [{ "verified" => true, "status" => "passed", "sha256" => "a" * 64 }]
    verified = V::SpecificationMap.new(model: model, refinement: refinement, plan: plan, root: ROOT).to_h
    verified_rule = verified.fetch("rule_links").first
    assert_equal true, verified_rule.fetch("verified")
    assert_equal "verified_with_evidence", verified_rule.fetch("verification_status")
  end

  def test_cli_map_emits_rule_links_json_and_markdown
    Dir.mktmpdir do |directory|
      json_path = File.join(directory, "map.json")
      markdown_path = File.join(directory, "map.md")
      _stdout, stderr, code = run_tool(
        "tools/spec_views.rb", "map", "--quint", "rails_example/quint/rails_core.qnt",
        "--output", json_path, "--markdown", markdown_path
      )
      assert_equal 0, code, stderr
      data = JSON.parse(File.read(json_path))
      refute_empty data.fetch("rule_links")
      assert(data.fetch("rule_links").all? { |rule| rule.key?("source_links") && rule.key?("test_links") && rule.key?("proof_links") })
      assert_includes File.read(markdown_path), "## Rule links: source, tests, and proofs"
    end
  end

  def test_spec_map_marks_unverified_requirements_and_derives_quint_branches
    quint = V::QuintModel.parse(File.read(File.join(ROOT, "rails_example/quint/rails_core.qnt")), path: "rails_example/quint/rails_core.qnt")
    assert_equal "parsed", quint.fetch("parse_status"), quint.fetch("errors").inspect
    assert_equal %w[used approvedCount created transactionOpen lastStatus], quint.fetch("variables").map { |row| row.fetch("name") }
    assert_equal %w[init create approve deny step], quint.fetch("actions").map { |row| row.fetch("id") }
    assert_equal %w[within_balance approvals_match_usage transactions_closed approved_has_request_row], quint.fetch("invariants").map { |row| row.fetch("id") }

    data = map(quint: quint).to_h
    create = data.fetch("transitions").find { |row| row["operation"] == "create" }
    assert_equal "quint_state_projection", create.fetch("basis")
    assert(data.fetch("quint_state_model").fetch("transitions").any? { |branch| branch["guard"].include?("requestDays") })
    assert_equal "quint_init_action", data.dig("quint_state_model", "initial_source")
    assert_equal "none", data.dig("quint_state_model", "initial")
    within = data.fetch("invariants").find { |row| row["id"] == "within_balance" }
    assert_equal "used <= total", within.fetch("quint_expression")
    assert_equal "quint_invariant", within.fetch("basis")
    refute_empty data.dig("verification", "unverified_requirements")
    assert_equal "parsed", data.dig("quint", "parse_status")
    assert_equal "quint_state_projection", data.dig("quint_derived", "state_labels")
    assert_equal false, data.dig("quint_derived", "state_labels_declared_by_quint")
    assert_operator data.dig("quint_derived", "branch_count"), :>=, 5
  end

  def test_spec_map_fails_closed_on_unparsable_quint
    quint = V::QuintModel.parse("module broken { action x = if (true) { all { y' = 1 }")
    assert_equal "parse_error", quint.fetch("parse_status")
    assert_raises(V::InvalidModel) { map(quint: quint).to_h }
  end

  def test_registry_requires_approved_normative_and_rejects_auto_approval
    input = fixture("registry.json")
    report = V::SpecificationRegistry.new(descriptive: input.fetch("descriptive"), normative: input.fetch("normative"),
                                          domains: input.fetch("domains"), reviewer_keys: reviewer_keys, now: now).report
    assert_equal "approved", report.fetch("status"), report.fetch("problems").inspect
    assert_empty report.fetch("approval_required")

    assert_raises(ArgumentError) do
      V::SpecificationRegistry.approve(input.fetch("normative").first, approver: "auto", rationale: "looks fine")
    end
    assert_raises(ArgumentError) do
      V::SpecificationRegistry.approve(input.fetch("normative").first, approver: "fake-reviewer", rationale: "looks fine")
    end
    entry = input.fetch("normative").first
    bug_approval = signed_approval(entry, reason: "auto-weaken to match implementation bug")
    assert_raises(ArgumentError) do
      V::SpecificationRegistry.approve(entry, approval: bug_approval, rationale: "auto-weaken to match implementation bug",
                                       reviewer_keys: reviewer_keys, now: now)
    end
  end

  def test_registry_detects_stale_approval_and_implementation_mismatch
    input = fixture("registry.json")
    input["normative"].first["formal"]["expression"] = "used < total"
    input["descriptive"].first["formal"]["expression"] = "used <= total"
    report = V::SpecificationRegistry.new(descriptive: input.fetch("descriptive"), normative: input.fetch("normative"),
                                          domains: input.fetch("domains"), reviewer_keys: reviewer_keys, now: now).report
    assert_equal "invalid", report.fetch("status")
    assert_includes report.fetch("problems").join(" "), "stale"
    assert_includes report.fetch("problems").join(" "), "differs from the approved normative requirement"
  end

  def test_registry_uses_real_smt_to_catch_a_difference_outside_the_finite_domain
    z3 = ENV["Z3_BIN"] || "z3"
    skip "z3 is not installed" unless system(z3, "--version", out: File::NULL, err: File::NULL)

    source = fixture("registry.json")
    source.fetch("descriptive").first.fetch("formal")["expression"] = "used < total"
    report = V::SpecificationRegistry.new(
      descriptive: source.fetch("descriptive"), normative: source.fetch("normative"),
      domains: { "within_balance" => { "used" => [0], "total" => [1] } }, smt: true,
      reviewer_keys: reviewer_keys, now: now
    ).report
    comparison = report.fetch("comparisons").first
    assert_equal "no_observed_difference", comparison.fetch("semantic_status")
    assert_equal "differences_found", comparison.fetch("status")
    assert_equal "distinguishable", comparison.dig("smt", "status")
    assert_equal true, comparison.dig("smt", "witness").fetch("used") == 1
    assert_equal "needs_review", report.fetch("status")
    assert(report.fetch("problems").any? { _1.include?("SMT found a difference") })
  end

  def test_registry_rejects_automatic_weakening_to_match_implementation
    previous = fixture("registry.json").fetch("normative")
    weakened = fixture("registry_weakened.json")
    report = V::SpecificationRegistry.new(descriptive: weakened.fetch("descriptive"), normative: weakened.fetch("normative"),
                                          domains: weakened.fetch("domains"), previous_normative: previous).report
    assert_equal "invalid", report.fetch("status")
    check = report.fetch("weakening_checks").find { |row| row["id"] == "within_balance" }
    assert_equal "rejected_auto_weakening", check.fetch("status")
    assert_equal({ "used" => 2, "total" => 1 }, check.fetch("witnesses").first.fetch("environment"))
    assert_includes report.fetch("problems").join(" "), "rejected automatic weakening"
  end

  def test_registry_requires_natural_language_to_formal_correspondence
    input = fixture("registry.json")
    input["normative"].first["correspondence"] = []
    report = V::SpecificationRegistry.new(descriptive: input.fetch("descriptive"), normative: input.fetch("normative"),
                                          domains: input.fetch("domains"), reviewer_keys: reviewer_keys, now: now).report
    assert_equal "needs_review", report.fetch("status")
    assert_includes report.fetch("problems").join(" "), "correspondence"
  end

  def test_graph_detects_a_cycle_and_stale_evidence
    root = Dir.mktmpdir
    File.write(File.join(root, "a.txt"), "a")
    resolution = {
      "issues" => {
        "1" => { "status" => "open", "criteria" => ["not_run"],
                 "evidence" => [{ "kind" => "document", "path" => "a.txt", "sha256" => "0" * 64,
                                  "boundary" => "fixture" }] }
      }
    }
    catalog = { "issues" => [{ "number" => 1, "title" => "one", "dependencies" => ["#2"] },
                             { "number" => 2, "title" => "two", "dependencies" => ["#1"] }] }
    resolution["issues"]["2"] = resolution["issues"]["1"].merge("status" => "open")
    graph = V::EvidenceGraph.new(root: root, resolution: resolution, catalog: catalog).to_h
    assert_equal "invalid", graph.fetch("status")
    refute_empty graph.fetch("cycles")
    refute_empty graph.fetch("stale_evidence")
  ensure
    FileUtils.remove_entry(root) if root && File.exist?(root)
  end

  def signed_provenance_fixture
    key = "provenance-review-board-secret-key-2026"
    reviewer_keys = {
      "requirements-review-board" => {
        "key" => key,
        "key_id" => "board-key-1",
        "authority" => ["approve_spec"],
        "scope" => ["*"],
        "active" => true
      }
    }
    now = Time.utc(2026, 12, 14, 0, 0, 0)
    provenance = fixture("provenance.json")
    %w[requirements specs].each do |sec|
      provenance.fetch(sec).each do |entry|
        next unless entry["approved"] == true

        record = RailsFormal::TrustedApproval.sign(
          {
            "approval_id" => "appr-#{sec}-#{entry['id']}",
            "kind" => RailsFormal::TrustedApproval::APPROVAL_KIND,
            "reviewer" => "requirements-review-board",
            "requirement_id" => entry["id"],
            "version" => entry["version"],
            "sha256" => entry["sha256"],
            "reason" => "verified review board approval for #{entry['id']}",
            "scope" => entry["id"],
            "issued_at" => (now - 3600).iso8601,
            "expires_at" => (now + 86_400).iso8601
          },
          key: key
        )
        entry["approval_record"] = record
      end
    end
    [provenance, reviewer_keys, now]
  end

  def test_provenance_graph_is_bidirectional_and_valid_with_complete_hashes
    provenance, reviewer_keys, now = signed_provenance_fixture
    graph_obj = V::ProvenanceGraph.new(root: ROOT, provenance: provenance, reviewer_keys: reviewer_keys, now: now)
    graph = graph_obj.to_h
    assert_equal "valid", graph.fetch("status"), graph.fetch("stale_links").inspect
    trace = graph_obj.trace("requirement:R1")
    assert_equal "requirement:R1", trace.dig("node", "id")
    assert_includes trace.fetch("upstream"), "proof:P1"
    assert_includes trace.fetch("upstream"), "counterexample:X1"
    assert_includes trace.fetch("upstream"), "code:C1"
    assert_includes graph.fetch("approved_intent"), "requirement:R1"
    assert_empty graph.fetch("inferred_hypotheses")
    assert_equal ["annual total is nonnegative", "Lean fixture only; not imported into the project proof audit"],
                 graph.fetch("assumptions").map { |row| row.fetch("assumption") }.uniq
    assert_equal graph.fetch("forward_edges").map { |e| e.fetch("edge_id") },
                 graph.fetch("backward_edges").map { |e| e.fetch("edge_id") }
  end

  def test_provenance_graph_detects_drift_cycles_and_unresolved_contradictions
    provenance, reviewer_keys, now = signed_provenance_fixture
    provenance["code"].first["sha256"] = "0" * 64
    provenance["requirements"] << { "id" => "R2", "statement" => "inferred", "intent_kind" => "inferred",
                                    "dependencies" => ["R1"], "approved" => false }
    provenance["requirements"].first["dependencies"] = ["R2"]
    provenance["contradictions"] = [{ "between" => %w[spec:S1 counterexample:X1], "status" => "unresolved",
                                      "description" => "open counterexample contradicts the proof" }]
    graph = V::ProvenanceGraph.new(root: ROOT, provenance: provenance, reviewer_keys: reviewer_keys, now: now).to_h
    assert_equal "invalid", graph.fetch("status")
    assert_includes graph.fetch("drift"), "code:C1"
    refute_empty graph.fetch("cycles")
    refute_empty graph.fetch("unresolved_contradictions")
    assert_includes graph.fetch("inferred_hypotheses"), "requirement:R2"
  end

  def test_provenance_graph_does_not_treat_missing_hash_as_verified
    provenance, reviewer_keys, now = signed_provenance_fixture
    provenance["tests"].first.delete("sha256")
    graph = V::ProvenanceGraph.new(root: ROOT, provenance: provenance, reviewer_keys: reviewer_keys, now: now).to_h
    assert_equal "needs_review", graph.fetch("status")
    assert_equal "unverified", graph.fetch("nodes").find { |node| node["id"] == "test:T1" }.fetch("status")
  end

  def test_simulator_steps_and_reports_diffs
    trace = fixture("trace.json")
    simulator = V::Simulator.new(trace, counterexample: { "actions" => [] })
    report = simulator.run_script(%w[state step diff counterexample help quit])
    assert_equal 1, report.fetch("position")
    assert_equal 0, report.fetch("log").find { |entry| entry["command"] == "state" }.dig("state", "lastStatus")
    assert_equal 201, report.fetch("log").find { |entry| entry["command"] == "step" }.dig("state", "lastStatus")
    changes = report.fetch("log").find { |entry| entry["command"] == "diff" }.fetch("changes")
    assert changes.any? { |change| change.fetch("field") == "lastStatus" }
    assert report.fetch("log").any? { |entry| entry["command"] == "counterexample" }
  end

  def test_simulator_exposes_enabled_actions_and_applies_guarded_updates
    simulator = V::Simulator.new(model: fixture("simulator_model.json"), scope: { "gaps" => ["fixture gap"] })
    report = simulator.run_script(["enabled", "do enqueue", "enabled", "do start", "enabled", "do fail", "state", "diff", "set retries 3", "enabled", "scope"])
    enabled = report.fetch("log").find { |entry| entry["command"] == "enabled" }.fetch("enabled")
    assert_equal ["enqueue"], enabled.map { |row| row.fetch("action") }
    after_override = report.fetch("log").select { |entry| entry["command"] == "enabled" }.last.fetch("enabled")
    assert_includes after_override.map { |row| row.fetch("action") }, "give_up"
    state = report.fetch("log").reverse.find { |entry| entry["command"] == "state" }.fetch("state")
    assert_equal "queued", state.dig("values", "status")
    assert_equal 1, state.dig("values", "retries")
    diff = report.fetch("log").find { |entry| entry["command"] == "diff" }.fetch("changes")
    assert(diff.any? { |change| change["field"] == "retries" })
    assert_includes report.dig("scope", "gaps").join(" "), "fixture gap"
    assert_equal "declared_transition_model", report.dig("scope", "mode")
  end

  def test_simulator_rejects_forged_live_replay_and_labels_recorded_fixtures
    trace = fixture("trace.json")
    forged = {
      "schema_version" => 1, "kind" => "rails_formal_live_rails_replay",
      "provenance" => "live_rails_sqlite", "evidence_kind" => "live_execution",
      "trace_sha256" => "a" * 64, "status" => "passed",
      "steps" => [{ "operation" => "create_request", "status" => 201 }]
    }
    simulator = V::Simulator.new(trace: trace, live_replay: forged)
    report = simulator.run_script(%w[replay scope])
    replay = report.fetch("log").find { |entry| entry["command"] == "replay" }.fetch("replay")
    assert_equal "rejected", replay.fetch("status")
    assert_equal false, replay.fetch("live")
    assert_equal false, replay.fetch("verified")
    refute_equal "ok", report.fetch("status")
    assert_equal "recorded_trace_replay", report.dig("scope", "mode")
    assert_equal false, report.dig("scope", "live_replay")
    assert_equal "rejected", report.dig("scope", "replay_status")
    assert_includes report.dig("scope", "gaps").join(" "), "rejected"

    recorded = V::Simulator.new(trace: trace, counterexample: fixture("async_counterexample.json"))
    recorded_report = recorded.run_script(%w[replay scope])
    recorded_replay = recorded_report.fetch("log").find { |entry| entry["command"] == "replay" }.fetch("replay")
    assert_equal "recorded_fixture", recorded_replay.fetch("evidence_kind")
    assert_equal false, recorded_replay.fetch("live")
    assert_equal "recorded_fixture", recorded_report.fetch("replay").fetch("evidence_kind")
    assert_equal "recorded_trace_replay", recorded_report.dig("scope", "mode")
    assert_equal false, recorded_report.dig("scope", "live_replay")

    rejected_provenance = V::Simulator.new(
      trace: trace, live_replay: { "provenance" => "fixture", "evidence_kind" => "live_execution" }
    )
    provenance_report = rejected_provenance.run_script(%w[replay])
    assert_equal "rejected", provenance_report.dig("replay", "status")
    assert_equal false, provenance_report.dig("replay", "live")
  end

  def test_simulator_explains_minimal_counterexample_and_replay
    simulator = V::Simulator.new(trace: fixture("trace.json"), counterexample: fixture("async_counterexample.json"))
    report = simulator.run_script(%w[explain replay])
    explanation = report.fetch("log").find { |entry| entry["command"] == "explain" }.fetch("explanation")
    assert_equal "job_completes", explanation.fetch("property")
    assert_equal 1, explanation.fetch("minimal_state_count")
    assert_equal "queued", explanation.fetch("changed_business_attributes").find { |row| row["field"] == "status" }.fetch("after")
    replay = report.fetch("log").find { |entry| entry["command"] == "replay" }.fetch("replay")
    assert_equal "reproduced", replay.fetch("status")
    assert_equal 503, replay.dig("rails_result", "http_status")
  end

  def test_quint_projection_builds_a_simulator_model_from_real_quint_actions
    quint = V::QuintModel.parse(File.read(File.join(ROOT, "rails_example/quint/rails_core.qnt")), path: "rails_example/quint/rails_core.qnt")
    model = map(quint: quint).quint_simulator_model
    refute_nil model
    simulator = V::Simulator.new(model: model)
    report = simulator.run_script(%w[enabled do\ create state scope])
    enabled = report.fetch("log").first.fetch("enabled").map { |row| row.fetch("action") }
    assert_includes enabled, "create"
    assert_includes enabled, "approve"
    state = report.fetch("log").find { |entry| entry["command"] == "state" }.fetch("state")
    assert_equal "pending", state.fetch("id")
    assert_equal true, state.dig("values", "created")
  end

  def test_comprehension_gate_requires_a_controlled_complete_study
    study = fixture("comprehension_study.json")
    report = V::ComprehensionGate.new(study).evaluate
    assert_equal "ready_for_analysis", report.fetch("status"), report.fetch("problems").inspect
    assert_empty report.fetch("problems")
    assert report.dig("metrics", "spec_view", "comprehension_accuracy") > report.dig("metrics", "code_only", "comprehension_accuracy")
    assert report.dig("metrics", "spec_view", "change_impact_prediction_accuracy") >= 0.9
    assert report.dig("comparison", "deltas", "median_incident_diagnosis_seconds").negative?
    assert report.fetch("negative_effects").any?

    study["groups"]["spec_view"]["participants"] = 2
    study["protocol"]["randomized_order"] = false
    blocked = V::ComprehensionGate.new(study).evaluate
    assert_equal "insufficient_evidence", blocked.fetch("status")
    assert_includes blocked.fetch("problems").join(" "), "participants"
    assert_includes blocked.fetch("problems").join(" "), "randomize"
  end

  def test_comprehension_gate_rejects_checkbox_review_and_proof_count_proxies
    study = fixture("comprehension_study.json")
    study["protocol"]["review_procedure"]["checkbox_only"] = true
    study["tasks"].first["proof_count"] = 42
    report = V::ComprehensionGate.new(study).evaluate
    assert_equal "insufficient_evidence", report.fetch("status")
    assert_includes report.fetch("problems").join(" "), "checklist"
    assert_includes report.fetch("problems").join(" "), "proxy"
    refute_includes report.fetch("metric_definitions").keys.join(" "), "proof_count"
  end

  def test_comprehension_gate_requires_negative_effects_and_limitations
    study = fixture("comprehension_study.json")
    study.delete("negative_effects")
    study.delete("limitations")
    report = V::ComprehensionGate.new(study).evaluate
    assert_equal "insufficient_evidence", report.fetch("status")
    assert_includes report.fetch("problems").join(" "), "negative_effects"
    assert_includes report.fetch("problems").join(" "), "limitations"
  end

  def run_tool(*argv)
    stdout, stderr, status = Open3.capture3(RbConfig.ruby, *argv, chdir: ROOT)
    [stdout, stderr, status.exitstatus]
  end

  def test_cli_simulate_rejects_a_forged_live_replay_without_success_exit
    forged = {
      "schema_version" => 1, "kind" => "rails_formal_live_rails_replay",
      "provenance" => "live_rails_sqlite", "evidence_kind" => "live_execution",
      "trace_sha256" => "b" * 64, "steps" => [{ "operation" => "create_request" }]
    }
    Dir.mktmpdir do |directory|
      path = File.join(directory, "live.json")
      File.write(path, JSON.generate(forged))
      stdout, stderr, code = run_tool(
        "tools/spec_views.rb", "simulate", "--trace", "test/fixtures/spec_views/trace.json",
        "--live-replay", path, "--script", "replay,scope"
      )
      assert_equal 3, code, stderr
      report = JSON.parse(stdout)
      assert_equal "recorded_trace_replay", report.dig("scope", "mode")
      assert_equal "rejected", report.dig("replay", "status")
      assert_equal false, report.dig("replay", "live")
      refute_equal "ok", report.fetch("status")
    end
  end

  def test_cli_hoare_and_quint_are_fail_closed
    stdout, stderr, code = run_tool("tools/spec_views.rb", "quint", "--input", "rails_example/quint/rails_core.qnt")
    assert_equal 0, code, stderr
    assert_equal "parsed", JSON.parse(stdout).fetch("parse_status")

    stdout, stderr, code = run_tool("tools/spec_views.rb", "hoare", "--model", "test/fixtures/spec_views/hoare_leave.json")
    assert_equal 0, code, stderr
    assert_equal "passed", JSON.parse(stdout).fetch("status")

    malformed = File.join(Dir.mktmpdir, "bad.json")
    File.write(malformed, JSON.generate({ "variables" => { "x" => "int" }, "domains" => { "x" => [0] }, "initial" => [{}], "operations" => [] }))
    _stdout, _stderr, code = run_tool("tools/spec_views.rb", "hoare", "--model", malformed)
    assert_equal 1, code
  ensure
    FileUtils.remove_entry(File.dirname(malformed)) if malformed && File.exist?(malformed)
  end

  def test_registry_rejects_a_fake_reviewer_and_unauthenticated_approval
    input = fixture("registry.json")
    assert_raises(ArgumentError) do
      V::SpecificationRegistry.approve(input.fetch("normative").first, approver: "fake-reviewer", rationale: "looks fine")
    end

    report = V::SpecificationRegistry.new(
      descriptive: input.fetch("descriptive"), normative: input.fetch("normative"),
      domains: input.fetch("domains"), reviewer_keys: {}, now: now
    ).report
    refute_equal "approved", report.fetch("status")
    assert(report.fetch("problems").any? { _1.include?("no trusted key") })

    auto_key = "neutral-test-auto-key-0001"
    auto_keys = { "auto" => { "key" => auto_key, "authority" => ["normative_requirement_approval"],
                              "scope" => ["within_balance"], "active" => true } }
    auto_approval = signed_approval(input.fetch("normative").first, reviewer: "auto", key: auto_key)
    assert_raises(ArgumentError) do
      V::SpecificationRegistry.approve(input.fetch("normative").first, approval: auto_approval,
                                       reviewer_keys: auto_keys, now: now)
    end
    auto_report = V::SpecificationRegistry.new(
      descriptive: input.fetch("descriptive"),
      normative: [input.fetch("normative").first.merge("approval" => auto_approval)],
      domains: input.fetch("domains"), reviewer_keys: auto_keys, now: now
    ).report
    assert_equal "invalid", auto_report.fetch("status")
  end

  def test_registry_rejects_an_authenticated_reviewer_without_authority_or_scope
    input = fixture("registry.json")
    entry = input.fetch("normative").first
    key = "neutral-test-reviewer-key-0002"
    approval = signed_approval(entry, key: key, reviewer: "mallory", authority: [], scope: ["another_requirement"])
    keys = { "mallory" => { "key" => key, "authority" => [], "scope" => ["another_requirement"], "active" => true } }

    assert_raises(RailsFormal::TrustedApproval::Invalid) do
      V::SpecificationRegistry.approve(entry, approval: approval, reviewer_keys: keys, now: now)
    end

    report = V::SpecificationRegistry.new(
      descriptive: input.fetch("descriptive"), normative: [entry.merge("approval" => approval)],
      domains: input.fetch("domains"), reviewer_keys: keys, now: now
    ).report
    assert_equal "invalid", report.fetch("status")
  end

  def test_registry_rejects_revoked_expired_foreign_version_and_changed_approvals
    input = fixture("registry.json")
    entry = input.fetch("normative").first

    revoked = signed_approval(entry, revoked: true)
    revoked_report = V::SpecificationRegistry.new(
      descriptive: input.fetch("descriptive"), normative: [entry.merge("approval" => revoked)],
      domains: input.fetch("domains"), reviewer_keys: reviewer_keys, now: now
    ).report
    assert_equal "invalid", revoked_report.fetch("status")
    assert(revoked_report.fetch("problems").any? { _1.include?("revoked") })

    revoked_by_id = V::SpecificationRegistry.new(
      descriptive: input.fetch("descriptive"), normative: input.fetch("normative"),
      domains: input.fetch("domains"), reviewer_keys: reviewer_keys, now: now,
      revoked_approval_ids: ["appr-within-balance-2.0.0"]
    ).report
    assert_equal "invalid", revoked_by_id.fetch("status")
    assert(revoked_by_id.fetch("problems").any? { _1.include?("revoked") })

    expired = signed_approval(entry, expires_at: "2026-12-10T00:00:00Z")
    expired_report = V::SpecificationRegistry.new(
      descriptive: input.fetch("descriptive"), normative: [entry.merge("approval" => expired)],
      domains: input.fetch("domains"), reviewer_keys: reviewer_keys, now: now
    ).report
    assert_equal "invalid", expired_report.fetch("status")

    foreign = signed_approval(entry, version: "1.0.0")
    foreign_report = V::SpecificationRegistry.new(
      descriptive: input.fetch("descriptive"), normative: [entry.merge("approval" => foreign)],
      domains: input.fetch("domains"), reviewer_keys: reviewer_keys, now: now
    ).report
    assert_equal "invalid", foreign_report.fetch("status")

    changed_formal = JSON.parse(JSON.generate(entry))
    changed_formal["formal"]["expression"] = "used < total"
    changed_report = V::SpecificationRegistry.new(
      descriptive: input.fetch("descriptive"), normative: [changed_formal],
      domains: input.fetch("domains"), reviewer_keys: reviewer_keys, now: now
    ).report
    assert_equal "invalid", changed_report.fetch("status")
    assert(changed_report.fetch("problems").any? { _1.include?("stale") })

    changed_natural = JSON.parse(JSON.generate(entry))
    changed_natural["natural_language"] = "A different, weaker requirement."
    natural_report = V::SpecificationRegistry.new(
      descriptive: input.fetch("descriptive"), normative: [changed_natural],
      domains: input.fetch("domains"), reviewer_keys: reviewer_keys, now: now
    ).report
    assert_equal "invalid", natural_report.fetch("status")
  end

  def test_registry_does_not_approve_a_finite_only_or_empty_domain_comparison
    input = fixture("registry.json")
    finite_only = V::SpecificationRegistry.new(
      descriptive: input.fetch("descriptive"), normative: input.fetch("normative"),
      domains: input.fetch("domains"), smt: false, reviewer_keys: reviewer_keys, now: now
    ).report
    refute_equal "approved", finite_only.fetch("status")
    assert(finite_only.fetch("problems").any? { _1.include?("symbolic SMT") })

    empty = V::SpecificationRegistry.new(
      descriptive: input.fetch("descriptive"), normative: input.fetch("normative"),
      domains: { "within_balance" => { "used" => [], "total" => [1] } }, reviewer_keys: reviewer_keys, now: now
    ).report
    refute_equal "approved", empty.fetch("status")
    assert_equal "incomplete", empty.dig("comparisons", 0, "status")
  end

  def test_registry_positive_case_records_authenticated_approval_and_real_smt
    input = fixture("registry.json")
    report = V::SpecificationRegistry.new(
      descriptive: input.fetch("descriptive"), normative: input.fetch("normative"),
      domains: input.fetch("domains"), reviewer_keys: reviewer_keys, now: now
    ).report
    assert_equal "approved", report.fetch("status"), report.fetch("problems").inspect
    assert_equal true, report.dig("approval_checks", 0, "valid")
    assert_equal "equivalent_over_allowed_domain", report.dig("comparisons", 0, "smt", "status")
    assert_equal "equivalent_with_smt", report.dig("comparisons", 0, "status")
  end

  def test_approve_requires_a_signed_record_and_registry_accepts_the_result
    input = fixture("registry.json")
    entry = input.fetch("normative").first.merge("approval" => nil)
    approval = signed_approval(entry)
    approved = V::SpecificationRegistry.approve(entry, approval: approval, reviewer_keys: reviewer_keys, now: now)
    report = V::SpecificationRegistry.new(
      descriptive: input.fetch("descriptive"), normative: [approved],
      domains: input.fetch("domains"), reviewer_keys: reviewer_keys, now: now
    ).report
    assert_equal "approved", report.fetch("status"), report.fetch("problems").inspect
  end

  def test_registry_distinguishes_unapproved_and_approved_normative_weakening
    input = fixture("registry.json")
    previous = input.fetch("normative")
    current = JSON.parse(JSON.generate(previous.first))
    current["version"] = "2.1.0"
    current["formal"]["expression"] = "used <= total or used == 2"
    current["provenance"] = { "kind" => "human_requirement", "path" => "test/fixtures/spec_views/requirements.md",
                              "sha256" => "635afc023bb0d3c6f721b7acca0477670646a877c7afed3fb942dcbe6809d101" }
    current["approval"] = signed_approval(current)

    unapproved = V::SpecificationRegistry.new(
      descriptive: input.fetch("descriptive"), normative: [current],
      domains: input.fetch("domains"), previous_normative: previous,
      reviewer_keys: reviewer_keys, now: now
    ).report
    assert_equal "invalid", unapproved.fetch("status")
    assert_equal "unapproved_weakening", unapproved.fetch("weakening_checks").first.fetch("status")

    current["approval"] = signed_approval(current, change_request: "REQ-42 approved a deliberate exception")
    approved = V::SpecificationRegistry.new(
      descriptive: input.fetch("descriptive"), normative: [current],
      domains: input.fetch("domains"), previous_normative: previous,
      reviewer_keys: reviewer_keys, now: now
    ).report
    assert_equal "approved_requirement_change", approved.fetch("weakening_checks").first.fetch("status"), approved.fetch("problems").inspect
    assert_equal "needs_review", approved.fetch("status")
    assert(approved.fetch("problems").any? { _1.include?("differs from the approved normative requirement") })
  end

  def test_registry_keeps_solver_unavailable_as_unverified
    input = fixture("registry.json")
    distinguisher = RailsFormal::PolicyExpressionDistinguisher
    original = distinguisher.const_get(:Z3_EXECUTABLE)
    distinguisher.send(:remove_const, :Z3_EXECUTABLE)
    distinguisher.const_set(:Z3_EXECUTABLE, "definitely-not-an-smt-solver")
    report = V::SpecificationRegistry.new(
      descriptive: input.fetch("descriptive"), normative: input.fetch("normative"),
      domains: input.fetch("domains"), smt: true, reviewer_keys: reviewer_keys, now: now
    ).report
    assert_equal "needs_review", report.fetch("status")
    assert(report.fetch("problems").any? { _1.include?("solver is unavailable") })
    assert_equal "solver_unavailable", report.dig("comparisons", 0, "smt", "status")
  ensure
    distinguisher.send(:remove_const, :Z3_EXECUTABLE)
    distinguisher.const_set(:Z3_EXECUTABLE, original)
  end

  def test_cli_registry_exits_nonzero_on_weakening_and_provenance_exits_zero_when_valid
    _stdout, _stderr, code = run_tool("tools/spec_views.rb", "registry",
                                     "--descriptive", "test/fixtures/spec_views/registry.json",
                                     "--normative", "test/fixtures/spec_views/registry.json",
                                     "--reviewer-keys", "test/fixtures/spec_views/reviewer_keys.json",
                                     "--now", "2026-12-11T00:00:00Z")
    assert_equal 0, code

    _stdout, _stderr, code = run_tool("tools/spec_views.rb", "registry",
                                     "--descriptive", "test/fixtures/spec_views/registry_weakened.json",
                                     "--normative", "test/fixtures/spec_views/registry_weakened.json",
                                     "--previous-normative", "test/fixtures/spec_views/registry.json")
    assert_equal 3, code

    _stdout, _stderr, code = run_tool("tools/spec_views.rb", "registry",
                                     "--descriptive", "test/fixtures/spec_views/registry.json",
                                     "--normative", "test/fixtures/spec_views/registry.json",
                                     "--now", "2026-12-11T00:00:00Z")
    assert_equal 3, code

    _stdout, _stderr, code = run_tool("tools/spec_views.rb", "provenance",
                                     "--provenance", "test/fixtures/spec_views/provenance.json")
    assert_equal 0, code
  end
end
