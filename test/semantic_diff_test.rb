# frozen_string_literal: true

require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/semantic_diff"

require_relative "support/rf40_replay_probe"

class SemanticDiffTest < Minitest::Test
  include RailsFormal::ReplayProbe
  D = RailsFormal::SemanticDiff
  H = RailsFormal::HoareObligations
  T = RailsFormal::TemporalModel
  ROOT = File.expand_path("..", __dir__)

  def fixture(name)
    JSON.parse(File.read(File.join(ROOT, "test/fixtures/spec_views", name)))
  end

  def test_expression_diff_finds_allow_and_deny_witnesses
    report = D.expressions(old_source: "x == 1", new_source: "x == 2", domains: { "x" => [1, 2] })
    assert_equal "differences_found", report.fetch("status")
    assert_equal 2, report.fetch("witness_count")
    assert_includes report.fetch("change_counts").keys, "allow_to_deny"
    assert_includes report.fetch("change_counts").keys, "deny_to_allow"
    assert(report.fetch("witnesses").all? { |witness| witness.fetch("environment").key?("x") })
  end

  def test_expression_diff_reports_no_observed_difference_without_claiming_proof
    report = D.expressions(old_source: "x > 0", new_source: "x >= 1", domains: { "x" => [-1, 0, 1, 2] })
    assert_equal "no_observed_difference", report.fetch("status")
    assert_empty report.fetch("witnesses")
    assert_includes report.fetch("limitations").join(" "), "supplied finite domains"
  end

  def test_incomparable_expression_is_not_equivalence
    report = D.expressions(old_source: "x.frobnicate()", new_source: "x == 1", domains: { "x" => [1] })
    assert_equal "incomparable", report.fetch("status")
    assert_equal 0, report.fetch("witness_count")
  end

  def test_expression_evaluation_errors_are_incomplete
    report = D.expressions(old_source: "x > 0", new_source: "x >= 1", domains: { "x" => ["not_int"] })
    assert_equal "incomplete", report.fetch("status")
    assert_equal 1, report.fetch("evaluation_error_count")
    assert_equal "evaluation_error", report.fetch("failure_class")
    assert_equal({ "domain_empty" => false, "both_sides_evaluated" => 0, "one_side_error" => 0,
                   "both_sides_error" => 1, "uninspected" => 0 }, report.fetch("row_evaluation_counts"))
    refute report.fetch("complete")
  end

  def test_expression_single_side_error_is_counted_and_blocks_equivalence
    report = D.expressions(old_source: "x > 0", new_source: "x == \"not_int\"", domains: { "x" => ["not_int", 0] })

    assert_equal "incomparable", report.fetch("status"), report.inspect
    assert_equal "partial_evaluation_error", report.fetch("failure_class")
    assert_equal 1, report.fetch("evaluation_error_count")
    assert_equal({ "domain_empty" => false, "both_sides_evaluated" => 1, "one_side_error" => 1,
                   "both_sides_error" => 0, "uninspected" => 0 }, report.fetch("row_evaluation_counts"))
    assert_equal "evaluation_error", report.fetch("witnesses").first.fetch("change")
    refute report.fetch("complete")
  end

  def test_expression_numeric_set_and_type_mismatch_differences_are_typed
    numeric = D.expressions(old_source: "x", new_source: "1", domains: { "x" => [2] })
    assert_equal "differences_found", numeric.fetch("status")
    assert_equal 1, numeric.dig("change_counts", "value_changed")

    set = D.expressions(old_source: "x", new_source: "Set(1, 2)", domains: { "x" => [Set.new([1])] })
    assert_equal "differences_found", set.fetch("status")
    assert_equal 1, set.dig("change_counts", "set_changed")

    mismatch = D.expressions(old_source: "x == 1", new_source: "x", domains: { "x" => [1] })
    assert_equal "incomparable", mismatch.fetch("status")
    assert_equal 1, mismatch.dig("change_counts", "type_mismatch")
    refute mismatch.fetch("complete")
  end

  def test_empty_expression_domain_is_incomplete
    report = D.expressions(old_source: "x > 0", new_source: "x >= 1", domains: { "x" => [] })
    assert_equal "incomplete", report.fetch("status")
  end

  def test_identical_model_with_transitions_is_unchanged
    model = {
      "states" => %w[none pending],
      "transitions" => [{ "from" => "none", "to" => "pending", "operation" => "create" }],
      "invariants" => [{ "id" => "i1", "description" => "same" }]
    }
    report = D.models(model, model)
    assert_equal "no_structural_change", report.fetch("status")
  end

  def test_state_only_change_is_structural
    old_model = { "states" => %w[none], "transitions" => [], "invariants" => [] }
    new_model = { "states" => %w[none pending], "transitions" => [], "invariants" => [] }
    report = D.models(old_model, new_model)
    assert_equal "structure_changed", report.fetch("status")
    assert_equal ["pending"], report.dig("states", "added")
  end

  def test_transition_only_change_is_structural
    old_model = { "states" => %w[pending approved rejected],
                  "transitions" => [{ "id" => "approve", "from" => "pending", "to" => "approved" }],
                  "invariants" => [{ "id" => "valid_state", "description" => "state is declared" }] }
    new_model = { "states" => %w[pending approved rejected],
                  "transitions" => [{ "id" => "approve", "from" => "pending", "to" => "rejected" }],
                  "invariants" => [{ "id" => "valid_state", "description" => "state is declared" }] }

    report = D.models(old_model, new_model)

    assert_equal "structure_changed", report.fetch("status"), report.inspect
    assert_equal true, report.dig("scope", "structural_change")
    assert_equal 1, report.dig("transitions", "added").length
    assert_equal 1, report.dig("transitions", "removed").length
    assert_empty report.dig("states", "added")
    assert_empty report.dig("states", "removed")
    assert_empty report.dig("invariants", "changed")
  end

  def test_model_diff_reports_added_removed_and_changed_rows
    old_model = {
      "states" => %w[none pending],
      "transitions" => [{ "from" => "none", "to" => "pending", "operation" => "create" }],
      "invariants" => [{ "id" => "i1", "description" => "old" }]
    }
    new_model = {
      "states" => %w[none pending approved],
      "transitions" => [{ "from" => "pending", "to" => "approved", "operation" => "approve" }],
      "invariants" => [{ "id" => "i1", "description" => "new" }]
    }
    report = D.models(old_model, new_model)
    assert_equal "structure_changed", report.fetch("status")
    assert_equal ["approved"], report.dig("states", "added")
    assert_equal 1, report.dig("transitions", "added").length
    assert_equal 1, report.dig("transitions", "removed").length
    assert_equal ["i1"], report.dig("invariants", "changed")
    assert_includes D.to_markdown(report), "structural change"
  end

  def test_implication_distinguishes_weaker_and_stronger_requirements
    weaker = D.implication(left_source: "role == \"admin\"", right_source: "role == \"admin\" or role == \"member\"",
                           domains: { "role" => %w[admin member guest] })
    assert_equal "holds_over_supplied_domain", weaker.fetch("status")
    reverse = D.implication(left_source: "role == \"admin\" or role == \"member\"", right_source: "role == \"admin\"",
                            domains: { "role" => %w[admin member guest] })
    assert_equal "does_not_hold", reverse.fetch("status")
    assert_equal "weaker_witness", reverse.fetch("witnesses").first.fetch("kind")
  end

  def test_operation_diff_shows_allow_to_deny_deny_to_allow_and_state_updates
    old_model = { "operations" => [{ "id" => "approve", "from" => "pending", "to" => "approved",
                                     "guard" => "role == \"admin\"", "updates" => { "used" => "used + 1" } }] }
    new_model = { "operations" => [{ "id" => "approve", "from" => "pending", "to" => "approved",
                                     "guard" => "role == \"member\"", "updates" => { "used" => "used + 2" } }] }
    report = D.operations(old_model, new_model, domains: { "role" => %w[admin member], "used" => [0, 1] })
    assert_equal "differences_found", report.fetch("status")
    changes = report.fetch("differences").map { |row| row.fetch("change") }
    assert_includes changes, "allow_to_deny"
    assert_includes changes, "deny_to_allow"
    assert_includes changes, "state_update_changed"
    assert(report.fetch("differences").any? { |row| row["witness"].is_a?(Hash) && row["witness"]["environment"] })
  end

  def test_operation_diff_reports_operability_loss_without_guessing
    old_model = { "operations" => [{ "id" => "approve", "from" => "pending", "to" => "approved", "guard" => "true" }] }
    report = D.operations(old_model, { "operations" => [] }, domains: {})
    assert_equal "differences_found", report.fetch("status")
    assert_equal "operability_removed", report.fetch("differences").first.fetch("change")
  end

  def test_document_diff_treats_renamed_or_unmatched_items_as_incomparable
    old_document = { "expressions" => [{ "id" => "e1", "source" => "x > 0" }] }
    new_document = { "expressions" => [{ "id" => "e2", "source" => "x > 0" }] }
    report = D.documents(old_document, new_document, domains: { "x" => [0, 1] })
    assert_equal "incomparable", report.fetch("status")
    assert_equal 2, report.fetch("incomparable_changes").length
  end

  def test_pr_report_blocks_when_dependencies_are_unverified_and_replay_is_absent
    old_document = { "expressions" => [{ "id" => "e1", "source" => "used <= total" }] }
    new_document = { "expressions" => [{ "id" => "e1", "source" => "used < total" }] }
    report = D.pr_report(old_document, new_document, domains: { "used" => [1], "total" => [1] },
                         dependencies: [{ "id" => "Rails.Proof", "path" => "Rails/Proof.lean", "verified" => false }])
    assert_equal "review_required_unverified_dependencies", report.fetch("status")
    assert_equal "inspect_and_replay_before_merge", report.fetch("merge_recommendation")
    assert_equal 1, report.fetch("unverified_dependencies").length
    assert report.fetch("model_only_differences").any?
    markdown = D.to_markdown(report)
    assert_includes markdown, "PR summary"
    assert_includes markdown, "Unverified dependencies"
  end

  def test_pr_report_separates_replayed_differences_from_model_only_ones
    old_document = { "operations" => [{ "id" => "approve", "from" => "pending", "to" => "approved", "guard" => "role == \"admin\"", "updates" => { "used" => "used" } }] }
    new_document = { "operations" => [{ "id" => "approve", "from" => "pending", "to" => "approved", "guard" => "role == \"member\"", "updates" => { "used" => "used + 1" } }] }
    replay = observe_approval({ "role" => "admin" },
                              before: ->(env) { env.fetch("role") == "admin" },
                              after: ->(env) { env.fetch("role") == "member" })
    report = D.pr_report(old_document, new_document, domains: { "role" => %w[admin member], "used" => [0] }, replay: replay)
    assert_equal "performed", report.dig("implementation_replay", "status")
    assert_equal true, report.dig("implementation_replay", "verified")
    assert report.fetch("implementation_confirmed_differences").any?
    assert report.fetch("model_only_differences").any?
  end

  def test_hoare_obligations_pass_on_all_outcomes_and_state_predicates
    report = H.generate(fixture("hoare_leave.json"))
    assert_equal "passed", report.fetch("status"), report.fetch("problems").inspect
    assert_equal 2, report.fetch("obligations").count { |row| row["kind"] == "nondeterminism" }
    assert(report.fetch("obligations").all? { |row| row.fetch("status") == "passed" })
  end

  def test_hoare_obligation_fails_when_one_nondeterministic_outcome_breaks_the_postcondition
    model = fixture("hoare_leave.json")
    model["operations"].find { |row| row["id"] == "approve" }["post"] = "used < total"
    report = H.generate(model)
    assert_equal "invalid", report.fetch("status")
    failed = report.fetch("obligations").find { |row| row.fetch("status") == "failed" }
    refute_nil failed
    assert_equal "postcondition", failed.fetch("kind")
    refute_nil failed["witness"]
  end

  def test_hoare_uncovered_nondeterministic_state_is_not_a_pass
    model = fixture("hoare_leave.json")
    approve = model["operations"].find { |row| row["id"] == "approve" }
    approve["outcomes"] = [approve["outcomes"].first]
    report = H.generate(model)
    assert_equal "invalid", report.fetch("status")
    assert_equal "failed", report.fetch("obligations").find { |row| row["id"] == "approve/outcome-coverage" }.fetch("status")
  end

  def test_hoare_contradictory_precondition_and_tautological_post_are_not_passes
    model = fixture("hoare_leave.json")
    create = model["operations"].find { |row| row["id"] == "create" }
    create["pre"] = "created and not created"
    report = H.generate(model)
    assert_equal "invalid", report.fetch("status")
    assert_equal "contradictory", report.fetch("obligations").find { |row| row["id"] == "create/enabledness" }.fetch("status")

    clean = fixture("hoare_leave.json")
    clean["operations"].find { |row| row["id"] == "approve" }["post"] = "true"
    vacuous = H.generate(clean)
    assert_equal "invalid", vacuous.fetch("status")
    assert_equal "vacuous", vacuous.fetch("obligations").find { |row| row["id"] == "approve_ok/post" }.fetch("status")
  end

  def test_hoare_rejects_same_evidence_for_train_and_eval
    model = fixture("hoare_leave.json")
    model["evidence"].each { |row| row["sha256"] = "c" * 64 }
    report = H.generate(model)
    assert_equal "invalid", report.fetch("status")
    assert_includes report.fetch("evidence_audit").fetch("problems").join(" "), "also training evidence"
  end

  def test_hoare_detects_circular_argument
    model = fixture("hoare_leave.json")
    model["arguments"] = [{ "from" => "A", "to" => "B" }, { "from" => "B", "to" => "A" }]
    report = H.generate(model)
    assert_equal "invalid", report.fetch("status")
    refute_empty report.fetch("evidence_audit").fetch("circular_arguments")
  end

  def test_hoare_unsupported_expression_is_fail_closed
    model = fixture("hoare_leave.json")
    model["operations"].first["outcomes"].first["guard"] = "exists(x)"
    report = H.generate(model)
    assert_equal "invalid", report.fetch("status")
    assert(report.fetch("obligations").any? { |row| row.fetch("status") == "unsupported" })
  end

  def test_temporal_checker_separates_safety_and_liveness_and_reports_unsupported_properties
    report = T.check(fixture("async_workflow.json"))
    assert_equal "failed", report.fetch("status")
    properties = report.fetch("properties").to_h { |row| [row.fetch("id"), row] }
    # queued -> dead (retries >= 3) leads to deadlock state dead (recovery_enabled = false),
    # so universal leads_to(queued -> done) genuinely fails via deadlock counterexample.
    assert_equal "failed", properties.fetch("job_completes").fetch("status")
    assert_equal "deadlock", properties.fetch("job_completes").dig("counterexample", "kind")
    assert_equal true, properties.fetch("job_completes").dig("counterexample", "replay_verified")
    assert_equal "failed", properties.fetch("failed_job_recovered").fetch("status")
    assert_equal "passed", properties.fetch("no_duplicate_completion").fetch("status")
    assert_equal "unsupported", properties.fetch("unsupported_temporal").fetch("status")
    assert_equal "passed", report.dig("guarantee_scope", "safety", "status")
    assert_equal "failed", report.dig("guarantee_scope", "liveness", "status")
    refute_empty report.fetch("unmodelled_temporal_properties")
  end

  def test_temporal_liveness_depends_on_declared_fairness
    machine = fixture("async_workflow.json")
    # Enable recovery from dead so dead is not an inescapable deadlock avoiding done.
    machine["states"].find { |s| s["id"] == "dead" }["values"]["recovery_enabled"] = true
    machine["properties"] = [{ "id" => "job", "kind" => "leads_to", "from" => "queued", "to" => "done", "fairness" => "none" }]
    unfair = T.check(machine)
    assert_equal "failed", unfair.fetch("properties").first.fetch("status")
    assert_equal "reachable cycle avoids done", unfair.dig("properties", 0, "counterexample", "reason")
    assert_equal true, unfair.dig("properties", 0, "counterexample", "replay_verified")

    machine["properties"].first["fairness"] = "strong"
    fair = T.check(machine)
    assert_equal "passed", fair.fetch("properties").first.fetch("status")
  end

  def test_temporal_finite_limit_is_inconclusive_not_passed
    machine = fixture("async_workflow.json")
    machine["limits"] = { "max_states" => 1 }
    report = T.check(machine)
    assert_equal "inconclusive", report.fetch("status")
    assert_equal "inconclusive", report.fetch("properties").find { |row| row["id"] == "job_completes" }.fetch("status")
  end

  def test_temporal_missing_abstractions_are_inconclusive_for_liveness_claims
    machine = fixture("async_workflow.json")
    machine.delete("abstractions")
    report = T.check(machine)
    assert_equal "inconclusive", report.fetch("status")
    assert_includes report.dig("abstractions", "missing"), "fairness"
  end

  def test_smt_request_reports_solver_status_instead_of_claiming_proof
    report = D.expressions(old_source: "x > 0", new_source: "x > 1", domains: { "x" => [0, 1, 2] }, smt: true)
    assert_includes %w[solver_unavailable distinguishable equivalent_over_observed_domain equivalent_over_allowed_domain solver_error], report.fetch("smt").fetch("status")
    assert_equal "differences_found", report.fetch("status")
  end

  def z3_available?
    executable = ENV["Z3_BIN"] || "z3"
    system(executable, "--version", out: File::NULL, err: File::NULL)
  end

  # #40 A finite domain can hide a boundary difference; the SMT request must
  # expose it as its own status and witness instead of being folded into the
  # finite-domain conclusion.
  def test_smt_widens_an_expression_diff_to_an_unobserved_boundary_witness
    skip "z3 is not installed" unless z3_available?

    finite = D.expressions(old_source: "x > 0", new_source: "x > 1", domains: { "x" => [0] })
    assert_equal "no_observed_difference", finite.fetch("status")
    widened = D.expressions(old_source: "x > 0", new_source: "x > 1", domains: { "x" => [0] }, smt: true)
    assert_equal "distinguishable", widened.dig("smt", "status")
    assert_includes [1, 2], widened.dig("smt", "witness", "x")
  end

  def test_operation_guard_smt_widens_a_hidden_allow_to_deny_change
    skip "z3 is not installed" unless z3_available?

    old_model = { "operations" => [{ "id" => "approve", "guard" => "admin", "updates" => {} }] }
    new_model = { "operations" => [{ "id" => "approve", "guard" => "admin and active", "updates" => {} }] }
    report = D.operations(old_model, new_model, domains: { "admin" => [true], "active" => [true] }, smt: true)
    assert_equal "differences_found", report.fetch("status")
    change = report.fetch("differences").first
    assert_equal "allow_to_deny", change.fetch("change")
    assert_equal "smt", change.fetch("method")
    assert_equal true, change.dig("environment", "admin")
    assert_equal false, change.dig("environment", "active")
  end

  def test_pr_report_surfaces_an_smt_only_difference_as_model_only
    skip "z3 is not installed" unless z3_available?

    old_document = { "expressions" => [{ "id" => "balance", "source" => "x > 0" }], "invariants" => [], "operations" => [] }
    new_document = { "expressions" => [{ "id" => "balance", "source" => "x > 1" }], "invariants" => [], "operations" => [] }
    report = D.pr_report(old_document, new_document, domains: { "x" => [0] }, smt: true)

    assert_equal "review_required_model_only", report.fetch("status")
    assert_equal "inspect_and_replay_before_merge", report.fetch("merge_recommendation")
    assert_equal "distinguishable", report.dig("smt_checks", "balance", "status")
    smt_change = report.fetch("model_only_differences").find { _1.fetch("method", nil) == "smt" }
    assert smt_change, report.fetch("model_only_differences").inspect
    assert_equal "balance", smt_change.fetch("expression")
    assert_equal "distinguishable_outside_finite_domain", smt_change.fetch("change")
    assert_equal true, report.fetch("limitations").any? { _1.include?("SMT witnesses") }
  end

  def test_spec_expression_rejects_unknown_functions
    assert_raises(RailsFormal::SpecExpression::ParseError) { RailsFormal::SpecExpression.parse("exists(x)") }
    assert_raises(RailsFormal::SpecExpression::EvaluationError) do
      RailsFormal::SpecExpression.evaluate("x + 1", { "x" => "not an int" })
    end
  end

  def test_cli_pr_report_marks_unverified_dependencies_and_replayed_changes
    review = fixture("pr_review.json")
    stdout, stderr, status = Open3.capture3(
      RbConfig.ruby, "tools/semantic_diff.rb",
      "--old-document", "test/fixtures/spec_views/semantic_documents_old.json",
      "--new-document", "test/fixtures/spec_views/semantic_documents_new.json",
      "--pr-report", "--replay", "test/fixtures/spec_views/pr_review.json",
      chdir: ROOT
    )
    assert_equal 3, status.exitstatus, stderr
    report = JSON.parse(stdout)
    assert_equal "review_required_unverified_dependencies", report.fetch("status")
    assert_equal 1, report.fetch("unverified_dependencies").length
    assert_equal "actor and owner are distinct", report.dig("assumption_changes", "removed").first
    assert_empty report.fetch("implementation_confirmed_differences")
    refute report.dig("implementation_replay", "verified")
    assert_equal review.fetch("replay").fetch("diffs").first.fetch("environment"),
                 report.dig("implementation_replay", "diffs", 0, "environment")
  end

  # #40 R1/R3: an empty or missing domain must not become a no-change result at
  # the document or PR layer.
  def test_empty_and_missing_domains_block_document_and_pr_conclusions
    old_document = { "expressions" => [{ "id" => "e1", "source" => "x > 0" }], "invariants" => [], "operations" => [] }
    new_document = { "expressions" => [{ "id" => "e1", "source" => "x >= 0" }], "invariants" => [], "operations" => [] }

    empty = D.documents(old_document, new_document, domains: { "e1" => { "x" => [] } })
    assert_equal "incomplete", empty.fetch("status"), empty.inspect
    assert_equal "incomplete", empty.dig("layer_status", "expressions")
    assert empty.fetch("incomplete_changes").any?

    missing = D.documents(old_document, new_document, domains: {})
    assert_equal "incomplete", missing.fetch("status"), missing.inspect
    assert(missing.fetch("incomplete_changes").any? { |item| item["reason"].to_s.include?("missing") })

    empty_pr = D.pr_report(old_document, new_document, domains: { "e1" => { "x" => [] } })
    assert_equal "blocked_incomplete", empty_pr.fetch("status")
    assert_equal "blocked", empty_pr.fetch("merge_recommendation")
    refute empty_pr.fetch("safe_merge_recommended")
    refute empty_pr.fetch("no_change_proven")

    missing_pr = D.pr_report(old_document, new_document, domains: {})
    assert_equal "blocked_incomplete", missing_pr.fetch("status")
  end

  def test_implication_with_an_empty_domain_is_not_holds
    report = D.implication(left_source: "x > 0", right_source: "x >= 1", domains: { "x" => [] })
    assert_equal "incomplete", report.fetch("status")
    assert_equal "empty_domain", report.fetch("failure_class")
    refute report.fetch("complete")
  end

  # #40 R1: evaluation errors in both operation guards must stay incomplete;
  # they must not be dropped into a no-difference result.
  def test_both_operation_guard_errors_are_incomplete_and_propagate
    old_model = { "operations" => [{ "id" => "approve", "guard" => "x > \"a\"", "updates" => {} }] }
    new_model = { "operations" => [{ "id" => "approve", "guard" => "x > \"b\"", "updates" => {} }] }
    operations = D.operations(old_model, new_model, domains: { "x" => [1, 2] })
    assert_equal "incomplete", operations.fetch("status"), operations.inspect
    assert_equal 2, operations.fetch("evaluation_error_count")
    assert operations.fetch("differences").any? { |row| row["change"] == "evaluation_error" }

    old_document = { "expressions" => [], "invariants" => [], "operations" => old_model["operations"] }
    new_document = { "expressions" => [], "invariants" => [], "operations" => new_model["operations"] }
    documents = D.documents(old_document, new_document, domains: { "x" => [1, 2] })
    assert_equal "incomplete", documents.fetch("status")
    assert_equal "incomplete", documents.dig("layer_status", "operations")

    pr = D.pr_report(old_document, new_document, domains: { "x" => [1, 2] })
    assert_equal "blocked_incomplete", pr.fetch("status")
    assert_equal "blocked", pr.fetch("merge_recommendation")
  end

  def test_unparseable_state_update_is_unverifiable_not_a_difference
    old_model = { "operations" => [{ "id" => "approve", "guard" => "true", "updates" => { "used" => "used +" } }] }
    new_model = { "operations" => [{ "id" => "approve", "guard" => "true", "updates" => { "used" => "used + 1" } }] }
    report = D.operations(old_model, new_model, domains: { "used" => [0, 1] })
    assert_equal "incomplete", report.fetch("status"), report.inspect
    assert report.fetch("differences").any? { |row| row["change"] == "state_update_unverifiable" }
  end

  # #40 R1/R3: an SMT timeout/unknown must not be promoted to a no-change
  # conclusion at any aggregation layer.
  def test_smt_timeout_blocks_document_and_pr_status
    old_document = { "expressions" => [{ "id" => "e1", "source" => "x > 0" }], "invariants" => [], "operations" => [] }
    new_document = { "expressions" => [{ "id" => "e1", "source" => "x >= 1" }], "invariants" => [], "operations" => [] }
    with_stubbed_distinguisher("status" => "timeout", "reason" => "solver timed out") do
      expression = D.expressions(old_source: "x > 0", new_source: "x >= 1", domains: { "x" => [-1, 0, 1, 2] }, smt: true)
      assert_equal "timeout", expression.dig("smt", "status")
      documents = D.documents(old_document, new_document, domains: { "e1" => { "x" => [-1, 0, 1, 2] } }, smt: true)
      assert_equal "incomplete", documents.fetch("status"), documents.inspect
      assert documents.fetch("incomplete_changes").any? { |item| item["status"] == "timeout" }

      pr = D.pr_report(old_document, new_document, domains: { "e1" => { "x" => [-1, 0, 1, 2] } }, smt: true)
      assert_equal "blocked_incomplete", pr.fetch("status")
      assert_equal "blocked", pr.fetch("merge_recommendation")
    end
  end

  def test_required_smt_not_run_blocks_a_safe_merge_recommendation
    old_document = { "expressions" => [{ "id" => "e1", "source" => "x > 0" }], "invariants" => [], "operations" => [] }
    new_document = { "expressions" => [{ "id" => "e1", "source" => "x >= 1" }], "invariants" => [], "operations" => [] }
    report = D.pr_report(old_document, new_document,
                         domains: { "e1" => { "x" => [-1, 0, 1, 2] } },
                         required_checks: { "smt" => true })
    assert_equal "blocked_incomplete", report.fetch("status")
    assert_equal "blocked", report.fetch("merge_recommendation")
    assert_equal false, report.dig("checks", "required_checks_met")
    assert(report.fetch("unverified_smt_checks").any? { |row| row["status"] == "not_requested" })

    quint_missing = D.pr_report(old_document, new_document,
                                domains: { "e1" => { "x" => [-1, 0, 1, 2] } },
                                required_checks: { "quint" => true })
    assert_equal "blocked_incomplete", quint_missing.fetch("status")
    assert_equal false, quint_missing.dig("checks", "quint_complete")
    assert_equal "not_run", quint_missing.dig("checks", "quint_status")
  end

  # #40 R2/R3: a replay with the right operation name but a different input is
  # not implementation confirmation.
  def test_replay_with_same_operation_but_different_input_is_not_confirmed
    old_document = { "operations" => [{ "id" => "approve", "from" => "pending", "to" => "approved",
                                        "guard" => "role == \"admin\"", "updates" => { "used" => "used" } }] }
    new_document = { "operations" => [{ "id" => "approve", "from" => "pending", "to" => "approved",
                                        "guard" => "role == \"member\"", "updates" => { "used" => "used + 1" } }] }
    replay = observe_approval({ "role" => "member" },
                              before: ->(env) { env.fetch("role") == "member" },
                              after: ->(env) { env.fetch("role") == "admin" })
    report = D.pr_report(old_document, new_document,
                         domains: { "role" => %w[admin member], "used" => [0] }, replay: replay)
    assert_equal "performed", report.dig("implementation_replay", "status")
    assert_equal true, report.dig("implementation_replay", "verified")
    assert_empty report.fetch("implementation_confirmed_differences")
    assert report.fetch("model_only_differences").any?
    assert_equal "inspect_and_replay_before_merge", report.fetch("merge_recommendation")
  end

  def test_self_reported_performed_without_commit_or_trace_is_unverified
    old_document = { "operations" => [{ "id" => "approve", "guard" => "role == \"admin\"", "updates" => {} }] }
    new_document = { "operations" => [{ "id" => "approve", "guard" => "role == \"member\"", "updates" => {} }] }
    replay = { "performed" => true, "status" => "reproduced",
               "diffs" => [{ "action" => "approve", "change" => "allow_to_deny" }] }
    report = D.pr_report(old_document, new_document, domains: { "role" => %w[admin member] }, replay: replay)
    assert_equal "unverified", report.dig("implementation_replay", "status")
    assert_equal false, report.dig("implementation_replay", "verified")
    assert_empty report.fetch("implementation_confirmed_differences")
    assert(report.dig("implementation_replay", "integrity", "problems").any? { _1.include?("implementation commit") })
  end

  # #40 R3 positive controls: a real x=0 difference, a complete non-empty match,
  # and a verified replay are distinct statuses.
  def test_boundary_difference_at_x_zero_is_a_witness_and_blocks_no_change
    expression = D.expressions(old_source: "x > 0", new_source: "x >= 0", domains: { "x" => [0, 1] })
    assert_equal "differences_found", expression.fetch("status")
    witness = expression.fetch("witnesses").find { |row| row.fetch("environment") == { "x" => 0 } }
    refute_nil witness
    assert_equal "deny_to_allow", witness.fetch("change")

    old_document = { "expressions" => [{ "id" => "e1", "source" => "x > 0" }], "invariants" => [], "operations" => [] }
    new_document = { "expressions" => [{ "id" => "e1", "source" => "x >= 0" }], "invariants" => [], "operations" => [] }
    pr = D.pr_report(old_document, new_document, domains: { "e1" => { "x" => [0, 1] } })
    assert_equal "review_required_model_only", pr.fetch("status")
    assert_equal "inspect_and_replay_before_merge", pr.fetch("merge_recommendation")
    refute pr.fetch("safe_merge_recommended")
  end

  def test_complete_nonempty_match_reaches_no_semantic_change_without_overclaiming
    old_document = { "expressions" => [{ "id" => "e1", "source" => "x > 0" }], "invariants" => [], "operations" => [] }
    new_document = { "expressions" => [{ "id" => "e1", "source" => "x >= 1" }], "invariants" => [], "operations" => [] }
    report = D.pr_report(old_document, new_document, domains: { "e1" => { "x" => [-1, 0, 1, 2] } })
    assert_equal "no_semantic_change_observed", report.fetch("status")
    assert_equal "no_semantic_blocker_observed", report.fetch("merge_recommendation")
    assert report.fetch("safe_merge_recommended")
    assert report.fetch("no_change_proven")
    assert_equal "no_observed_difference", report.dig("layer_status", "expressions")
  end

  def test_verified_replay_is_reported_as_replayed_not_as_no_change
    old_document = { "operations" => [{ "id" => "approve", "from" => "pending", "to" => "approved",
                                        "guard" => "role == \"admin\"", "updates" => { "used" => "used" } }] }
    new_document = { "operations" => [{ "id" => "approve", "from" => "pending", "to" => "approved",
                                        "guard" => "role == \"member\"", "updates" => { "used" => "used + 1" } }] }
    replay = observe_approval({ "role" => "admin" },
                              before: ->(env) { env.fetch("role") == "admin" },
                              after: ->(env) { env.fetch("role") == "member" })
    report = D.pr_report(old_document, new_document,
                         domains: { "role" => %w[admin member], "used" => [0] }, replay: replay)
    assert_equal "review_required_replayed_differences", report.fetch("status")
    assert_equal "human_review_required", report.fetch("merge_recommendation")
    refute report.fetch("safe_merge_recommended")
    assert report.fetch("implementation_confirmed_differences").any?
    assert_equal true, report.dig("implementation_replay", "verified")
  end

  # RF40.W1: compare the same relative contract path from two separate
  # base/head checkouts instead of reading both from the caller's checkout.
  def test_checkout_comparison_loads_the_same_contract_path_from_separate_checkouts
    Dir.mktmpdir("semantic-diff-checkouts") do |root|
      base = File.join(root, "base")
      head = File.join(root, "head")
      FileUtils.mkdir_p([File.join(base, "spec"), File.join(head, "spec")])
      write_json(File.join(base, "spec/contract.json"),
                 { "schema_version" => 1,
                   "expressions" => [{ "id" => "balance", "source" => "x > 0" }],
                   "invariants" => [], "operations" => [] })
      write_json(File.join(head, "spec/contract.json"),
                 { "schema_version" => 1,
                   "expressions" => [{ "id" => "balance", "source" => "x >= 0" }],
                   "invariants" => [], "operations" => [] })

      report = D.checkouts(base_checkout: base, head_checkout: head,
                           contract_path: "spec/contract.json",
                           domains: { "balance" => { "x" => [0, 1] } })

      assert_equal "differences_found", report.fetch("status"), report.inspect
      assert_equal true, report.fetch("complete")
      comparison = report.fetch("checkout_comparison")
      assert_equal "compared", comparison.fetch("status")
      assert_equal true, comparison.fetch("separate_checkouts")
      assert_equal true, comparison.fetch("same_relative_contract")
      assert_equal "spec/contract.json", comparison.fetch("contract_path")
      assert_equal 64, comparison.dig("base", "contract_sha256").length
      assert_equal 64, comparison.dig("head", "contract_sha256").length
      refute_equal comparison.dig("base", "contract_sha256"),
                   comparison.dig("head", "contract_sha256")
      witness = report.fetch("expressions").first.fetch("witnesses").find do |row|
        row.fetch("environment") == { "x" => 0 }
      end
      refute_nil witness
      assert_equal "deny_to_allow", witness.fetch("change")
    end
  end

  def test_checkout_comparison_reports_identical_contracts_without_overclaiming
    Dir.mktmpdir("semantic-diff-checkouts") do |root|
      base = File.join(root, "base")
      head = File.join(root, "head")
      FileUtils.mkdir_p([base, head])
      contract = { "schema_version" => 1,
                   "expressions" => [{ "id" => "balance", "source" => "x > 0" }],
                   "invariants" => [], "operations" => [] }
      write_json(File.join(base, "contract.json"), contract)
      write_json(File.join(head, "contract.json"), contract)

      report = D.checkouts(base_checkout: base, head_checkout: head,
                           contract_path: "contract.json",
                           domains: { "balance" => { "x" => [-1, 0, 1] } })

      assert_equal "no_observed_difference", report.fetch("status")
      assert_equal true, report.dig("checkout_comparison", "contracts_identical")
      assert_equal true, report.fetch("checkout_comparison").fetch("complete")
    end
  end

  def test_checkout_comparison_blocks_missing_contract_and_schema_mismatch
    Dir.mktmpdir("semantic-diff-checkouts") do |root|
      base = File.join(root, "base")
      head = File.join(root, "head")
      FileUtils.mkdir_p([base, head])
      write_json(File.join(base, "contract.json"),
                 { "schema_version" => 1, "expressions" => [{ "id" => "e1", "source" => "x > 0" }] })

      missing = D.checkouts(base_checkout: base, head_checkout: head,
                            contract_path: "contract.json", domains: { "e1" => { "x" => [0] } })
      assert_equal "incomplete", missing.fetch("status"), missing.inspect
      assert_equal false, missing.fetch("complete")
      assert_includes missing.dig("checkout_comparison", "problems").join(" "), "head contract file is missing"
      missing_pr = D.checkouts(base_checkout: base, head_checkout: head,
                               contract_path: "contract.json", domains: { "e1" => { "x" => [0] } },
                               pr_report: true)
      assert_equal "blocked_incomplete", missing_pr.fetch("status")
      assert_equal "blocked", missing_pr.fetch("merge_recommendation")
      refute missing_pr.fetch("safe_merge_recommended")
      refute missing_pr.fetch("no_change_proven")

      write_json(File.join(head, "contract.json"),
                 { "schema_version" => 2, "expressions" => [{ "id" => "e1", "source" => "x > 0" }] })
      mismatch = D.checkouts(base_checkout: base, head_checkout: head,
                             contract_path: "contract.json", domains: { "e1" => { "x" => [0] } })
      assert_equal "incomparable", mismatch.fetch("status"), mismatch.inspect
      assert_equal "contract_schema_mismatch", mismatch.fetch("failure_class")
      mismatch_pr = D.checkouts(base_checkout: base, head_checkout: head,
                                contract_path: "contract.json", domains: { "e1" => { "x" => [0] } },
                                pr_report: true)
      assert_equal "blocked_incomparable", mismatch_pr.fetch("status")
      refute mismatch_pr.fetch("safe_merge_recommended")
    end
  end

  def test_checkout_comparison_rejects_same_root_and_path_escape
    Dir.mktmpdir("semantic-diff-checkouts") do |root|
      checkout = File.join(root, "checkout")
      FileUtils.mkdir_p(checkout)
      write_json(File.join(root, "outside.json"),
                 { "schema_version" => 1, "expressions" => [{ "id" => "e1", "source" => "x > 0" }] })
      write_json(File.join(checkout, "contract.json"),
                 { "schema_version" => 1, "expressions" => [{ "id" => "e1", "source" => "x >= 0" }] })

      same = D.checkouts(base_checkout: checkout, head_checkout: checkout,
                         contract_path: "contract.json", domains: { "e1" => { "x" => [0] } })
      assert_equal "incomplete", same.fetch("status"), same.inspect
      assert_equal false, same.dig("checkout_comparison", "separate_checkouts")
      assert_includes same.dig("checkout_comparison", "problems").join(" "), "different directories"

      escape = D.checkouts(base_checkout: checkout, head_checkout: root,
                           contract_path: "../outside.json", domains: { "e1" => { "x" => [0] } })
      assert_equal "incomplete", escape.fetch("status"), escape.inspect
      assert_equal false, escape.fetch("complete")
      assert_includes escape.dig("checkout_comparison", "problems").join(" "), "escapes"
    end
  end

  def test_checkout_comparison_records_git_revisions_for_distinct_checkouts
    git = system("git", "--version", out: File::NULL, err: File::NULL)
    skip "git is not installed" unless git

    Dir.mktmpdir("semantic-diff-git-checkouts") do |root|
      base = File.join(root, "base")
      head = File.join(root, "head")
      [base, head].each do |checkout|
        FileUtils.mkdir_p(checkout)
        write_json(File.join(checkout, "contract.json"),
                   { "schema_version" => 1,
                     "expressions" => [{ "id" => "e1", "source" => "x > 0" }] })
        git!(checkout, "init", "-q")
        git!(checkout, "config", "user.email", "fixture@example.invalid")
        git!(checkout, "config", "user.name", "Fixture")
        git!(checkout, "add", "contract.json")
        git!(checkout, "commit", "-q", "-m", "fixture")
      end

      report = D.checkouts(base_checkout: base, head_checkout: head,
                           contract_path: "contract.json",
                           domains: { "e1" => { "x" => [0] } })

      comparison = report.fetch("checkout_comparison")
      assert_equal true, comparison.dig("base", "revision_verified")
      assert_equal true, comparison.dig("head", "revision_verified")
      assert_equal false, comparison.dig("base", "dirty")
      assert_match(/\A[0-9a-f]{40}\z/, comparison.dig("base", "revision"))
      assert_equal comparison.dig("base", "revision"), report.fetch("base")
    end
  end

  def test_cli_checkout_comparison_uses_base_and_head_roots_and_blocks_errors
    Dir.mktmpdir("semantic-diff-cli-checkouts") do |root|
      base = File.join(root, "base")
      head = File.join(root, "head")
      FileUtils.mkdir_p([base, head])
      write_json(File.join(base, "contract.json"),
                 { "schema_version" => 1, "expressions" => [{ "id" => "e1", "source" => "x > 0" }],
                   "invariants" => [], "operations" => [] })
      write_json(File.join(head, "contract.json"),
                 { "schema_version" => 1, "expressions" => [{ "id" => "e1", "source" => "x >= 0" }],
                   "invariants" => [], "operations" => [] })
      domains = JSON.generate("e1" => { "x" => [0, 1] })

      stdout, stderr, status = Open3.capture3(
        RbConfig.ruby, "tools/semantic_diff.rb",
        "--base-checkout", base, "--head-checkout", head,
        "--contract", "contract.json", "--domains", domains, "--pr-report",
        chdir: ROOT
      )
      assert_equal 3, status.exitstatus, stderr
      report = JSON.parse(stdout)
      assert_equal "review_required_model_only", report.fetch("status")
      assert_equal "inspect_and_replay_before_merge", report.fetch("merge_recommendation")
      assert_equal "compared", report.dig("checkout_comparison", "status")

      FileUtils.rm_f(File.join(head, "contract.json"))
      missing_stdout, missing_stderr, missing_status = Open3.capture3(
        RbConfig.ruby, "tools/semantic_diff.rb",
        "--base-checkout", base, "--head-checkout", head,
        "--contract", "contract.json", "--domains", domains, "--pr-report",
        chdir: ROOT
      )
      assert_equal 3, missing_status.exitstatus, missing_stderr
      missing_report = JSON.parse(missing_stdout)
      assert_equal "blocked_incomplete", missing_report.fetch("status")
      assert_equal "blocked", missing_report.fetch("merge_recommendation")
    end
  end

  private

  def write_json(path, document)
    File.write(path, JSON.pretty_generate(document) + "\n")
  end

  def git!(directory, *args)
    _out, error, status = Open3.capture3("git", "-C", directory, *args)
    raise "git #{args.join(' ')} failed: #{error}" unless status.success?
  end

  def with_stubbed_distinguisher(fake)
    require_relative "../lib/rails_formal/policy_expression_distinguisher"
    original = RailsFormal::PolicyExpressionDistinguisher.method(:distinguish)
    previous_verbose = $VERBOSE
    $VERBOSE = nil
    RailsFormal::PolicyExpressionDistinguisher.define_singleton_method(:distinguish) { |*_args, **_kwargs| fake }
    yield
  ensure
    RailsFormal::PolicyExpressionDistinguisher.define_singleton_method(:distinguish, original)
    $VERBOSE = previous_verbose
  end
end
