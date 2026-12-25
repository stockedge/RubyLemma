# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/extraction_equivalence"
require_relative "../lib/rails_formal/validation"

class ExtractionEquivalenceTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  FIXTURE = File.join(ROOT, "test", "fixtures", "extraction_candidates", "neutral_rails_app")
  PLAN = File.join(FIXTURE, "formal", "equivalence_plan.json")
  CONTRACT = File.join(FIXTURE, "formal", "extraction_contract.json")
  TOOL = File.join(ROOT, "tools", "extraction_equivalence.rb")
  PARENT_TOOL = File.join(ROOT, "tools", "rails_formal.rb")
  E = RailsFormal::ExtractionEquivalence

  def self.workspace
    @workspace ||= begin
      dir = Dir.mktmpdir("rf03-equivalence-test-")
      Minitest.after_run { FileUtils.rm_rf(dir) if File.exist?(dir) }
      dir
    end
  end

  def self.verified_document
    @verified_document ||= begin
      @fixture_tree_before = E.tree_sha256(FIXTURE)
      document = E.verify(root: FIXTURE, workspace: workspace, timeout: 180)
      @fixture_tree_after = E.tree_sha256(FIXTURE)
      document
    end
  end

  def self.fixture_tree_before = @fixture_tree_before
  def self.fixture_tree_after = @fixture_tree_after

  def setup
    @temp_dirs = []
  end

  def teardown
    @temp_dirs.reverse_each { |dir| FileUtils.rm_rf(dir) if File.exist?(dir) }
  end

  def fixture_document
    self.class.verified_document
  end

  def deep_copy(value)
    JSON.parse(JSON.generate(value))
  end

  def run_cli(*args, tool: TOOL)
    Open3.capture3(RbConfig.ruby, tool, *args, chdir: ROOT)
  end

  def with_temp_fixture
    dir = Dir.mktmpdir("rf03-equivalence-fixture-")
    @temp_dirs << dir
    FileUtils.cp_r(File.join(FIXTURE, "."), dir)
    yield dir
  end

  def test_help_forbidden_options_and_invalid_inputs
    stdout, stderr, status = run_cli("--help")
    assert_equal 0, status.exitstatus, stderr
    assert_includes stdout, "Issue #200 / W-RF03.3"
    assert_includes stdout, "proved_under_contract"
    assert_includes stdout, "proposal_only"
    assert_includes stdout, "Never edits the scanned"
    assert_empty stderr

    stdout, stderr, status = run_cli("extraction-equivalence", "--help", tool: PARENT_TOOL)
    assert_equal 0, status.exitstatus, "#{stdout}\n#{stderr}"
    assert_includes stdout, "W-RF03.3"

    %w[--apply --write-source --modify --llm --openai --gemini --production --deploy].each do |flag|
      _out, err, status = run_cli("verify", "--root", FIXTURE, flag)
      assert_equal 3, status.exitstatus, "#{flag}: #{err}"
      assert_includes err, "forbidden"
    end

    _out, err, status = run_cli("verify", "--root", FIXTURE, "--provider", "openai")
    assert_equal 3, status.exitstatus, err
    assert_includes err, "forbidden"

    _out, err, status = run_cli("verify", "--root", FIXTURE, "--not-a-real-option")
    assert_equal 2, status.exitstatus, err
    assert_includes err, "invalid option"

    _out, err, status = run_cli("verify", "--root", FIXTURE, "--timeout", "0")
    assert_equal 2, status.exitstatus, err
    assert_includes err, "timeout must be a positive integer"

    _out, err, status = run_cli("validate", "--input", File.join(ROOT, "does-not-exist.json"))
    assert_equal 1, status.exitstatus, err
    assert_includes err, "extraction_equivalence"
  end

  def test_full_verification_proves_replays_and_records_evidence
    document = fixture_document
    assert_same document, RailsFormal::Validation.extraction_equivalence!(document)
    assert_equal 1, document.fetch("schema_version")
    assert_equal "rails_formal_extraction_equivalence", document.fetch("kind")
    assert_equal "proved_under_contract", document.fetch("status"), document["reason"]
    assert_equal "#200", document.dig("mapping", "issue_id")
    assert_equal "RF03.C2", document.dig("mapping", "criterion_id")
    assert_equal "W-RF03.3", document.dig("mapping", "task_id")
    assert_equal "ruby", document.dig("mapping", "language")
    assert_equal false, document.dig("tool", "llm_used")
    assert_nil document["validation_error"]
    assert_equal self.class.fixture_tree_before, self.class.fixture_tree_after, "scanned fixture was modified"

    governance = document.fetch("governance")
    assert_equal true, governance.fetch("auto_apply_forbidden")
    assert_equal true, governance.fetch("candidate_only")
    assert_equal false, governance.fetch("approved_for_refactor")
    assert_equal false, governance.fetch("source_modified")
    assert_equal false, governance.fetch("issue_closed")
    assert_equal "not_established", governance.dig("normative_specification", "status")
    assert_equal false, governance.dig("normative_specification", "llm_used")
    assert_equal false, governance.dig("intended_specification_changes", "claimed_equivalent")
    assert_equal true, governance.dig("intended_specification_changes", "separate_pr_and_approval_required")
    assert_equal true, governance.fetch("requires_human_review_and_pr")

    counts = document.fetch("test_counts")
    assert_equal 20, counts.fetch("lean_theorems")
    assert_equal 97, counts.fetch("pbt_exhaustive_cases")
    assert_equal 512, counts.fetch("pbt_extended_cases")
    assert_equal 0, counts.fetch("pbt_failures")
    assert_equal 17, counts.fetch("boundary_cases")
    assert_equal 5, counts.fetch("outside_domain_cases")
    assert_equal 4, counts.fetch("negative_mutations")
    assert_equal 10, counts.fetch("rails_scenarios")
    assert_equal 0, counts.fetch("rails_mismatches")
    assert_equal 1, counts.fetch("rails_negative_scenarios")
    assert_equal 1, counts.fetch("rails_negative_mismatches")
    assert_operator counts.fetch("quint_replayed_steps"), :>=, 1
    assert_equal 0, counts.fetch("quint_replay_mismatches")
    assert_equal 4, counts.fetch("wrf032_negative_examples")

    assert_equal 4, document.fetch("candidates").length
    document.fetch("candidates").each do |candidate|
      assert_equal "proved_under_contract_and_replayed", candidate.fetch("status")
      assert_equal "complete", candidate.fetch("contract_status")
      assert_equal "matched", candidate.fetch("contract_oracle_status")
      assert_equal false, candidate.fetch("intended_specification_change")
      refute_empty candidate.fetch("assumptions")
      refute_empty candidate.fetch("unproved_boundaries")
      assert_equal 5, candidate.fetch("theorems").length
      assert_operator candidate.fetch("sites").length, :>=, 2
      candidate.fetch("sites").each do |site|
        refute site.fetch("path").start_with?("/")
        refute site.fetch("path").include?("..")
        assert_operator site.fetch("line"), :>=, 1
        refute_empty site.fetch("replaced_with")
      end
    end
    by_name = document.fetch("candidates").to_h { |candidate| [candidate.fetch("function_name"), candidate] }
    assert_equal "::ExtractionDomainRules.leave_authorized(actor.role, actor.department, owner.department)",
                 by_name.fetch("leave_authorized").fetch("refactored_call_expression")
    assert_equal "::ExtractionDomainRules.fee_within_limit(amount)",
                 by_name.fetch("fee_within_limit").fetch("refactored_call_expression")

    proofs = document.fetch("proof_name_and_type")
    assert_equal 20, proofs.length
    proof_names = proofs.map { |proof| proof.fetch("theorem_name") }
    %w[
      Rails.ExtractionEquivalence.authorize_refinement_eq
      Rails.ExtractionEquivalence.authorization_domain_true_count
      Rails.ExtractionEquivalence.feeWithinLimit_refinement_eq
      Rails.ExtractionEquivalence.fee_semantic_change_not_equivalent
      Rails.ExtractionEquivalence.balanceSufficient_refinement_eq
      Rails.ExtractionEquivalence.approvalOpen_refinement_eq
      Rails.ExtractionEquivalence.authorization_semantic_change_not_equivalent
    ].each { |name| assert_includes proof_names, name }
    allowed = %w[propext Classical.choice Quot.sound]
    assert_equal allowed.sort, document.dig("axioms", "allowed").sort
    assert_equal "passed", document.dig("axioms", "audit_status")
    assert_empty document.dig("axioms", "disallowed")
    axioms = document.dig("axioms", "by_theorem")
    proofs.each do |proof|
      theorem = proof.fetch("theorem_name").split(".").last
      assert axioms.key?(theorem), "missing axiom closure for #{theorem}"
      assert_empty Array(proof.fetch("axioms")) - allowed
      refute_includes proof.fetch("axioms"), "sorryAx"
      refute_empty proof.fetch("theorem_type")
      refute_empty proof.fetch("proof_scope")
      refute_empty proof.fetch("unproved_boundaries")
    end

    observations = document.fetch("native_observations")
    lean_obs = observations.fetch("lean")
    assert_equal 20, lean_obs.fetch("theorem_count")
    assert_equal "clean", lean_obs.fetch("axiom_audit")
    assert_equal({ "approval_open" => 3, "leave_authorized" => 36, "balance_sufficient" => 48, "fee_within_limit" => 10 },
                 lean_obs.fetch("oracle_domain_row_counts"))

    cruby = observations.fetch("cruby")
    assert_equal 0, cruby.dig("totals", "candidate_failures")
    assert_equal 0, cruby.dig("totals", "negative_failures")
    assert_equal 0, cruby.dig("totals", "outside_domain_failures")
    candidates = cruby.fetch("candidates").to_h { |entry| [entry.fetch("function_name"), entry] }
    assert_equal 36, candidates.dig("leave_authorized", "domain_size")
    assert_equal 3, candidates.dig("leave_authorized", "true_count")
    assert_equal 33, candidates.dig("leave_authorized", "false_count")
    assert_equal 10, candidates.dig("fee_within_limit", "domain_size")
    assert_equal 5, candidates.dig("fee_within_limit", "true_count")
    assert_equal 48, candidates.dig("balance_sufficient", "domain_size")
    assert_equal 24, candidates.dig("balance_sufficient", "true_count")
    assert_equal 3, candidates.dig("approval_open", "domain_size")
    assert_equal 1, candidates.dig("approval_open", "true_count")
    assert_includes candidates.dig("leave_authorized", "actual_method_invocations").keys, "LeaveRequest.authorized_actor?"
    assert_includes candidates.dig("leave_authorized", "actual_method_invocations").keys, "LeavePolicy.authorize_leave?"
    assert_includes candidates.dig("fee_within_limit", "actual_method_invocations").keys, "FeeService.waive_fee?"
    assert_includes candidates.dig("fee_within_limit", "actual_method_invocations").keys, "LeaveRequest.fee_within_limit?"
    assert_equal true, cruby.dig("lean_cross_check", "passed")
    assert_equal 512, cruby.dig("totals", "extended_pbt_cases")

    outside = cruby.fetch("outside_domain_cases").to_h { |entry| [entry.fetch("id"), entry] }
    assert_equal({ "exception" => "NoMethodError" }, outside.fetch("auth-nil-actor").fetch("original_outcome"))
    assert_equal({ "exception" => "ArgumentError" }, outside.dig("fee-string-amount", "original_outcome"))
    assert_equal({ "result" => false }, outside.fetch("approval-nil-id").fetch("original_outcome"))
    assert_equal({ "result" => false }, outside.fetch("approval-nil-id").fetch("extracted_call_outcome"))
    findings = document.fetch("findings")
    mismatch = findings.find { |row| row["kind"] == "descriptive_contract_exception_label_mismatch" }
    refute_nil mismatch
    assert_equal "approval_open", mismatch.fetch("candidate")
    assert_equal "NoMethodError", mismatch.fetch("declared_exception_label")
    assert_equal({ "result" => false }, mismatch.dig("actual_cruby_outcome"))

    quint = observations.fetch("quint")
    assert_equal "0x0", quint.fetch("seed")
    assert_equal 48, quint.fetch("max_steps")
    assert_operator quint.fetch("replayed_count"), :>=, 1
    assert_equal quint.fetch("replayed_count"), quint.fetch("matched_count")
    assert_equal 0, quint.fetch("mismatch_count")
    assert_operator quint.fetch("negative_divergent_count"), :>, 0
    refute_empty quint.fetch("negative_witnesses")

    rails = observations.fetch("rails")
    assert_equal "rails_formal_extraction_equivalence_rails_replay", rails.fetch("before_kind")
    assert_equal "rails_formal_extraction_equivalence_rails_replay", rails.fetch("after_kind")
    assert_equal "8.0.5.2", rails.fetch("rails_version")
    assert_equal 0, rails.fetch("before_after_mismatch_count")
    scenarios = rails.fetch("scenarios").to_h { |scenario| [scenario.fetch("id"), scenario] }
    assert_equal 10, scenarios.length
    assert_equal 200, scenarios.dig("balance_authorized", "status")
    assert_equal({ "remaining" => 15 }, scenarios.dig("balance_authorized", "body"))
    assert_equal 403, scenarios.dig("balance_forbidden_member", "status")
    assert_equal 403, scenarios.dig("balance_forbidden_cross_department", "status")
    assert_equal 200, scenarios.dig("create_allowed_boundary", "status")
    assert_equal 30, scenarios.dig("create_allowed_boundary", "body", "fee")
    assert_equal 1250, scenarios.dig("create_allowed_boundary", "body", "quote")
    assert_equal 400, scenarios.dig("create_amount_limit_rejected", "status")
    assert_equal 200, scenarios.dig("approve_allowed", "status")
    assert_equal 409, scenarios.dig("approve_conflict_already_approved", "status")
    assert_equal 401, scenarios.dig("unauthenticated_request", "status")
    create_effects = scenarios.dig("create_allowed_boundary", "effects").map { |event| [event["kind"], event["operation"]] }
    assert_equal [["db_read", "SELECT:Employee Load"], ["time_read", "Time.now"],
                  ["random_read", "SecureRandom.hex"], ["external_api", "ExternalGateway.quote"]], create_effects
    rejected_effects = scenarios.dig("create_amount_limit_rejected", "effects").map { |event| event["kind"] }
    assert_equal ["db_read"], rejected_effects
    approve_effects = scenarios.dig("approve_allowed", "effects").map { |event| [event["kind"], event["operation"]] }
    assert_includes approve_effects, ["audit_write", "record.audit_approval!"]
    assert_includes approve_effects, ["transaction", "BEGIN:TRANSACTION"]
    assert_includes approve_effects, ["db_write", "UPDATE:LeaveRequest Update"]
    assert_includes approve_effects, ["transaction", "COMMIT:TRANSACTION"]

    refactoring = rails.fetch("refactoring")
    assert_equal 4, refactoring.fetch("changed_file_count")
    changed_paths = refactoring.fetch("files").select { |file| file["changed"] }.map { |file| file["path"] }.sort
    assert_equal %w[app/controllers/leave_requests_controller.rb app/models/leave_request.rb
                    app/policies/leave_policy.rb app/services/fee_service.rb].sort, changed_paths
    assert_equal "app/domain/extraction_domain_rules.rb", refactoring.dig("domain_module", "path")
    assert_equal 1, rails.fetch("negative_scenarios").length
    negative_rails = rails.fetch("negative_scenarios").first
    assert_equal "rails-negative-fee-strict-change", negative_rails.fetch("id")
    assert_equal true, negative_rails.fetch("observed_mismatch")
    assert_equal true, negative_rails.fetch("passed")
    assert_equal 200, negative_rails.fetch("before_status")
    assert_equal 400, negative_rails.fetch("mutated_status")
    assert_equal "intended_specification_change_not_equivalent", negative_rails.fetch("classification")
    assert_equal false, negative_rails.fetch("equivalent_claimed")

    # Every planned intended semantic change is retained as a rejected
    # non-equivalent counterexample, never as an equivalence claim.
    counterexamples = document.fetch("counterexamples")
    refute_empty counterexamples
    assert counterexamples.all? { |entry| entry.fetch("equivalent_claimed") == false }
    kinds = counterexamples.map { |entry| entry.fetch("kind") }
    assert_includes kinds, "rails_intended_specification_change"
    assert_includes kinds, "intended_specification_change"
    assert_includes kinds, "quint_negative_trace_counterexample"
    fee_change = counterexamples.find { |entry| entry["id"] == "intended-fee-strict-change" }
    refute_nil fee_change
    assert_equal "intended_specification_change_not_equivalent", fee_change.fetch("classification")
    assert_equal({ "amount" => 250 }, fee_change.fetch("witness"))
    assert_equal true, fee_change.fetch("actual_original")
    assert_equal false, fee_change.fetch("actual_mutated")

    wrf032_negatives = document.fetch("wrf032_negative_examples")
    assert_equal 4, wrf032_negatives.length
    assert wrf032_negatives.all? { |entry| entry["observed_status"] == "rejected" && entry["negative_example_status"] == "passed" }
    assert wrf032_negatives.all? { |entry| entry["equivalence_claimed"] == false }

    commands = document.fetch("commands")
    command_ids = commands.map { |command| command.fetch("id") }
    %w[lean_build lean_theorem_check lean_oracle quint_typecheck quint_positive_trace
       quint_negative_typecheck quint_negative_trace rails_before_replay rails_after_replay
       cruby_runtime].each { |id| assert_includes command_ids, id }
    commands.each do |command|
      if command["id"] == "quint_negative_trace"
        refute_equal 0, command["exit_status"]
      else
        assert_equal 0, command["exit_status"], "#{command['id']}: #{command['stderr_sha256']}"
      end
      refute command["timed_out"]
      refute command["missing_executable"]
    end

    assert_equal 4, document.dig("input_artifact_hashes", "source_files").length
    refute_empty document.dig("input_artifact_hashes", "independent_contract")
    refute_empty document.dig("input_artifact_hashes", "equivalence_plan")
    refute_empty document.dig("input_artifact_hashes", "independent_oracle")
    refute_empty document.dig("input_artifact_hashes", "quint_model")
    refute_empty document.dig("input_artifact_hashes", "lean_module")
    document.fetch("output_artifact_hashes").each do |name, digest|
      path = File.join(self.class.workspace, name)
      assert File.file?(path), "missing artifact #{name}"
      assert_equal Digest::SHA256.file(path).hexdigest, digest, name
    end
    serialized = JSON.generate(document)
    refute_includes serialized, File.expand_path(FIXTURE)
    refute_includes serialized, File.expand_path(ROOT)
    refute_includes serialized, self.class.workspace
    refute_match(/[A-Za-z]:[\\\/]/, serialized)
    assert_operator document.fetch("tool").fetch("duration_seconds"), :>=, 0
    refute_empty document.fetch("assumptions")
    refute_empty document.fetch("TCB")
    refute_empty document.fetch("unproved_boundaries")
  end

  def test_missing_contract_plan_or_incomplete_candidate_is_proposal_only
    # Missing plan: fail closed without claiming proof/replay.
    Dir.mktmpdir("rf03-equivalence-proposal-") do |dir|
      workspace = File.join(dir, "workspace")
      document = E.verify(
        root: FIXTURE, plan_path: File.join(dir, "no-plan.json"),
        workspace: workspace, timeout: 60
      )
      RailsFormal::Validation.extraction_equivalence!(document)
      assert_equal "proposal_only", document.fetch("status")
      assert_includes document.fetch("reason"), "equivalence_plan_missing"
      assert_empty document.fetch("proof_name_and_type")
      assert_equal "not_run", document.dig("axioms", "audit_status")
      assert_empty document.fetch("commands")
      assert_empty document.fetch("candidates", [])
      assert_includes document.fetch("proposal_only_boundaries"), "equivalence_plan_missing"
    end

    # Missing independent contract: proposal only, not a proof.
    with_temp_fixture do |dir|
      FileUtils.rm_f(File.join(dir, "formal", "extraction_contract.json"))
      workspace = File.join(dir, "..", "workspace-#{Process.pid}-#{rand(1_000_000)}")
      @temp_dirs << workspace
      document = E.verify(root: dir, workspace: workspace, timeout: 60)
      RailsFormal::Validation.extraction_equivalence!(document)
      assert_equal "proposal_only", document.fetch("status")
      assert_includes document.fetch("reason"), "missing independent verification artifacts"
      assert_empty document.fetch("proof_name_and_type")
      assert_equal "not_run", document.dig("axioms", "audit_status")
      assert_empty document.fetch("commands")
    end

    # A candidate document whose safe candidate becomes proposal_only is not
    # promoted to proof merely because a plan exists.
    generated = RailsFormal::ExtractionCandidates.generate(
      root: FIXTURE, rules_path: File.join(ROOT, "rails_formal/rules/catalog.json"),
      repository: "neutral_rails_app", timeout: 60
    )
    generated.fetch("candidates").each do |candidate|
      candidate["status"] = "proposal_only"
      candidate["reason"] = "type/assumption contract deliberately incomplete"
      candidate.dig("contract", "checks").fetch("assumptions_complete")["status"] = "failed"
    end
    RailsFormal::Validation.extraction_candidates!(generated)
    Dir.mktmpdir("rf03-equivalence-proposal-candidates-") do |dir|
      candidate_path = File.join(dir, "candidates.json")
      File.binwrite(candidate_path, JSON.generate(generated))
      workspace = File.join(dir, "workspace")
      document = E.verify(
        root: FIXTURE, candidates_path: candidate_path, workspace: workspace, timeout: 60
      )
      RailsFormal::Validation.extraction_equivalence!(document)
      assert_equal "proposal_only", document.fetch("status")
      assert_includes document.fetch("reason"), "no safe_candidate_requires_review candidates"
      assert_empty document.fetch("proof_name_and_type")
      assert_empty document.fetch("commands")
    end
  end

  def test_tampered_evidence_is_rejected_by_validation_and_cli
    document = deep_copy(fixture_document)
    Dir.mktmpdir("rf03-equivalence-validate-") do |dir|
      cases = {}
      tampered = deep_copy(document)
      tampered.fetch("test_counts")["pbt_failures"] = 1
      cases["pbt_failures"] = tampered

      tampered = deep_copy(document)
      tampered.fetch("proof_name_and_type").first.fetch("axioms") << "sorryAx"
      cases["sorry_axiom"] = tampered

      tampered = deep_copy(document)
      tampered.fetch("governance")["approved_for_refactor"] = true
      cases["approved_for_refactor"] = tampered

      tampered = deep_copy(document)
      tampered.fetch("counterexamples").first["equivalent_claimed"] = true
      cases["counterexample_claimed_equivalent"] = tampered

      tampered = deep_copy(document)
      tampered.fetch("candidates").first["status"] = "proposal_only"
      cases["candidate_not_proved"] = tampered

      tampered = deep_copy(document)
      tampered.fetch("test_counts")["rails_mismatches"] = 1
      cases["rails_mismatch"] = tampered

      tampered = deep_copy(document)
      tampered.fetch("proof_name_and_type").first.delete("unproved_boundaries")
      cases["missing_unproved_boundary"] = tampered

      tampered = deep_copy(document)
      tampered.fetch("commands").find { |command| command["id"] == "lean_build" }["exit_status"] = 1
      cases["failed_command_with_proved_status"] = tampered

      tampered = deep_copy(document)
      tampered["status"] = "blocked"
      cases["blocked_with_proofs"] = tampered

      tampered = deep_copy(document)
      tampered.fetch("native_observations").dig("cruby")["totals"]["candidate_failures"] = 1
      cases["native_cruby_failure"] = tampered

      cases.each do |name, value|
        assert_raises(ArgumentError, name) { RailsFormal::Validation.extraction_equivalence!(value) }
      end

      invalid_path = File.join(dir, "tampered.json")
      File.binwrite(invalid_path, JSON.generate(cases.fetch("pbt_failures")))
      stdout, stderr, status = run_cli("validate", "--input", invalid_path)
      assert_equal 1, status.exitstatus
      assert_equal "invalid", JSON.parse(stdout).fetch("status")
      assert_includes stderr, "extraction_equivalence"

      valid_path = File.join(dir, "valid.json")
      File.binwrite(valid_path, JSON.generate(document))
      stdout, stderr, status = run_cli("validate", "--input", valid_path)
      assert_equal 0, status.exitstatus, stderr
      validated = JSON.parse(stdout)
      assert_equal "valid", validated.fetch("status")
      assert_equal "proved_under_contract", validated.fetch("document_status")
      assert_equal 4, validated.fetch("candidate_count")
    end
  end

  def test_cli_verify_exit_codes_and_workspace_boundary
    Dir.mktmpdir("rf03-equivalence-cli-") do |dir|
      workspace = File.join(dir, "workspace")
      output = File.join(dir, "evidence.json")
      stdout, stderr, status = run_cli(
        "verify", "--root", FIXTURE, "--plan", File.join(dir, "missing-plan.json"),
        "--workspace", workspace, "--output", output, "--timeout", "60"
      )
      assert_equal 3, status.exitstatus, "#{stdout}\n#{stderr}"
      assert_empty stderr
      summary = JSON.parse(stdout)
      assert_equal "proposal_only", summary.fetch("status")
      assert_equal "evidence.json", summary.fetch("output")
      assert_equal Digest::SHA256.file(output).hexdigest, summary.fetch("output_sha256")
      saved = JSON.parse(File.binread(output))
      assert_equal "proposal_only", saved.fetch("status")
      assert_equal 1, saved.fetch("schema_version")

      # Workspace inside the scanned checkout is rejected without writing.
      inside_workspace = File.join(FIXTURE, "formal", "forbidden-workspace")
      _out, err, status = run_cli(
        "verify", "--root", FIXTURE, "--workspace", inside_workspace, "--timeout", "60"
      )
      assert_equal 2, status.exitstatus, err
      assert_includes err, "workspace must be outside the scanned checkout"
      refute File.exist?(inside_workspace)
    end
  end

  def test_quint_model_and_plan_bind_all_four_rules_and_negatives
    plan = JSON.parse(File.binread(PLAN))
    assert_equal "rails_formal_extraction_equivalence_plan", plan.fetch("kind")
    assert_equal 4, plan.fetch("candidates").length
    assert_equal %w[approval_open balance_sufficient fee_within_limit leave_authorized],
                 plan.fetch("candidates").map { |entry| entry.fetch("function_name") }.sort
    model = File.binread(File.join(FIXTURE, "formal", "extraction_equivalence.qnt"))
    assert_includes model, "pure def sourceAuthorize"
    assert_includes model, "pure def extractedAuthorize"
    assert_includes model, "pure def oracleAuthorize"
    assert_includes model, "pure def sourceFeeWithinLimit"
    assert_includes model, "pure def extractedBalanceSufficient"
    assert_includes model, "pure def oracleApprovalOpen"
    %w[leave_authorized_step fee_within_limit_step balance_sufficient_step approval_open_step].each do |step|
      assert_includes model, "action #{step}"
    end
    assert_includes model, "invariant results_match"
    assert_equal 4, plan.fetch("negative_mutations").length
    assert plan.fetch("negative_mutations").all? { |entry| entry.fetch("classification") == "intended_specification_change_not_equivalent" }
    assert_equal 5, plan.fetch("outside_domain_cases").length
    assert_equal 10, plan.fetch("rails_scenarios").length
    assert_equal [200, 403, 403, 200, 400, 403, 200, 409, 403, 401],
                 plan.fetch("rails_scenarios").map { |entry| entry.fetch("expected_status") }
  end
end
