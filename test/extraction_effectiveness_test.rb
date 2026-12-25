# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/extraction_effectiveness"
require_relative "../lib/rails_formal/extraction_equivalence"
require_relative "../lib/rails_formal/validation"

class ExtractionEffectivenessTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  FIXTURE = File.join(ROOT, "test", "fixtures", "extraction_candidates", "neutral_rails_app")
  TOOL = File.join(ROOT, "tools", "extraction_effectiveness.rb")
  PARENT_TOOL = File.join(ROOT, "tools", "rails_formal.rb")
  PROTOCOL = File.join(ROOT, "test", "fixtures", "comprehension", "protocol_v1.json")
  SYNTHETIC_STUDY = File.join(ROOT, "test", "fixtures", "spec_views", "comprehension_study.json")
  E = RailsFormal::ExtractionEffectiveness

  def self.equivalence_fixture
    @equivalence_fixture ||= begin
      dir = Dir.mktmpdir("rf03-effectiveness-equivalence-")
      Minitest.after_run { FileUtils.rm_rf(dir) if File.exist?(dir) }
      document = RailsFormal::ExtractionEquivalence.verify(
        root: FIXTURE, workspace: File.join(dir, "workspace"), timeout: 180
      )
      path = File.join(dir, "equivalence.json")
      File.binwrite(path, JSON.pretty_generate(document) + "\n")
      [document, path, dir]
    end
  end

  def setup
    @temp_dirs = []
  end

  def teardown
    @temp_dirs.reverse_each { |dir| FileUtils.rm_rf(dir) if File.exist?(dir) }
  end

  def temp_dir(prefix)
    dir = Dir.mktmpdir(prefix)
    @temp_dirs << dir
    dir
  end

  def deep_copy(value)
    JSON.parse(JSON.generate(value))
  end

  def run_cli(*args, tool: TOOL)
    Open3.capture3(RbConfig.ruby, tool, *args, chdir: ROOT)
  end

  def measure_fixture(workspace:, **options)
    E.measure(root: FIXTURE, workspace: workspace, timeout: 60, **options)
  end

  def equivalence_path
    self.class.equivalence_fixture[1]
  end

  def equivalence_document
    deep_copy(self.class.equivalence_fixture[0])
  end

  def test_cli_help_forbidden_options_and_invalid_inputs
    stdout, stderr, status = run_cli("--help")
    assert_equal 0, status.exitstatus, stderr
    assert_includes stdout, "Issue #200 / W-RF03.4"
    assert_includes stdout, "unverified"
    assert_includes stdout, "no comprehension claim"
    assert_includes stdout, "LOC is auxiliary only"
    assert_empty stderr

    stdout, stderr, status = run_cli("extraction-effectiveness", "--help", tool: PARENT_TOOL)
    assert_equal 0, status.exitstatus, "#{stdout}\n#{stderr}"
    assert_includes stdout, "W-RF03.4"

    %w[--apply --write-source --modify --llm --openai --gemini --production --deploy --close-issue].each do |flag|
      _out, err, status = run_cli("measure", "--root", FIXTURE, flag)
      assert_equal 3, status.exitstatus, "#{flag}: #{err}"
      assert_includes err, "forbidden"
    end

    _out, err, status = run_cli("measure", "--root", FIXTURE, "--provider", "openai")
    assert_equal 3, status.exitstatus, err
    assert_includes err, "forbidden"

    _out, err, status = run_cli("measure", "--root", FIXTURE, "--not-a-real-option")
    assert_equal 2, status.exitstatus, err
    assert_includes err, "invalid option"

    _out, err, status = run_cli("measure", "--root", FIXTURE, "--timeout", "0")
    assert_equal 2, status.exitstatus, err
    assert_includes err, "timeout must be a positive integer"

    inside = File.join(FIXTURE, "formal", "forbidden-effectiveness-workspace")
    _out, err, status = run_cli("measure", "--root", FIXTURE, "--workspace", inside)
    assert_equal 2, status.exitstatus, err
    assert_includes err, "workspace must be outside the scanned checkout"
    refute File.exist?(inside)

    _out, err, status = run_cli("validate", "--input", File.join(ROOT, "does-not-exist.json"))
    assert_equal 1, status.exitstatus, err
    assert_includes err, "extraction_effectiveness"
  end

  def test_structural_measurement_without_equivalence_is_incomplete_and_fails_closed
    workspace = temp_dir("rf03-effectiveness-structural-")
    output = File.join(temp_dir("rf03-effectiveness-output-"), "effectiveness.json")
    tree_before = RailsFormal::ExtractionEquivalence.tree_sha256(FIXTURE)

    stdout, stderr, status = run_cli(
      "measure", "--root", FIXTURE, "--workspace", workspace,
      "--output", output, "--timeout", "60"
    )
    assert_equal 3, status.exitstatus, "#{stdout}\n#{stderr}"
    assert_empty stderr
    summary = JSON.parse(stdout)
    assert_equal "incomplete", summary.fetch("status")
    assert_equal "effectiveness.json", summary.fetch("output")
    assert_equal Digest::SHA256.file(output).hexdigest, summary.fetch("output_sha256")
    assert_equal tree_before, RailsFormal::ExtractionEquivalence.tree_sha256(FIXTURE), "fixture was modified"

    document = JSON.parse(File.binread(output))
    assert_same document, RailsFormal::Validation.extraction_effectiveness!(document)
    assert_equal 1, document.fetch("schema_version")
    assert_equal "rails_formal_extraction_effectiveness", document.fetch("kind")
    assert_equal "#200", document.dig("mapping", "issue_id")
    assert_equal "RF03.C3", document.dig("mapping", "criterion_id")
    assert_equal "W-RF03.4", document.dig("mapping", "task_id")
    assert_equal "ruby", document.dig("mapping", "language")
    assert_equal "incomplete", document.fetch("status")
    assert_empty document.fetch("blockers")
    assert_includes document.fetch("gaps"), "semantic_preservation_evidence_not_supplied"
    assert_includes document.fetch("gaps"), "human_comprehension_evaluation_not_executed"
    assert_equal false, document.dig("tool", "llm_used")
    assert_equal "not_supplied", document.dig("semantic_preservation_binding", "status")
    assert_empty document.fetch("proof_name_and_type")
    assert_equal "not_run", document.dig("axioms", "audit_status")

    duplication = document.dig("metrics", "rule_duplication")
    before = duplication.fetch("before")
    after = duplication.fetch("after")
    assert_equal 6, before.fetch("duplicate_group_count")
    assert_equal 19, before.fetch("duplicated_site_count")
    assert_equal 3, before.fetch("scattered_rule_count")
    assert_equal 3, before.fetch("rule_count")
    assert_equal 114, before.fetch("site_count")
    assert_equal 2, before.dig("rules", "RF-RULE-AUTH-001", "duplicate_group_count")
    assert_equal 10, before.dig("rules", "RF-RULE-AUTH-001", "duplicated_site_count")
    assert_equal 2, before.dig("rules", "RF-RULE-CALC-001", "duplicate_group_count")
    assert_equal 6, before.dig("rules", "RF-RULE-CALC-001", "duplicated_site_count")
    assert_equal 2, before.dig("rules", "RF-RULE-APPROVAL-001", "duplicate_group_count")
    assert_equal 5, before.dig("rules", "RF-RULE-APPROVAL-001", "duplicated_site_count")
    assert_equal 0, after.fetch("duplicate_group_count")
    assert_equal 0, after.fetch("duplicated_site_count")
    assert_equal 0, after.dig("rules", "RF-RULE-AUTH-001", "duplicate_group_count")
    assert_equal 0, after.dig("rules", "RF-RULE-CALC-001", "duplicate_group_count")
    assert_equal 0, after.dig("rules", "RF-RULE-APPROVAL-001", "duplicate_group_count")
    assert_equal 6, duplication.dig("delta", "duplicate_group_reduction")
    assert_equal 19, duplication.dig("delta", "duplicated_site_reduction")
    assert_equal 1.0, duplication.dig("delta", "duplicate_group_reduction_rate")
    centralized = duplication.fetch("centralized_definitions")
    assert_equal "app/domain/extraction_domain_rules.rb", centralized.fetch("path")
    assert_equal 4, centralized.fetch("function_count")
    assert_equal({ "RF-RULE-AUTH-001" => 1, "RF-RULE-CALC-001" => 2, "RF-RULE-APPROVAL-001" => 1 },
                 centralized.fetch("per_rule"))
    assert_equal Digest::SHA256.file(File.join(workspace, "extraction_domain_rules.rb")).hexdigest,
                 centralized.fetch("sha256")
    assert_equal 4, duplication.dig("refactoring_scope", "changed_file_count")
    assert_equal %w[
      app/controllers/leave_requests_controller.rb app/models/leave_request.rb
      app/policies/leave_policy.rb app/services/fee_service.rb
    ], duplication.dig("refactoring_scope", "changed_files").sort

    traceability = document.dig("metrics", "source_to_spec_traceability")
    [traceability.fetch("before"), traceability.fetch("after")].each do |side|
      assert_equal 14, side.fetch("occurrence_count")
      assert_equal 14, side.dig("with_rule_id_and_source_span", "count")
      assert_equal 1.0, side.dig("with_rule_id_and_source_span", "rate")
      assert_equal 14, side.dig("with_independent_typed_contract", "count")
      assert_equal 1.0, side.dig("with_independent_typed_contract", "rate")
      assert_equal 0, side.dig("with_kernel_checked_proof", "count")
      assert_equal 0.0, side.dig("with_kernel_checked_proof", "rate")
      assert_equal 0, side.dig("with_approved_normative_spec", "count")
      assert_equal 0.0, side.dig("with_approved_normative_spec", "rate")
      assert_equal 1.0, side.fetch("traceable_to_spec_rate")
      assert_equal 0.0, side.fetch("proved_traceability_rate")
    end
    assert_equal 14, traceability.dig("after", "replacement_call_sites_verified")

    comprehension = document.dig("metrics", "comprehension")
    assert_equal "not_run", comprehension.fetch("status")
    assert_equal false, comprehension.fetch("measured")
    assert_equal false, comprehension.fetch("human_results_claimed")
    assert_equal ["no comprehension claim"], comprehension.fetch("claims_allowed")
    assert_nil comprehension.fetch("metrics")
    assert_nil comprehension.fetch("raw_gate_metrics")
    assert_equal false, comprehension.fetch("study_supplied")
    assert_equal 0, comprehension.dig("denominators", "tasks")
    assert_equal true, document.dig("metrics", "loc_auxiliary", "not_understanding_metric")
    assert_operator document.dig("metrics", "loc_auxiliary", "before"), :>, 0
    loc = document.dig("metrics", "loc_auxiliary")
    assert_equal loc.fetch("after") - loc.fetch("before"), loc.fetch("delta")

    counts = document.fetch("test_counts")
    assert_equal 4, counts.fetch("candidates")
    assert_equal 14, counts.fetch("candidate_sites")
    assert_equal 4, counts.fetch("centralized_definitions")
    assert_equal 6, counts.fetch("duplicate_groups_before")
    assert_equal 0, counts.fetch("duplicate_groups_after")
    assert_equal 19, counts.fetch("duplicated_sites_before")
    assert_equal 0, counts.fetch("duplicated_sites_after")
    assert_equal 114, counts.fetch("inventory_sites_before")
    assert_equal 104, counts.fetch("inventory_sites_after")
    assert_equal 4, counts.fetch("changed_files")
    assert_equal 0, counts.fetch("proof_theorems")

    assert_equal 8, document.dig("input_artifact_hashes", "source_files").length
    refute_empty document.fetch("output_artifact_hashes")
    document.fetch("output_artifact_hashes").each do |name, digest|
      path = File.join(workspace, name)
      assert File.file?(path), "missing artifact #{name}"
      assert_equal Digest::SHA256.file(path).hexdigest, digest, name
    end
    assert_equal %w[candidates_generate inventory_after inventory_before],
                 document.fetch("commands").map { |command| command.fetch("id") }.sort
    document.fetch("commands").each do |command|
      assert_equal 0, command.fetch("exit_status"), command.fetch("id")
      refute command.fetch("timed_out")
      refute command.fetch("missing_executable")
    end

    assert_equal false, document.dig("governance", "refactoring_applied_to_source")
    assert_equal true, document.dig("governance", "auto_apply_forbidden")
    assert_equal false, document.dig("governance", "approved_normative_spec")
    assert_equal false, document.dig("governance", "llm_used")
    assert_equal false, document.dig("governance", "issue_closed")
    assert_equal true, document.dig("governance", "loc_not_understanding_metric")
    assert_equal false, document.dig("governance", "human_results_claimed")
    assert_equal false, document.dig("governance", "semantic_preservation_verified")
    assert_equal true, document.dig("governance", "requires_human_review_and_pr")
    assert(document.fetch("counterexamples").all? { |entry| entry["equivalent_claimed"] == false })
    assert_equal true, document.dig("native_observations", "source_unchanged")

    serialized = JSON.generate(document)
    refute_includes serialized, File.expand_path(FIXTURE)
    refute_includes serialized, workspace
    refute_match(/[A-Za-z]:[\\\/]/, serialized)

    validated_out, validated_err, validated_status = run_cli("validate", "--input", output)
    assert_equal 0, validated_status.exitstatus, validated_err
    assert_equal "valid", JSON.parse(validated_out).fetch("status")
  end

  def test_equivalence_binding_marks_semantic_preservation_but_human_evaluation_unverified
    workspace = temp_dir("rf03-effectiveness-verified-")
    document = measure_fixture(workspace: workspace, equivalence_path: equivalence_path)
    assert_same document, RailsFormal::Validation.extraction_effectiveness!(document)
    assert_equal "unverified", document.fetch("status")
    assert_empty document.fetch("blockers")
    assert_equal ["human_comprehension_evaluation_not_executed"], document.fetch("gaps")
    assert_includes document.fetch("reason"), "no comprehension claim"

    binding = document.fetch("semantic_preservation_binding")
    assert_equal "proved_under_contract", binding.fetch("status")
    assert_equal 4, binding.fetch("candidate_count")
    assert_equal 4, binding.fetch("matched_candidates")
    assert_equal 20, binding.fetch("proof_count")
    assert_equal Digest::SHA256.file(equivalence_path).hexdigest, binding.fetch("evidence_sha256")

    assert_equal 20, document.fetch("proof_name_and_type").length
    assert_equal "passed", document.dig("axioms", "audit_status")
    assert_empty document.dig("axioms", "disallowed")
    allowed = document.dig("axioms", "allowed").sort
    assert_equal %w[Classical.choice Quot.sound propext].sort, allowed
    document.fetch("proof_name_and_type").each do |proof|
      assert_empty Array(proof["axioms"]) - %w[Classical.choice Quot.sound propext]
      refute_includes Array(proof["axioms"]), "sorryAx"
      assert_equal false, proof["axioms"].include?("sorryAx")
      refute_empty proof.fetch("theorem_type")
      refute_empty proof.fetch("unproved_boundaries")
    end

    traceability = document.dig("metrics", "source_to_spec_traceability")
    [traceability.fetch("before"), traceability.fetch("after")].each do |side|
      assert_equal 14, side.dig("with_kernel_checked_proof", "count")
      assert_equal 1.0, side.dig("with_kernel_checked_proof", "rate")
      assert_equal 1.0, side.fetch("proved_traceability_rate")
      assert_equal 0, side.dig("with_approved_normative_spec", "count")
    end
    assert_equal 0.0, traceability.dig("delta", "proved_traceability_rate")

    assert_equal true, document.dig("governance", "semantic_preservation_verified")
    assert_equal false, document.dig("governance", "human_results_claimed")
    assert_equal ["no comprehension claim"], document.dig("governance", "claims_allowed")
    assert_equal false, document.dig("metrics", "comprehension", "measured")
    assert_nil document.dig("metrics", "comprehension", "metrics")
    assert_equal 20, document.dig("test_counts", "proof_theorems")
    refute_empty document.fetch("counterexamples")
    assert(document.fetch("counterexamples").all? { |entry| entry["equivalent_claimed"] == false })
    assert_equal false, document.dig("governance", "refactoring_applied_to_source")

    Dir.mktmpdir("rf03-effectiveness-cli-") do |dir|
      output = File.join(dir, "effect.json")
      stdout, stderr, status = run_cli(
        "measure", "--root", FIXTURE, "--workspace", workspace,
        "--equivalence", equivalence_path, "--output", output, "--timeout", "60"
      )
      assert_equal 3, status.exitstatus, "#{stdout}\n#{stderr}"
      assert_equal "unverified", JSON.parse(stdout).fetch("status")
    end
  end

  def test_comprehension_protocol_and_unprovenanced_study_never_claim_results
    protocol_doc = measure_fixture(
      workspace: temp_dir("rf03-effectiveness-protocol-"),
      equivalence_path: equivalence_path,
      study_path: PROTOCOL
    )
    assert_same protocol_doc, RailsFormal::Validation.extraction_effectiveness!(protocol_doc)
    assert_equal "unverified", protocol_doc.fetch("status")
    comprehension = protocol_doc.dig("metrics", "comprehension")
    assert_equal "external_required", comprehension.fetch("status")
    assert_equal false, comprehension.fetch("measured")
    assert_equal false, comprehension.fetch("human_results_claimed")
    assert_equal ["no comprehension claim"], comprehension.fetch("claims_allowed")
    assert_nil comprehension.fetch("metrics")
    assert_nil comprehension.fetch("comparison")
    assert_equal "protocol_only", comprehension.fetch("provenance_kind")
    assert_equal true, comprehension.fetch("study_supplied")
    assert_equal Digest::SHA256.file(PROTOCOL).hexdigest, comprehension.fetch("study_sha256")
    assert(comprehension.fetch("problems").any? { |problem| problem.include?("not a completed human study") })
    assert_equal 2, comprehension.dig("denominators", "tasks")
    assert_equal %w[code_only spec_view], comprehension.dig("denominators", "groups").sort

    synthetic_doc = measure_fixture(
      workspace: temp_dir("rf03-effectiveness-synthetic-"),
      equivalence_path: equivalence_path,
      study_path: SYNTHETIC_STUDY
    )
    assert_same synthetic_doc, RailsFormal::Validation.extraction_effectiveness!(synthetic_doc)
    assert_equal "unverified", synthetic_doc.fetch("status")
    comprehension = synthetic_doc.dig("metrics", "comprehension")
    assert_equal "insufficient_evidence", comprehension.fetch("status")
    assert_equal false, comprehension.fetch("measured")
    assert_equal false, comprehension.fetch("human_results_claimed")
    assert_equal ["no comprehension claim"], comprehension.fetch("claims_allowed")
    assert_nil comprehension.fetch("metrics")
    assert_nil comprehension.fetch("comparison")
    refute_nil comprehension.fetch("raw_gate_metrics")
    assert_includes comprehension.fetch("negative_effects"), "Spec-view participants reported a steeper learning curve on the first task."
    assert_equal 2, comprehension.dig("denominators", "tasks")
    assert_equal 12, comprehension.dig("denominators", "answers", "code_only")
    assert_equal 12, comprehension.dig("denominators", "impact_predictions", "spec_view")
    assert(comprehension.fetch("problems").any? { |problem| problem.include?("not a completed human study") })
    assert_equal false, synthetic_doc.dig("governance", "human_results_claimed")
  end

  def test_synthetic_executed_study_binds_descriptive_comprehension_metrics
    study_root = temp_dir("rf03-effectiveness-study-")
    raw_path = File.join(study_root, "raw_responses.json")
    File.binwrite(raw_path, JSON.pretty_generate({ "synthetic_test_only" => true, "responses" => [] }) + "\n")
    study = deep_copy(JSON.parse(File.read(SYNTHETIC_STUDY, encoding: "utf-8")))
    study["provenance"] = {
      "kind" => "executed_human_study",
      "ethics_approval" => "SYNTHETIC-TEST-ONLY",
      "consent" => true,
      "raw_responses" => {
        "path" => "raw_responses.json",
        "sha256" => Digest::SHA256.file(raw_path).hexdigest
      }
    }
    study_path = File.join(study_root, "study.json")
    File.binwrite(study_path, JSON.pretty_generate(study) + "\n")

    document = measure_fixture(
      workspace: temp_dir("rf03-effectiveness-measured-"),
      equivalence_path: equivalence_path,
      study_path: study_path,
      study_root: study_root
    )
    assert_same document, RailsFormal::Validation.extraction_effectiveness!(document)
    assert_equal "measured", document.fetch("status")
    assert_empty document.fetch("blockers")
    assert_empty document.fetch("gaps")
    assert_equal true, document.dig("governance", "human_results_claimed")
    assert_equal true, document.dig("governance", "semantic_preservation_verified")
    assert_equal true, document.dig("governance", "auto_apply_forbidden")
    assert_equal false, document.dig("governance", "refactoring_applied_to_source")

    comprehension = document.dig("metrics", "comprehension")
    assert_equal "descriptive_ready", comprehension.fetch("status")
    assert_equal true, comprehension.fetch("measured")
    assert_equal true, comprehension.fetch("human_results_claimed")
    assert_equal ["descriptive comparison only", "no statistical significance claim"],
                 comprehension.fetch("claims_allowed")
    assert_equal 0.6667, comprehension.dig("metrics", "code_only", "comprehension_accuracy")
    assert_equal 1.0, comprehension.dig("metrics", "spec_view", "comprehension_accuracy")
    assert_equal 0.5833, comprehension.dig("metrics", "code_only", "change_impact_prediction_accuracy")
    assert_equal 0.9167, comprehension.dig("metrics", "spec_view", "change_impact_prediction_accuracy")
    assert_equal 44.0, comprehension.dig("metrics", "code_only", "median_comprehension_seconds")
    assert_equal 29.0, comprehension.dig("metrics", "spec_view", "median_comprehension_seconds")
    refute_nil comprehension.dig("metrics", "code_only", "median_incident_diagnosis_seconds")
    assert_operator comprehension.dig("comparison", "deltas", "comprehension_accuracy"), :>, 0
    refute_empty comprehension.fetch("negative_effects")
    assert_equal 12, comprehension.dig("denominators", "answers", "spec_view")

    connections = document.fetch("connections")
    %w[issue_43 issue_185].each do |key|
      connection = connections.fetch(key)
      assert_equal "connected", connection.fetch("status")
      payload = connection.dig("artifact", "payload")
      expected = Digest::SHA256.hexdigest(JSON.generate(RailsFormal::ExtractionEffectiveness.canonical_value(payload)))
      assert_equal expected, connection.dig("artifact", "sha256")
    end
    assert_equal true, connections.dig("issue_185", "artifact", "payload", "human_evaluation_verified")
    assert_equal false, connections.dig("issue_43", "artifact", "payload", "negative_effects_count").zero?
  end

  def test_tampered_or_stale_equivalence_evidence_is_rejected
    base = equivalence_document
    stale = deep_copy(base)
    stale.fetch("input_artifact_hashes").fetch("source_files")["app/controllers/leave_requests_controller.rb"] = "0" * 64
    stale_path = File.join(temp_dir("rf03-effectiveness-stale-"), "stale.json")
    File.binwrite(stale_path, JSON.pretty_generate(stale) + "\n")
    stale_doc = measure_fixture(
      workspace: temp_dir("rf03-effectiveness-stale-ws-"),
      equivalence_path: stale_path
    )
    assert_same stale_doc, RailsFormal::Validation.extraction_effectiveness!(stale_doc)
    assert_equal "rejected", stale_doc.fetch("status")
    assert_includes stale_doc.fetch("blockers"), "semantic_preservation_evidence_mismatch"
    assert_equal "mismatch", stale_doc.dig("semantic_preservation_binding", "status")
    assert_empty stale_doc.fetch("proof_name_and_type")
    assert_equal "not_run", stale_doc.dig("axioms", "audit_status")
    assert_equal false, stale_doc.dig("governance", "semantic_preservation_verified")
    assert(stale_doc.fetch("counterexamples").any? { |entry| entry["kind"] == "semantic_preservation_evidence_mismatch" && entry["equivalent_claimed"] == false })

    tampered = deep_copy(base)
    tampered.fetch("test_counts")["pbt_failures"] = 1
    tampered_path = File.join(temp_dir("rf03-effectiveness-invalid-"), "invalid.json")
    File.binwrite(tampered_path, JSON.pretty_generate(tampered) + "\n")
    invalid_doc = measure_fixture(
      workspace: temp_dir("rf03-effectiveness-invalid-ws-"),
      equivalence_path: tampered_path
    )
    assert_same invalid_doc, RailsFormal::Validation.extraction_effectiveness!(invalid_doc)
    assert_equal "rejected", invalid_doc.fetch("status")
    assert_includes invalid_doc.fetch("blockers"), "semantic_preservation_evidence_invalid"
    assert_equal "invalid", invalid_doc.dig("semantic_preservation_binding", "status")
    assert_empty invalid_doc.fetch("proof_name_and_type")

    Dir.mktmpdir("rf03-effectiveness-reject-cli-") do |dir|
      stdout, stderr, status = run_cli(
        "measure", "--root", FIXTURE, "--workspace", File.join(dir, "ws"),
        "--equivalence", stale_path, "--output", File.join(dir, "out.json"), "--timeout", "60"
      )
      assert_equal 1, status.exitstatus, "#{stdout}\n#{stderr}"
      assert_equal "rejected", JSON.parse(stdout).fetch("status")
    end
  end

  def test_missing_safe_candidate_is_not_promoted
    candidates = RailsFormal::ExtractionCandidates.generate(
      root: FIXTURE, rules_path: File.join(ROOT, "rails_formal/rules/catalog.json"),
      repository: "neutral_rails_app", timeout: 60
    )
    approval = candidates.fetch("candidates").find { |candidate| candidate["name"] == "approval_open" }
    approval["status"] = "proposal_only"
    approval["reason"] = "deliberately withheld for effectiveness negative test"
    approval.dig("contract", "checks").fetch("assumptions_complete")["status"] = "failed"
    RailsFormal::Validation.extraction_candidates!(candidates)
    dir = temp_dir("rf03-effectiveness-candidates-")
    candidate_path = File.join(dir, "candidates.json")
    File.binwrite(candidate_path, JSON.pretty_generate(candidates) + "\n")

    document = measure_fixture(
      workspace: File.join(dir, "ws"),
      candidates_path: candidate_path
    )
    assert_same document, RailsFormal::Validation.extraction_effectiveness!(document)
    assert_equal "incomplete", document.fetch("status")
    assert_includes document.fetch("gaps"), "missing_rule_kind_coverage:approval"
    assert_equal 3, document.dig("test_counts", "candidates")
    assert_equal 11, document.dig("test_counts", "candidate_sites")
    assert_equal false, document.dig("governance", "human_results_claimed")
  end

  def test_validation_rejects_tampered_measurements
    doc = measure_fixture(workspace: temp_dir("rf03-effectiveness-validate-good-"), equivalence_path: equivalence_path)
    assert_same doc, RailsFormal::Validation.extraction_effectiveness!(doc)

    cases = {}
    tampered = deep_copy(doc)
    tampered["status"] = "measured"
    cases["measured_without_human_study"] = tampered

    tampered = deep_copy(doc)
    tampered.dig("governance")["human_results_claimed"] = true
    cases["governance_claim_mismatch"] = tampered

    tampered = deep_copy(doc)
    tampered.dig("governance")["auto_apply_forbidden"] = false
    cases["auto_apply_allowed"] = tampered

    tampered = deep_copy(doc)
    tampered.dig("governance").delete("loc_not_understanding_metric")
    cases["missing_loc_boundary"] = tampered

    tampered = deep_copy(doc)
    tampered.dig("metrics", "rule_duplication", "after")["duplicate_group_count"] = 1
    cases["duplication_after_tampered"] = tampered

    tampered = deep_copy(doc)
    tampered.dig("metrics", "rule_duplication", "delta")["duplicate_group_reduction"] = 5
    cases["duplication_delta_tampered"] = tampered

    tampered = deep_copy(doc)
    tampered.dig("metrics", "source_to_spec_traceability", "before", "with_kernel_checked_proof")["count"] = 0
    cases["traceability_count_tampered"] = tampered

    tampered = deep_copy(doc)
    tampered.dig("connections", "issue_185", "artifact", "payload")["human_evaluation_verified"] = true
    cases["stale_issue185_digest"] = tampered

    tampered = deep_copy(doc)
    tampered.fetch("counterexamples").first["equivalent_claimed"] = true
    cases["counterexample_claims_equivalence"] = tampered

    tampered = deep_copy(doc)
    tampered.fetch("proof_name_and_type").first.fetch("axioms") << "sorryAx"
    cases["sorry_axiom"] = tampered

    tampered = deep_copy(doc)
    tampered.fetch("TCB").clear
    cases["missing_tcb"] = tampered

    tampered = deep_copy(doc)
    tampered.fetch("proof_name_and_type").clear
    cases["proof_removed_but_binding_claimed"] = tampered

    cases.each do |name, value|
      assert_raises(ArgumentError, name) { RailsFormal::Validation.extraction_effectiveness!(value) }
    end

    Dir.mktmpdir("rf03-effectiveness-validate-cli-") do |dir|
      invalid_path = File.join(dir, "invalid.json")
      File.binwrite(invalid_path, JSON.pretty_generate(cases.fetch("measured_without_human_study")))
      stdout, stderr, status = run_cli("validate", "--input", invalid_path)
      assert_equal 1, status.exitstatus, stderr
      assert_equal "invalid", JSON.parse(stdout).fetch("status")
      assert_includes stderr, "extraction_effectiveness"
    end
  end
end
