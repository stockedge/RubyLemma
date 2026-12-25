#!/usr/bin/env ruby
# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "tmpdir"
require "time"
require_relative "../lib/rails_formal/approval_cli"
require_relative "../lib/rails_formal/spec_answerability_gate"

ROOT = File.expand_path("..", __dir__)
CLI = File.join(ROOT, "tools", "spec_workflow.rb")
EVIDENCE_DIR = File.join(ROOT, "rails_formal", "evidence")
STATE_REL = "rails_formal/evidence/g1_discount_e2e_state.json"
OUT_REL = "rails_formal/evidence/g1_discount_e2e.json"

FileUtils.mkdir_p(EVIDENCE_DIR)
state_abs = File.join(ROOT, STATE_REL)
File.delete(state_abs) if File.file?(state_abs)

CLI_FOR_RUNNER = CLI

def run_cli(root, args, temp_rel = nil, temp_paths = {})
  stdout, stderr, status = Open3.capture3("ruby", CLI_FOR_RUNNER, *args, chdir: root)
  parsed = begin
    JSON.parse(stdout)
  rescue JSON::ParserError
    nil
  end
  display_args = args.map do |arg|
    shown = arg.to_s
    shown = shown.gsub(temp_rel, "$TMP_IMPL/discount_pricing.rb") if temp_rel
    temp_paths.each { |absolute, label| shown = shown.gsub(absolute, label) }
    shown
  end
  unless status.success?
    raise "command failed: #{display_args.join(' ')} (exit #{status.exitstatus})\nstderr: #{stderr}\nstdout: #{stdout[0, 800]}"
  end
  raise "command returned non-JSON output: #{display_args.join(' ')}" unless parsed.is_a?(Hash)

  { "args" => display_args, "exit_code" => status.exitstatus, "result" => parsed }
end

temp_dir = Dir.mktmpdir("g1-discount-e2e-", ROOT)
temp_rel = nil
begin
  temp_impl_abs = File.expand_path(File.join(temp_dir, "discount_pricing.rb"))
  FileUtils.cp(File.join(ROOT, "test", "fixtures", "g1_discount", "discount_pricing.rb"), temp_impl_abs)
  temp_rel = temp_impl_abs.sub(/\A#{Regexp.escape(ROOT)}[\\\/]/, "").tr("\\", "/")

  keypair = RailsFormal::ApprovalCli.generate_keypair
  public_key_abs = File.expand_path(File.join(temp_dir, "approval_public_key.pem"))
  File.write(public_key_abs, keypair["public_key_pem"], encoding: "utf-8")
  approval_record_abs = File.expand_path(File.join(temp_dir, "signed_approval.json"))
  temp_paths = {
    public_key_abs => "$TMP_APPROVAL/approval_public_key.pem",
    approval_record_abs => "$TMP_APPROVAL/signed_approval.json"
  }

  commands = []
  commands << run_cli(ROOT, ["extract", "--domain", "discount", "--state", STATE_REL])
  extract = commands.last["result"]

  commands << run_cli(ROOT, ["generalize", "--domain", "discount", "--state", STATE_REL])
  generalize = commands.last["result"]

  commands << run_cli(ROOT, [
    "subsumption", "--file", "Rails/UnderspecifiedSemantics.lean",
    "--module", "Rails.UnderspecifiedSemantics", "--check", "--state", STATE_REL
  ])
  subsumption = commands.last["result"]

  commands << run_cli(ROOT, ["distinguish", "--domain", "discount", "--state", STATE_REL])
  distinguish = commands.last["result"]

  commands << run_cli(ROOT, ["ask", "--domain", "discount", "--state", STATE_REL, "--price", "101", "--rate", "10"])
  ask_before = commands.last["result"]

  commands << run_cli(ROOT, [
    "ask", "--domain", "discount", "--state", STATE_REL,
    "--approve-example", '{"price":101,"rate":10}', "--approved-output", "90",
    "--decision-kind", "single_point_answer",
    "--approver", "domain_owner", "--approved-at", "2026-12-18T00:00:00Z",
    "--rationale", "Unsigned typed metadata attempt must be rejected"
  ])
  unsigned_rejected = commands.last["result"]

  state_snapshot = JSON.parse(File.read(state_abs, encoding: "utf-8"))
  approval_binding = RailsFormal::ApprovalCli.approval_binding(domain: "discount", state: state_snapshot)
  approval_record = RailsFormal::ApprovalCli.build_record(
    approver: "domain_owner",
    rationale: "Independent business approval: round after discount using floor",
    approved_at: "2026-12-18T00:00:00Z",
    decision_kind: "single_point_answer",
    domain: "discount",
    subject_binding: approval_binding,
    approved_input: { "price" => 101, "rate" => 10 },
    approved_output: 90,
    opened_eval_ids: []
  )
  signed_approval = RailsFormal::ApprovalCli.sign_record(
    approval_record,
    private_key: keypair["private_key"],
    key_id: "g1-test-domain-owner"
  )
  File.write(approval_record_abs, JSON.pretty_generate(signed_approval) + "\n", encoding: "utf-8")

  commands << run_cli(ROOT, [
    "ask", "--domain", "discount", "--state", STATE_REL,
    "--approve-example", '{"price":101,"rate":10}', "--approved-output", "90",
    "--decision-kind", "single_point_answer",
    "--approver", "domain_owner", "--approved-at", "2026-12-18T00:00:00Z",
    "--rationale", "Independent business approval: round after discount using floor",
    "--approval-record", approval_record_abs,
    "--approval-public-key", public_key_abs
  ], nil, temp_paths)
  narrowing = commands.last["result"]

  commands << run_cli(ROOT, ["view", "--domain", "discount", "--state", STATE_REL])
  view = commands.last["result"]

  commands << run_cli(ROOT, [
    "correspond", "--domain", "discount", "--state", STATE_REL,
    "--impl-file", temp_rel
  ], temp_rel)
  correspond_before = commands.last["result"]

  commands << run_cli(ROOT, ["reverify", "--state", STATE_REL])
  reverify_before = commands.last["result"]

  original_source = File.read(temp_impl_abs, encoding: "utf-8")
  mutated_source = original_source.sub("ROUNDING_MODE = :floor_after", "ROUNDING_MODE = :floor_discount")
  raise "implementation mutation did not apply" if mutated_source == original_source

  File.write(temp_impl_abs, mutated_source, encoding: "utf-8")
  mutated_sha = Digest::SHA256.file(temp_impl_abs).hexdigest

  commands << run_cli(ROOT, ["reverify", "--state", STATE_REL])
  reverify_after_mutation = commands.last["result"]

  commands << run_cli(ROOT, ["ask", "--domain", "discount", "--state", STATE_REL, "--price", "101", "--rate", "10"])
  ask_after_mutation = commands.last["result"]

  commands << run_cli(ROOT, [
    "correspond", "--domain", "discount", "--state", STATE_REL,
    "--impl-file", temp_rel
  ], temp_rel)
  correspond_after_mutation = commands.last["result"]

  training_expectations = Array(extract["expectations"]).select do |exp|
    exp.dig("operation", "args") == [100, 10]
  end
  both_include_training = Array(generalize["candidates"]).all? do |candidate|
    candidate["includes_training_examples"] == true &&
      Array(candidate["training_example_coverage"]).any? do |row|
        row.dig("input", "price") == 100 &&
          row.dig("input", "rate") == 10 &&
          row["expected"] == 90 &&
          row["observed"] == 90
      end
  end

  boundary_101_10 = Array(correspond_after_mutation["boundary_mismatches"]).find do |row|
    row["input"] == { "price" => 101, "rate" => 10 }
  end
  concrete_counterexample = correspond_after_mutation["concrete_counterexample"]
  unified_render_check =
    if view["unified_spec"].is_a?(Hash) && view["unified_render"].is_a?(Hash)
      RailsFormal::SpecAnswerabilityGate.verify_unified_render(
        spec: view["unified_spec"],
        rendered: view["unified_render"]
      )
    else
      { "valid" => false, "errors" => ["missing_unified_spec_or_render"] }
    end
  contract_report = view["contract_graph_report"] || {}

  checks = {
    "training_example_extracted_and_executed" =>
      training_expectations.any? { |e| e["expected_value"] == 90 && e["execution_status"] == "passed" && e["extraction_status"] == "extracted" },
    "both_candidates_survive_initial_generalization" =>
      generalize["surviving_candidate_ids"].sort == %w[discount_A_floor_after discount_B_floor_discount],
    "both_candidates_include_training_example" => both_include_training,
    "lean_check_passed" => subsumption["status"] == "lean_checked" && subsumption.dig("lean", "exit_code") == 0,
    "ask_101_10_underspecified_with_90_91_and_clarification" =>
      ask_before["status"] == "underspecified" &&
        ask_before["candidate_outputs"].map { |o| o["output"] } == [90, 91] &&
        ask_before["clarification_prompt_ja"].to_s.include?("90円と91円"),
    "unsigned_approval_rejected" =>
      unsigned_rejected["status"] == "approval_required" &&
        unsigned_rejected["approval_verified"] == false,
    "approval_externally_signed_ed25519_verified" =>
      narrowing["status"] == "candidates_narrowed" &&
        narrowing["approval_verified"] == true &&
        narrowing.dig("approval_record", "signature_verified") == true &&
        narrowing.dig("approval_record", "external_signature", "scheme") == "ed25519" &&
        narrowing.dig("approval_record", "external_signature", "payload_sha256").to_s.match?(/\A[0-9a-f]{64}\z/),
    "approved_example_narrows_to_candidate_A" =>
      narrowing["surviving_candidate_ids"] == ["discount_A_floor_after"] &&
        narrowing["general_rule_normatively_approved"] == false,
    "unified_spec_schema_and_deterministic_render_verified" =>
      view["unified_spec_schema_version"] == 1 &&
        unified_render_check["valid"] == true &&
        view.dig("human_short_text_ja").to_s.include?("支払額切捨て") &&
        Array(view.dig("unified_spec", "candidate_rules")).map { |rule| rule["candidate_id"] } == ["discount_A_floor_after"] &&
        view.dig("machine_output", "unified_spec", "spec_id") == view["spec_id"] &&
        view.dig("state_transition", "transitions").is_a?(Array),
    "contract_graph_composition_and_side_effects_verified" =>
      contract_report["status"] == "verified" &&
        contract_report["valid"] == true &&
        Array(contract_report["unlisted_side_effects"]).empty? &&
        Array(contract_report["invalidated_parents"]).empty? &&
        Array(contract_report["reachable_paths"]).any? { |path| path == %w[discount_pricing_rule integer_floor_arithmetic_contract] },
    "correspondence_initially_verified" =>
      correspond_before["diagnosis"] == "correspondence_verified_within_declared_tcb",
    "fresh_before_mutation" => reverify_before["fresh"] == true,
    "mutation_detected_as_stale" =>
      reverify_after_mutation["fresh"] == false &&
        Array(reverify_after_mutation["stale_artifacts"]).include?("source_sha256"),
    "ask_after_mutation_reports_evidence_stale" => ask_after_mutation["status"] == "evidence_stale",
    "mutated_implementation_invalidated_with_counterexample" =>
      correspond_after_mutation["diagnosis"] == "impl_violates_approved_spec" &&
        correspond_after_mutation["impl_matches_spec_on_pbt_and_boundaries"] == false &&
        boundary_101_10 == { "input" => { "price" => 101, "rate" => 10 }, "impl" => 91, "spec" => 90 } &&
        concrete_counterexample.is_a?(Hash) && concrete_counterexample["impl"] != concrete_counterexample["spec"]
  }

  artifact = {
    "schema_version" => 1,
    "kind" => "rails_formal_g1_discount_e2e",
    "executed_at" => Time.now.utc.iso8601,
    "domain" => "discount",
    "training_example" => { "input" => { "price" => 100, "rate" => 10 }, "output" => 90 },
    "extraction" => {
      "spec_path" => "test/fixtures/g1_discount/discount_pricing_spec.rb",
      "counts" => extract["counts"],
      "training_expectations" => training_expectations
    },
    "generalization" => {
      "status" => generalize["status"],
      "surviving_candidate_ids" => generalize["surviving_candidate_ids"],
      "candidates" => Array(generalize["candidates"]).map do |c|
        {
          "candidate_id" => c["candidate_id"],
          "rounding_stage" => c["rounding_stage"],
          "formula" => c["formula"],
          "includes_training_examples" => c["includes_training_examples"],
          "training_example_coverage" => c["training_example_coverage"]
        }
      end
    },
    "lean" => {
      "module" => subsumption["module"],
      "file" => "Rails/UnderspecifiedSemantics.lean",
      "theorem_names" => subsumption["theorem_names"],
      "exit_code" => subsumption.dig("lean", "exit_code"),
      "status" => subsumption["status"],
      "g1_theorems" => Array(subsumption["theorem_names"]).grep(/g1_training_example|differ_at_101_10/)
    },
    "distinguishing_input_generic_search" => distinguish,
    "ask_before_narrowing" => ask_before,
    "unsigned_approval_attempt" => unsigned_rejected,
    "approval_signing" => {
      "scheme" => "ed25519",
      "key_id" => "g1-test-domain-owner",
      "public_key_pem" => keypair["public_key_pem"],
      "private_key_persisted" => false,
      "key_scope" => "local_test_key_only",
      "limitation" => "Fresh local Ed25519 test key verifies detached integrity and state binding; external key custody, identity enrollment, and revocation remain external trust inputs."
    },
    "narrowing" => narrowing,
    "view" => view,
    "implementation_before_mutation" => correspond_before,
    "reverify_before_mutation" => reverify_before,
    "mutation" => {
      "description" => "Changed ROUNDING_MODE from :floor_after to :floor_discount on a temporary copy of the implementation",
      "source_path" => "$TMP_IMPL/discount_pricing.rb",
      "source_sha256_recorded" => correspond_before["source_sha256"],
      "source_sha256_mutated" => mutated_sha,
      "changed" => true
    },
    "reverify_after_mutation" => reverify_after_mutation,
    "ask_after_mutation" => ask_after_mutation,
    "correspondence_after_mutation" => correspond_after_mutation,
    "counterexample" => {
      "boundary_at_101_10" => boundary_101_10,
      "minimal_pbt_counterexample" => concrete_counterexample,
      "diagnosis" => correspond_after_mutation["diagnosis"]
    },
    "checks" => checks,
    "all_checks_passed" => checks.values.all?,
    "state_file" => STATE_REL,
    "commands" => commands,
    "assurance" => {
      "implementation_complete_for_g1_discount_cli_path" => checks.values.all?,
      "lean_checked_by_direct_lean_executable" => checks["lean_check_passed"],
      "cruby_pbt_execution_observed" => checks["correspondence_initially_verified"],
      "unconditional_full_ruby_proof_claimed" => false,
      "general_rule_approved" => false,
      "single_point_approval_recorded" => true,
      "single_point_approval_externally_signed_ed25519" => checks["approval_externally_signed_ed25519_verified"],
      "approval_signing_key_is_local_test_key_not_external_identity" => true,
      "unified_spec_schema_version" => view["unified_spec_schema_version"],
      "unified_render_verified" => checks["unified_spec_schema_and_deterministic_render_verified"],
      "contract_graph_verified" => checks["contract_graph_composition_and_side_effects_verified"]
    },
    "remaining_g1_unmet" => [
      "Approval signatures are verified with a freshly generated local Ed25519 test key in this run; external key custody, human identity enrollment, and revocation distribution remain external trust inputs.",
      "Candidate synthesis is deterministic domain synthesis for discount and amount; real AI candidate generation is not part of this run.",
      "Lean proofs cover the two discount candidate functions and (101,10) disagreement, not Prism/CRuby extraction refinement.",
      "The Ruby implementation correspondence is runtime PBT/boundary observed against the model; full Ruby refinement remains unproved.",
      "Unlisted side effects are checked for the modeled parent/child contracts; unmodeled Rails callbacks, jobs, and external services remain outside the declared contract graph."
    ]
  }

  out_abs = File.join(ROOT, OUT_REL)
  File.write(out_abs, JSON.pretty_generate(artifact) + "\n", encoding: "utf-8")
  puts "WROTE #{OUT_REL} all_checks_passed=#{artifact['all_checks_passed']}"
  unless artifact["all_checks_passed"]
    failed = checks.reject { |_, v| v }.keys
    warn "FAILED CHECKS: #{failed.join(', ')}"
    exit 1
  end
ensure
  FileUtils.remove_entry(temp_dir) if temp_dir && File.directory?(temp_dir)
end
