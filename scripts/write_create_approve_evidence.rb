#!/usr/bin/env ruby
# frozen_string_literal: true

# Produce the #49.R4 evidence for the limited create/approve flow.
#
# It runs the real Lean composition check and both real Ruby paths on the same
# reduced spec/input, verifies the same-specification binding by trusted
# re-execution, records the proof chain and conditional assumptions, and
# attempts the real Rails replay as external evidence (recorded as unavailable
# when the bundle is not installed).
#
#   ruby scripts/write_create_approve_evidence.rb
require "digest"
require "fileutils"
require "json"
require "open3"
require "rbconfig"

ROOT = File.expand_path("..", __dir__)
$LOAD_PATH.unshift(File.join(ROOT, "lib"))
require "rails_formal/architecture"
require "rails_formal/proof_composition"

SPEC_PATH = "rails_formal/create_approve_spec.json"
OUTPUT = File.join(ROOT, "rails_formal/evidence/create_approve_dual_path.json")
MANIFEST = File.join(ROOT, "rails_formal/proof_composition.json")

def run(command, chdir: ROOT, env: nil)
  stdout, stderr, status = if env
    Open3.capture3(env, *command, chdir: chdir)
  else
    Open3.capture3(*command, chdir: chdir)
  end
  {
    "command" => command,
    "exit_status" => status.exitstatus,
    "status" => status.success? ? "passed" : "failed",
    "stdout_sha256" => Digest::SHA256.hexdigest(stdout),
    "stderr_sha256" => Digest::SHA256.hexdigest(stderr),
    "stdout_head" => stdout.lines.first(8).join,
    "stderr_head" => stderr.lines.first(12).join,
    "stdout_tail" => stdout.lines.last(8).join,
    "stderr_tail" => stderr.lines.last(8).join
  }
end

spec = JSON.parse(File.read(File.join(ROOT, SPEC_PATH), encoding: "utf-8"))
manifest_report = RailsFormal::ProofComposition.report(MANIFEST, root: ROOT)
raise "manifest is not bounded_with_contracts" unless manifest_report.fetch("status") == "bounded_with_contracts"

dual = RailsFormal::Architecture.dual_path(spec, root: ROOT, spec_path: SPEC_PATH)
spec_metadata = RailsFormal::ProofComposition.specification_metadata(SPEC_PATH, root: ROOT)
verified = RailsFormal::ProofComposition.verify_specification!(
  spec_path: SPEC_PATH,
  dual_report: dual,
  root: ROOT,
  expected_spec_sha256: spec_metadata.fetch("file_sha256"),
  expected_property_ids: spec_metadata.fetch("property_ids"),
  reexecute: true
)
raise "same-spec verification failed" unless verified.fetch("status") == "same_spec_verified"

rails_environment = ENV.to_h
%w[BUNDLE_PATH BUNDLE_APP_CONFIG BUNDLE_FROZEN BUNDLE_FORCE_RUBY_PLATFORM].each { |name| rails_environment.delete(name) }
rails_environment["BUNDLE_GEMFILE"] = File.join(ROOT, "rails_example/Gemfile")
rails_environment["PATH"] = [File.dirname(RbConfig.ruby), rails_environment["PATH"]].compact.join(File::PATH_SEPARATOR)
rails_actions = [
  {
    "type" => "create_request", "actor_id" => 1, "employee_id" => 1, "request_id" => 1,
    "days" => 3, "idempotency_key" => "create-approve-evidence",
    "expected_status" => 201, "expected_used" => 0,
    "expected_effects" => %w[
      employee_read transaction_begin employee_read request_read request_insert
      audit_insert transaction_commit
    ]
  },
  {
    "type" => "approve", "actor_id" => 10, "request_id" => 1, "days" => 3,
    "expected_status" => 200, "expected_used" => 3
  }
]
rails_replay = begin
  result = run(
    [RbConfig.ruby, "-rbundler/setup", "rails_example/test/replay_rails_scenario.rb",
     "--actions", JSON.generate(rails_actions), "--total", "10"],
    env: rails_environment
  )
  if result.fetch("status") == "passed"
    result.merge("kind" => "real_rails_replay",
                 "boundary" => "router + RailsLeaveRequestsController + ActiveRecord/SQLite",
                 "actions" => rails_actions)
  else
    combined = "#{result['stdout_head']}\n#{result['stderr_head']}\n#{result['stdout_tail']}\n#{result['stderr_tail']}"
    if combined.match?(/Bundler::GemNotFound|Bundler::GemfileNotFound|Could not find .* in locally installed gems|cannot load such file/)
      result.merge("status" => "unavailable",
                   "reason" => "Rails bundle is not installed in this checkout",
                   "summary" => combined.lines.first(3).join.strip)
    else
      result.merge("kind" => "real_rails_replay")
    end
  end
end

proof_chain_keys = %w[
  Rails.ProofComposition.createProgram_end_to_end_safety
  Rails.ProofComposition.approveProgram_end_to_end_safety
  Rails.ProofComposition.limitedSubset_trace_composition
]
evidence = {
  "schema_version" => 1,
  "kind" => "rails_formal_create_approve_dual_path_evidence",
  "issue" => 49,
  "criterion" => "R4",
  "spec" => {
    "path" => SPEC_PATH,
    "sha256" => verified.fetch("spec_sha256"),
    "document_sha256" => verified.fetch("spec_document_sha256"),
    "spec_id" => verified.fetch("spec_id"),
    "property_ids" => verified.fetch("property_ids"),
    "property_theorems" => verified.fetch("property_theorems"),
    "input_domain_sha256" => verified.fetch("input_domain_sha256")
  },
  "manifest" => {
    "path" => "rails_formal/proof_composition.json",
    "status" => manifest_report.fetch("status"),
    "claim_id" => manifest_report.dig("claim", "id"),
    "boundary_output" => manifest_report.fetch("boundary_output"),
    "dependency_gate" => manifest_report.dig("dependencies", "gate"),
    "proof_origin" => manifest_report.dig("claim", "proof_origin"),
    "real_ruby_correspondence" => manifest_report.dig("claim", "real_ruby_correspondence"),
    "compiler_free_is_proof" => manifest_report.dig("assurance", "compiler_free", "is_proof")
  },
  "proof_chain" => {
    "theorems" => proof_chain_keys.to_h do |theorem|
      binding = manifest_report.fetch("theorem_bindings").fetch(theorem)
      [theorem, {
        "statement_sha256" => binding.fetch("statement_sha256"),
        "axioms" => binding.fetch("axioms"),
        "source" => binding.fetch("source"),
        "input_domain_witnesses" => binding.dig("input_domain", "witnesses")&.length || 0
      }]
    end,
    "conditional_assumptions" => manifest_report.fetch("assumptions").fetch("open"),
    "assumption_closure" => manifest_report.fetch("assumption_closure")
  },
  "dual_path" => dual,
  "same_specification" => verified,
  "rails_replay" => rails_replay,
  "commands" => {
    "manifest_check" => manifest_report.dig("lean_check", "command"),
    "dual_paths" => RailsFormal::ProofComposition::PATH_IDS.to_h do |id|
      [id, dual.dig("paths", id, "execution", "command")]
    end
  },
  "tools" => RailsFormal::Architecture.dependency_versions(ROOT),
  "generation_context" => dual.fetch("repository", {}).merge(
    "note" => "This evidence was generated before the final integration commit. Regenerate it at the integration commit with ruby scripts/write_create_approve_evidence.rb; the verifier rejects stale commits."
  ),
  "trust_boundary" => {
    "compiler_free" => "Differential execution only; never presented as proved.",
    "compiler_backed" => "Kernel-checked Lean policy core plus tested printer/runtime and explicit caller contracts.",
    "proof_origin" => "LeanRuby.Effect.Program. Its correspondence to the real Rails controller/database is tested replay plus contract, not a kernel theorem.",
    "rails_replay" => rails_replay.fetch("status"),
    "unresolved_dependencies" => manifest_report.dig("dependencies", "open_ids")
  }
}

FileUtils.mkdir_p(File.dirname(OUTPUT))
File.write(OUTPUT, JSON.pretty_generate(evidence) + "\n")
puts "wrote #{OUTPUT}"
puts JSON.generate(
  "status" => evidence.dig("manifest", "status"),
  "same_spec" => evidence.dig("same_specification", "status"),
  "same_spec_mode" => evidence.dig("same_specification", "mode"),
  "rails_replay" => rails_replay.fetch("status")
)
