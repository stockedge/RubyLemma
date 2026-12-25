#!/usr/bin/env ruby
# frozen_string_literal: true

# Reproduce the #49.R3 counterexample from the reopened issue against the old
# implementation, then run the current regression test that rejects the same
# fabricated dual report. This is evidence for the G2 old-commit reproduction
# requirement; it does not claim a new end-to-end theorem.
#
#   ruby scripts/issue49_old_commit_counterexample.rb [--write]
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"

ROOT = File.expand_path("..", __dir__)
OLD_COMMIT = "2a7f3fa8fa0e6a1c908f02f61f79067e4391de41"
OUTPUT = File.join(ROOT, "rails_formal/evidence/issue49_r3_old_commit_counterexample.json")
SPEC_PATH = "test/fixtures/evaluation/bidirectional/authorization.json"
TEST_NAME = "test_r3_fake_dual_report_without_execution_evidence_is_rejected"

old_source, = Open3.capture2("git", "show", "#{OLD_COMMIT}:lib/rails_formal/proof_composition.rb", chdir: ROOT)
Dir.mktmpdir("issue49-old-") do |directory|
  old_path = File.join(directory, "old_proof_composition.rb")
  File.write(old_path, old_source)
  require old_path

  spec = JSON.parse(File.read(File.join(ROOT, SPEC_PATH), encoding: "utf-8"))
  theorems = spec.dig("paths", "compiler_backed", "proved_theorems")
  manifest = {
    "same_specification" => { "spec_path" => SPEC_PATH, "paths" => %w[compiler_free compiler_backed] },
    "verification_paths" => {
      "compiler_free" => {
        "artifact" => { "path" => spec.dig("paths", "compiler_free", "artifact") },
        "harness" => { "path" => spec.dig("paths", "compiler_free", "harness") },
        "proved_theorems" => []
      },
      "compiler_backed" => {
        "artifact" => { "path" => spec.dig("paths", "compiler_backed", "artifact") },
        "harness" => { "path" => spec.dig("paths", "compiler_backed", "harness") },
        "proved_theorems" => theorems
      }
    }
  }
  fake = {
    "spec_id" => spec.fetch("spec_id"),
    "paths" => {
      "compiler_free" => {
        "status" => "ok",
        "artifact" => { "path" => spec.dig("paths", "compiler_free", "artifact") },
        "harness" => { "path" => spec.dig("paths", "compiler_free", "harness") },
        "theorem_links" => { "required" => [], "missing" => [], "header_linked" => true }
      },
      "compiler_backed" => {
        "status" => "ok",
        "artifact" => { "path" => spec.dig("paths", "compiler_backed", "artifact") },
        "harness" => { "path" => spec.dig("paths", "compiler_backed", "harness") },
        "theorem_links" => {
          "required" => theorems, "missing" => [],
          "unlisted_in_generated_header" => [], "header_linked" => true
        }
      }
    },
    "runtime" => { "status" => "equivalent" },
    "lean" => { "status" => "passed" }
  }

  old_result = begin
    RailsFormal::ProofComposition.verify_same_specification!(manifest, fake, root: ROOT)
    { "status" => "same_spec_verified", "accepted" => true }
  rescue StandardError => error
    { "status" => "rejected", "accepted" => false, "error" => error.message }
  end

  stdout, stderr, status = Open3.capture3(
    RbConfig.ruby, "-w", "test/proof_composition_test.rb", "-n", TEST_NAME, chdir: ROOT
  )
  evidence = {
    "schema_version" => 1,
    "kind" => "rails_formal_issue49_r3_old_commit_counterexample",
    "issue" => 49,
    "criterion" => "R3",
    "fixture" => "fake dual report transcribed from the manifest; neither path is executed",
    "old" => {
      "commit" => OLD_COMMIT,
      "command" => "git show #{OLD_COMMIT}:lib/rails_formal/proof_composition.rb; load; verify_same_specification!",
      "result" => old_result,
      "defect" => "status, path, artifact, harness, and header_linked strings were accepted without execution evidence"
    },
    "new" => {
      "command" => [RbConfig.ruby, "-w", "test/proof_composition_test.rb", "-n", TEST_NAME],
      "exit_status" => status.exitstatus,
      "status" => status.success? ? "rejected_by_regression" : "test_failed",
      "stdout_tail" => stdout.lines.last(12).join,
      "stderr_tail" => stderr.lines.last(12).join
    },
    "mutation_evidence" => {
      "test" => "test_r3_negative_dual_reports_are_rejected",
      "mutations" => [
        "missing execution", "missing signature", "failed path", "failed lean",
        "tampered result", "reused run id", "different input set", "different commit",
        "different artifact", "different spec content", "wrong spec id"
      ]
    },
    "trust_boundary" => "The old commit is loaded only to reproduce the defect. The current test is independent of the old module."
  }

  if ARGV.include?("--write")
    FileUtils.mkdir_p(File.dirname(OUTPUT))
    File.write(OUTPUT, JSON.pretty_generate(evidence) + "\n")
    puts "wrote #{OUTPUT}"
  else
    puts JSON.pretty_generate(evidence)
  end
end
