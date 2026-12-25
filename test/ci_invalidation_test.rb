# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/proof_carrying"

class CiInvalidationTest < Minitest::Test
  P = RailsFormal::ProofCarrying
  ROOT = File.expand_path("..", __dir__)
  HEAD = "a" * 40

  def property(id, evidence:, contract:, implementation:, source:, extraction:, commit: HEAD)
    {
      "id" => id,
      "evidence" => [{ "kind" => "test", "path" => evidence }],
      "contract" => contract,
      "implementation" => { "status" => "not_run", "files" => [implementation] },
      "proof" => {
        "kind" => "lean", "strength" => "refinement", "theorem" => "Demo.#{id}",
        "source" => source, "proposition" => "True", "axioms" => ["propext"],
        "extraction" => { "path" => extraction, "sha256" => "b" * 64 }
      },
      "assumptions" => [{
        "kind" => "approval_required", "text" => "the requirement was approved",
        "provenance" => "rails_formal/assurance/resolution.json"
      }],
      "binding" => { "commit" => commit }
    }
  end

  def document(commit: HEAD)
    {
      "workflow" => "ci-invalidation",
      "trust_base" => ["Lean kernel"],
      "properties" => [
        property("alpha", evidence: "evidence/alpha.json", contract: "contracts/alpha.json",
                 implementation: "app/alpha.rb", source: "Rails/Alpha.lean",
                 extraction: "rails_formal/assurance/theorem_evidence.json", commit: commit),
        property("beta", evidence: "evidence/beta.json", contract: "contracts/beta.json",
                 implementation: "app/beta.rb", source: "Rails/Beta.lean",
                 extraction: "rails_formal/assurance/theorem_evidence.json", commit: commit)
      ]
    }
  end

  def test_unrelated_change_does_not_force_rebinding
    report = P::Invalidation.report(
      document, changed_paths: ["scripts/verify_all.sh"], head: HEAD, root: ROOT
    )

    assert_equal "no_properties_changed", report.fetch("status")
    assert_equal true, report.fetch("fallback_full")
    assert_empty report.fetch("blockers")
    assert_equal ["scripts/verify_all.sh"], report.fetch("unmapped_paths")
  end

  def test_changed_evidence_requires_a_binding_at_head
    report = P::Invalidation.report(
      document(commit: "c" * 40), changed_paths: ["evidence/alpha.json"], head: HEAD, root: ROOT
    )

    assert_equal "failed", report.fetch("status")
    assert_equal ["alpha"], report.fetch("properties").select { |row| row.fetch("reverification_required") }.map { |row| row.fetch("property") }
    blocker = report.fetch("blockers").first
    assert_equal "stale_reverification", blocker.fetch("kind")
    assert_match(/must be refreshed to the head commit/, blocker.fetch("reason"))
  end

  def test_changed_evidence_with_a_head_binding_is_reverified
    report = P::Invalidation.report(
      document, changed_paths: ["evidence/alpha.json"], head: HEAD, root: ROOT
    )

    assert_equal "incremental_reverification", report.fetch("status")
    assert_empty report.fetch("blockers")
    alpha = report.fetch("properties").find { |row| row.fetch("property") == "alpha" }
    assert_equal true, alpha.fetch("reverified_at_head")
    beta = report.fetch("properties").find { |row| row.fetch("property") == "beta" }
    assert_equal false, beta.fetch("reverification_required")
  end

  def test_dependency_contract_change_forces_full_reverification
    report = P::Invalidation.report(
      document, changed_paths: ["rails_formal/assurance/criterion_contracts.json"], head: HEAD, root: ROOT
    )

    assert_equal "full_reverification", report.fetch("status")
    assert_equal true, report.fetch("fallback_full")
    assert report.fetch("properties").all? { |row| row.fetch("reverification_required") }
    assert_empty report.fetch("blockers")
  end

  def test_dependency_contract_change_without_head_binding_fails
    report = P::Invalidation.report(
      document(commit: "c" * 40), changed_paths: ["rails_formal/schemas/evidence.schema.json"],
      head: HEAD, root: ROOT
    )

    assert_equal "failed", report.fetch("status")
    assert_equal 2, report.fetch("blockers").length
  end

  def test_binding_inputs_include_evidence_contract_implementation_and_extraction
    inputs = P::Invalidation.binding_inputs(document.fetch("properties").first)

    %w[evidence/alpha.json contracts/alpha.json app/alpha.rb Rails/Alpha.lean
       rails_formal/assurance/theorem_evidence.json].each do |path|
      assert_includes inputs, path
    end
    refute_includes inputs, "rails_formal/assurance/resolution.json",
                    "a conditional assumption provenance pointer is not a hashed proof input"
  end

  def test_stale_evidence_digest_fails_the_complete_gate
    stale = JSON.parse(JSON.generate(document))
    stale["properties"].each do |item|
      item["evidence"].first["sha256"] = "0" * 64
      item["evidence"].first["commit"] = HEAD
    end
    gate = P::Invalidation.gate(stale, changed_paths: [], head: HEAD, root: ROOT)

    assert_equal "failed", gate.fetch("status")
    assert_equal "failed", gate.dig("bindings", "status")
    assert(gate.fetch("blockers").any? { |blocker| blocker.fetch("kind") == "binding" })
  end

  def test_cli_reports_a_reverified_change_and_rejects_a_stale_binding_commit
    Dir.mktmpdir("ci-invalidation") do |directory|
      output = File.join(directory, "gate.json")
      head = "90fac5a1f5f9461f20c16b3cc12e71d42ed4ee22"
      stdout, stderr, status = Open3.capture3(
        RbConfig.ruby, "scripts/check_ci_invalidation.rb",
        "--base", head, "--head", head,
        "--changed-file", "rails_example/quint/rails_core.qnt",
        "--output", output, chdir: ROOT
      )
      report = JSON.parse(File.read(output, encoding: "utf-8"))
      assert status.success?, "#{stdout}\n#{stderr}\n#{report.inspect}"
      assert_equal "incremental_reverification", report.fetch("status")

      current = Open3.capture2("git", "rev-parse", "HEAD", chdir: ROOT).first.strip
      stdout, stderr, status = Open3.capture3(
        RbConfig.ruby, "scripts/check_ci_invalidation.rb",
        "--base", current, "--head", current,
        "--changed-file", "rails_example/quint/rails_core.qnt",
        "--output", output, chdir: ROOT
      )
      report = JSON.parse(File.read(output, encoding: "utf-8"))
      refute status.success?, "#{stdout}\n#{stderr}"
      assert_equal "failed", report.fetch("status")
      assert_match(/must be refreshed/, report.fetch("blockers").first.fetch("reason"))
    end
  end
end
