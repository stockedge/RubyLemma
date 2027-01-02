# frozen_string_literal: true

require "base64"
require "digest"
require "json"
require "minitest/autorun"
require_relative "../lib/rails_formal/assurance"
require_relative "../lib/rails_formal/assurance_ledger"

class AssuranceTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  A = RailsFormal::Assurance
  L = RailsFormal::AssuranceLedger

  def catalog
    A.catalog(File.join(ROOT, "rails_formal/assurance/issues.json"))
  end

  def resolution
    A.resolution(File.join(ROOT, "rails_formal/assurance/resolution.json"))
  end

  def audit
    A.catalog(File.join(ROOT, "rails_formal/assurance/audit_findings.json"))
  end

  def contracts
    A.catalog(File.join(ROOT, "rails_formal/assurance/criterion_contracts.json"))
  end

  def states
    A.catalog(File.join(ROOT, "rails_formal/assurance/github_issue_state.json"))
  end

  def trust
    A.catalog(File.join(ROOT, "rails_formal/assurance/trusted_runners.json"))
  end

  def attestations
    A.load_attestations(ROOT)
  end

  def validate(resolution: self.resolution, audit: self.audit, contracts: self.contracts,
               states: self.states, attestations: self.attestations)
    L.validate!(
      catalog: catalog, resolution: resolution, root: ROOT, audit: audit,
      contracts: contracts, issue_states: states, trusted_runners: trust,
      attestations: attestations
    )
  end

  def append_document(resolution, issue, path)
    digest = A.digest_file(File.join(ROOT, path))
    resolution["issues"][issue]["evidence"] << {
      "id" => "X-#{issue}-doc", "kind" => "document", "path" => path,
      "sha256" => digest, "commit" => "7c48d5c", "supported_criteria" => ["#{issue}.C1"],
      "boundary" => "A reviewer-added document."
    }
    resolution["issues"][issue]["evidence"].length - 1
  end

  def approved_contracts(mutator)
    document = contracts
    before = document.fetch("criteria").to_h do |id, contract|
      [id, A.canonical_contract_sha256(contract)]
    end
    mutator.call(document.fetch("criteria"))
    after = document.fetch("criteria").to_h do |id, contract|
      [id, A.canonical_contract_sha256(contract)]
    end
    document.fetch("changes") << {
      "id" => "CC-test-#{document.fetch('changes').length + 1}",
      "reason" => "test mutation", "diff" => "test mutation",
      "approved_by" => "test review", "approval" => "test approval",
      "before" => before, "after" => after
    }
    document
  end

  def test_catalog_and_resolution_cover_every_issue_and_criterion
    report = validate
    assert_equal catalog.fetch("issue_count"), report.fetch("issue_count")
    assert_equal catalog.fetch("acceptance_criteria_count"), report.fetch("criterion_count")
    assert_equal 24, report.fetch("status_counts").fetch("resolved")
    resolved = report.fetch("issues").select { |issue| issue.fetch("status") == "resolved" }
                          .map { |issue| issue.fetch("number") }
    assert_includes resolved, 2
    assert_includes resolved, 8
    assert_includes resolved, 23
    assert_includes resolved, 21
    assert_includes resolved, 31
    assert_includes resolved, 34
    assert_includes resolved, 35
    assert_includes resolved, 49
    assert_includes resolved, 54
    assert_includes resolved, 60
    assert_includes resolved, 63
    refute_includes resolved, 30
    refute_includes resolved, 32
    refute_includes resolved, 33
    refute_includes resolved, 52
    refute_includes resolved, 62
    refute_includes resolved, 84
    refute_includes resolved, 17
    assert_equal 24, resolved.length
  end

  def test_reopened_issue_17_leaves_criteria_open_and_preserves_evidence_history
    entry = resolution.fetch("issues").fetch("17")
    assert_equal "open", entry.fetch("status")
    assert_equal Array.new(4, "not_run"), entry.fetch("criteria")
    assert_equal %w[E17-1 E17-2 E17-3 E17-4 E17-5 E17-6 E17-7 E17-8],
                 entry.fetch("evidence").map { |item| item.fetch("id") }
    assert_equal [[0, 1, 2], [6], [3, 6, 7], [4, 5, 6, 7]], entry.fetch("criterion_evidence")

    finding = audit.fetch("issues").fetch("17")
    assert_equal "partial", finding.fetch("verdict")
    assert_includes finding.fetch("blockers").join(" "), "17.C1"
    assert_includes finding.fetch("blockers").join(" "), "17.U1"
    assert_includes finding.fetch("required_to_close"), "17.RF.17.C1"
  end

  def test_review_issues_are_tracked_and_not_prematurely_resolved
    report = validate
    [52, 53, 58, 59, 61, 65, 66, 67].each do |number|
      issue = report.fetch("issues").find { |candidate| candidate.fetch("number") == number }
      refute_nil issue, "review issue ##{number} must be in the ledger"
      assert_equal "partially_resolved", issue.fetch("status")
      assert issue.fetch("review_issue")
      assert issue.fetch("criteria").any? { |criterion| criterion.fetch("status") == "not_run" }
    end
    [54, 60, 63].each do |number|
      issue = report.fetch("issues").find { |candidate| candidate.fetch("number") == number }
      refute_nil issue, "new review issue ##{number} must be in the ledger"
      assert_equal "resolved", issue.fetch("status")
      assert issue.fetch("review_issue")
      assert issue.fetch("criteria").all? { |criterion| criterion.fetch("status") != "not_run" }
    end
    issue = report.fetch("issues").find { |candidate| candidate.fetch("number") == 62 }
    refute_nil issue, "review issue #62 must be in the ledger"
    assert_equal "partially_resolved", issue.fetch("status")
    assert issue.fetch("review_issue")
    assert issue.fetch("criteria").any? { |criterion| criterion.fetch("status") == "not_run" }
    assert_empty report.dig("github_state_snapshot", "pending_closure_issues")
    assert_equal 1, report.dig("github_state_snapshot", "pagination_pages")
  end

  def test_every_completed_criterion_reports_its_stable_id_contract_and_evidence
    report = validate
    issue = report.fetch("issues").find { |item| item.fetch("number") == 8 }
    criterion = issue.fetch("criteria").find { |item| item.fetch("id") == "8.C1" }
    assert_equal "proved", criterion.fetch("status")
    assert_equal ["proof"], criterion.fetch("required_evidence")
    assert_equal "LeanRuby.RubyImport.imported_sound", criterion.dig("evidence", 0, "theorem")
    assert_match(/\A[0-9a-f]{64}\z/, criterion.fetch("contract_sha256"))
    assert_equal "lean_kernel_type_and_axiom_closure", criterion.fetch("observed_property")
  end

  def test_resolved_requires_every_completed_criterion_and_existing_evidence
    bad = resolution
    bad["issues"]["2"]["criteria"][0] = "not_run"
    error = assert_raises(A::InvalidAssurance) { validate(resolution: bad) }
    assert_match(/status/, error.message)

    missing = resolution
    missing["issues"]["1"]["evidence"] = [{ "kind" => "test", "path" => "missing.rb",
                                             "command" => "ruby missing.rb", "result" => "passed",
                                             "boundary" => "fixture" }]
    error = assert_raises(A::InvalidAssurance) { validate(resolution: missing) }
    assert_match(/does not exist/, error.message)
  end

  def test_completed_criteria_require_criterion_evidence
    bad = resolution
    bad["issues"]["2"].delete("criterion_evidence")
    error = assert_raises(A::InvalidAssurance) { validate(resolution: bad) }
    assert_match(/completed criteria require criterion_evidence/, error.message)
  end

  def test_completed_criteria_require_a_checked_in_contract
    bad = contracts
    bad["criteria"].delete("2.C1")
    bad["changes"].each { |change| change["after"].delete("2.C1") }
    error = assert_raises(A::InvalidAssurance) { validate(contracts: bad) }
    assert_match(/without an independent contract/, error.message)
  end

  def test_contract_tampering_without_approval_is_rejected
    bad = contracts
    bad["criteria"]["2.C1"]["expected_proposition"] = "a weaker proposition"
    error = assert_raises(A::InvalidAssurance) { validate(contracts: bad) }
    assert_match(/changed without a recorded reason, diff, and approval/, error.message)
  end

  def test_audit_verdict_blocks_a_resolved_claim
    bad_audit = audit
    bad_audit["issues"]["8"]["verdict"] = "partial"
    error = assert_raises(A::InvalidAssurance) { validate(audit: bad_audit) }
    assert_match(/audit verdict/, error.message)
  end

  def test_audit_blockers_block_a_resolved_claim
    bad_audit = audit
    bad_audit["issues"]["8"]["blockers"] = ["still unproven"]
    error = assert_raises(A::InvalidAssurance) { validate(audit: bad_audit) }
    assert_match(/no open blockers/, error.message)
  end

  def test_audit_findings_must_cover_every_issue
    incomplete = audit
    incomplete["issues"].delete("1")
    error = assert_raises(A::InvalidAssurance) { validate(audit: incomplete) }
    assert_match(/missing issues/, error.message)
  end

  def test_evidence_requires_a_boundary_and_command_result
    bad = resolution
    bad["issues"]["1"]["evidence"] = [{ "kind" => "test", "path" => "test/assurance_test.rb",
                                        "command" => "ruby -w test/assurance_test.rb", "result" => "passed" }]
    error = assert_raises(A::InvalidAssurance) { validate(resolution: bad) }
    assert_match(/boundary/, error.message)
  end

  def test_an_unrelated_readme_cannot_replace_a_test
    bad = resolution
    index = append_document(bad, "2", "README.md")
    bad["issues"]["2"]["criterion_evidence"][0] = [index]
    error = assert_raises(A::InvalidAssurance) { validate(resolution: bad) }
    assert_match(/lacks required test evidence/, error.message)
  end

  def test_a_misconfigured_contract_cannot_downgrade_a_tested_criterion_to_a_document
    bad = resolution
    custom = approved_contracts(lambda do |criteria|
      criteria["2.C1"]["required_evidence"] = ["document"]
      criteria["2.C1"]["check_method"] = { "kind" => "document" }
      criteria["2.C1"]["expected_document"] = {
        "path" => "README.md", "sha256" => A.digest_file(File.join(ROOT, "README.md"))
      }
    end)
    index = append_document(bad, "2", "README.md")
    bad["issues"]["2"]["criterion_evidence"][0] = [index]
    error = assert_raises(A::InvalidAssurance) { validate(resolution: bad, contracts: custom) }
    assert_match(/not supported by test\/command\/replay\/run evidence/, error.message)
  end

  def test_completed_criteria_reject_a_failed_result
    bad = resolution
    bad["issues"]["2"]["evidence"][0]["result"] = "failed"
    error = assert_raises(A::InvalidAssurance) { validate(resolution: bad) }
    assert_match(/non-success result/, error.message)
  end

  def test_a_missing_execution_artifact_is_rejected
    bad = resolution
    bad["issues"]["2"]["evidence"][0]["execution"].delete("path")
    error = assert_raises(A::InvalidAssurance) { validate(resolution: bad) }
    assert_match(/execution needs path/, error.message)
  end

  def test_a_failed_run_artifact_cannot_back_a_passed_claim
    bad = resolution
    bad["issues"]["2"]["evidence"][0]["execution"]["result"] = "failed"
    error = assert_raises(A::InvalidAssurance) { validate(resolution: bad) }
    assert_match(/execution result must be passed/, error.message)
  end

  def test_a_different_theorem_with_a_self_claimed_expected_type_is_rejected
    extraction = A.catalog(File.join(ROOT, "rails_formal/assurance/theorem_evidence.json"))
    record = extraction.fetch("theorems").find { |item| item["name"] == "LeanRuby.CoreToRuby.compileProg_sound" }
    refute_nil record
    proposition_sha = Digest::SHA256.hexdigest(
      RailsFormal::ProofCarrying.normalize_proposition(record.fetch("type"))
    )
    bad = resolution
    theorem = bad["issues"]["8"]["evidence"][0]["theorem"]
    theorem["name"] = record.fetch("name")
    theorem["proposition"] = record.fetch("type")
    theorem["proposition_sha256"] = proposition_sha
    theorem["axioms"] = record.fetch("axioms")
    theorem["source"] = "LeanRuby/CoreToRuby/Proofs.lean"
    error = assert_raises(A::InvalidAssurance) { validate(resolution: bad) }
    assert_match(/not the independently contracted proposition/, error.message)
  end

  def test_a_stale_evidence_hash_is_rejected
    bad = resolution
    bad["issues"]["8"]["evidence"][0]["sha256"] = "0" * 64
    error = assert_raises(A::InvalidAssurance) { validate(resolution: bad) }
    assert_match(/stale/, error.message)
  end

  def test_a_tampered_attestation_is_rejected
    bad = attestations
    bad.first["signature"] = Base64.strict_encode64("not a signature")
    error = assert_raises(A::InvalidAssurance) { validate(attestations: bad) }
    assert_match(/signature is invalid/, error.message)
  end

  def test_documented_boundary_requires_a_document
    bad = resolution
    bad["issues"]["8"]["criterion_evidence"][2] = [1]
    error = assert_raises(A::InvalidAssurance) { validate(resolution: bad) }
    assert_match(/document/, error.message)
  end

  def test_closed_issue_with_unresolved_ledger_is_rejected
    bad_states = states
    bad_states["issues"].find { |item| item["number"] == 3 }["state"] = "CLOSED"
    error = assert_raises(A::InvalidAssurance) { validate(states: bad_states) }
    assert_match(/ISSUE #3.*CLOSED|issue #3 is CLOSED/i, error.message)
  end

  def test_open_issue_with_resolved_ledger_is_rejected
    bad_states = states
    bad_states["issues"].find { |item| item["number"] == 2 }["state"] = "OPEN"
    error = assert_raises(A::InvalidAssurance) { validate(states: bad_states) }
    assert_match(/issue #2 is OPEN on GitHub but the ledger says resolved/, error.message)
  end

  def test_open_resolved_issue_requires_a_reviewed_closure_pending_exception
    bad_states = states
    issue = bad_states["issues"].find { |candidate| candidate["number"] == 23 }
    issue["state"] = "OPEN"
    issue.delete("closure_pending")
    error = assert_raises(A::InvalidAssurance) { validate(states: bad_states) }
    assert_match(/issue #23 is OPEN on GitHub but the ledger says resolved/, error.message)
  end

  def test_open_review_issue_outside_the_ledger_is_rejected
    bad_states = states
    bad_states["issues"] << {
      "number" => 999, "state" => "OPEN", "title" => "[review] untracked fixture", "url" => "fixture"
    }
    error = assert_raises(A::InvalidAssurance) { validate(states: bad_states) }
    assert_match(/open review issue #999 is outside the ledger/, error.message)
  end

  def test_markdown_report_exposes_status_evidence_and_blockers
    report = validate
    markdown = A.render_markdown(report)
    assert_includes markdown, "# Issue Resolution Report"
    assert_includes markdown, "| #1 |"
    assert_includes markdown, "GitHub"
    assert_includes markdown, "resolved"
  end
end
