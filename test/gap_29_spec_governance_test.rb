# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "time"
require_relative "../lib/rails_formal/gap_29_spec_governance"

class Gap29SpecGovernanceTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  G = RailsFormal::Gap29SpecGovernance
  TA = RailsFormal::TrustedApproval
  CLI = File.join(ROOT, "tools/gap_29_spec_governance.rb")
  KEY = "neutral-gap29-approval-key-0001"
  NOW = Time.iso8601("2026-12-16T00:00:00Z")

  def reviewer_keys
    {
      "reviewer" => {
        "key" => KEY, "authority" => [G::NORMATIVE_AUTHORITY],
        "scope" => ["tenant_isolation"], "active" => true, "key_id" => "neutral-1"
      },
      "observer" => {
        "key" => "neutral-gap29-observer-key-0002", "authority" => [],
        "scope" => ["tenant_isolation"], "active" => true, "key_id" => "neutral-2"
      }
    }
  end

  def make_entry(kind: "normative", version: "1.0.0", formal: "tenant_id == record.tenant_id",
                 natural: "A request may read only records of its own tenant.",
                 provenance: nil, bindings: nil)
    {
      "id" => "tenant_isolation",
      "version" => version,
      "kind" => kind,
      "provenance" => provenance || default_provenance(kind),
      "natural_language" => { "text" => natural },
      "formal" => { "expression" => formal },
      "ambiguities" => [],
      "counterexamples" => [],
      "correspondence" => [{ "natural" => "own tenant only", "formal" => formal }],
      "bindings" => bindings || {
        "code" => G.normalize_digest("code-v1"),
        "dependency" => G.normalize_digest("dependency-v1"),
        "contract" => G.normalize_digest("contract-v1"),
        "deadline" => "2030-01-01T00:00:00Z"
      }
    }
  end

  def default_provenance(kind)
    case kind
    when "descriptive"
      { "kind" => "implementation_derivation", "source" => "current implementation" }
    when "observed"
      { "kind" => "runtime_observation", "source" => "neutral test observation" }
    else
      { "kind" => "human_requirement", "source" => "independent requirement" }
    end
  end

  def signed_record(entry, overrides = {}, key: KEY)
    base = {
      "kind" => TA::APPROVAL_KIND,
      "approval_id" => "appr-gap29-1",
      "reviewer" => "reviewer",
      "requirement_id" => entry["id"],
      "requirement_version" => entry["version"],
      "formal_sha256" => G.formal_digest(entry),
      "natural_language_sha256" => G.natural_language_digest(entry),
      "reason" => "Reviewed against independent requirement",
      "issued_at" => "2026-12-15T00:00:00Z",
      "expires_at" => "2035-01-01T00:00:00Z",
      "revoked" => false
    }
    record = base.merge(overrides.transform_keys(&:to_s))
    TA.sign(record, key: key)
  end

  def approved_registry(entry = make_entry, now: NOW)
    registry = G::Registry.new(reviewer_keys: reviewer_keys, now: now)
    registry.add(entry)
    registry.approve("tenant_isolation", approval: signed_record(entry), rationale: "Reviewed against independent requirement")
    registry
  end

  def test_descriptive_observed_and_normative_are_separate_versions_and_states
    registry = G::Registry.new(reviewer_keys: reviewer_keys, now: NOW)
    descriptive = make_entry(kind: "descriptive", formal: "tenant_id != record.tenant_id")
    observed = make_entry(kind: "observed", formal: "tenant_id == record.tenant_id")
    normative = make_entry
    registry.add(descriptive)
    registry.add(observed)
    registry.add(normative)

    assert_equal 1, registry.entries("descriptive").length
    assert_equal 1, registry.entries("observed").length
    assert_equal 1, registry.entries("normative").length
    assert_equal "descriptive", registry.fetch(kind: "descriptive", id: "tenant_isolation")["state"]
    assert_equal "observed", registry.fetch(kind: "observed", id: "tenant_isolation")["state"]
    assert_equal "draft", registry.fetch(kind: "normative", id: "tenant_isolation")["state"]
    refute_equal G.formal_digest(descriptive), G.formal_digest(normative)
    refute_equal G.spec_content_digest(descriptive), G.spec_content_digest(normative)

    draft_usage = registry.verify("tenant_isolation")
    assert_equal "rejected", draft_usage["status"]
    assert_equal "normative_spec_draft", draft_usage["reason"]

    submitted = registry.submit_for_review("tenant_isolation")
    assert_equal "pending_review", submitted["state"]
    pending_usage = registry.verify("tenant_isolation")
    assert_equal "rejected", pending_usage["status"]
    assert_equal "normative_spec_pending_review", pending_usage["reason"]
  end

  def test_automatic_promotion_without_human_trusted_approval_is_rejected
    registry = G::Registry.new(reviewer_keys: reviewer_keys, now: NOW)
    entry = make_entry
    registry.add(entry)

    assert_raises(G::InvalidApproval) do
      registry.approve("tenant_isolation", approver: "fake-reviewer", rationale: "looks fine")
    end
    assert_raises(G::InvalidApproval) do
      registry.approve("tenant_isolation", approval: { "authenticated" => true, "reviewer" => "fake-reviewer", "reason" => "ok" },
                       rationale: "ok")
    end
    assert_raises(G::InvalidApproval) do
      registry.approve("tenant_isolation", approval: signed_record(entry, { "reviewer" => "fake-reviewer" }),
                       rationale: "Reviewed against independent requirement")
    end
    assert_raises(G::InvalidApproval) do
      registry.approve("tenant_isolation", approval: signed_record(entry, { "reviewer" => "ci" }),
                       rationale: "auto promote")
    end
    assert_raises(G::InvalidApproval) do
      registry.approve("tenant_isolation", approver: "ci", rationale: "auto promote")
    end
    assert_raises(G::InvalidApproval) do
      registry.approve(
        "tenant_isolation",
        approval: signed_record(entry, { "reviewer" => "observer" }, key: "neutral-gap29-observer-key-0002"),
        rationale: "Reviewed against independent requirement"
      )
    end
    assert_raises(G::InvalidApproval) do
      registry.approve("tenant_isolation", approval: signed_record(entry).merge("signature" => "0" * 64),
                       rationale: "Reviewed against independent requirement")
    end
    assert_equal "draft", registry.fetch(kind: "normative", id: "tenant_isolation")["state"]
  end

  def test_registration_rejects_missing_or_nonhuman_provenance_and_descriptive_cannot_be_approved
    registry = G::Registry.new(reviewer_keys: reviewer_keys, now: NOW)
    assert_raises(G::InvalidSpec) do
      registry.add(make_entry(kind: "normative", provenance: {}))
    end
    assert_raises(G::InvalidSpec) do
      registry.add(make_entry(kind: "normative",
                              provenance: { "kind" => "implementation_derivation", "source" => "auto extraction" }))
    end
    assert_raises(G::InvalidSpec) do
      registry.add(make_entry(kind: "observed",
                              provenance: { "kind" => "human_requirement", "source" => "wrong kind" }))
    end

    descriptive = make_entry(kind: "descriptive")
    registry.add(descriptive)
    assert_raises(G::InvalidSpec) do
      registry.approve("tenant_isolation", approval: signed_record(descriptive),
                       rationale: "Reviewed against independent requirement")
    end
    assert_raises(G::InvalidApproval) do
      G.approve_entry(descriptive, approval: signed_record(descriptive),
                      rationale: "Reviewed against independent requirement",
                      reviewer_keys: reviewer_keys, now: NOW)
    end
    assert_equal "descriptive", registry.fetch(kind: "descriptive", id: "tenant_isolation")["state"]
    assert_nil registry.fetch(kind: "normative", id: "tenant_isolation")
  end

  def test_normative_change_expires_old_approval_and_pending_new_version_needs_review
    registry = approved_registry(make_entry)
    new_entry = make_entry(version: "2.0.0", formal: "tenant_id == record.tenant_id && active")
    registry.add(new_entry)

    old_record = registry.fetch(kind: "normative", id: "tenant_isolation", version: "1.0.0")
    assert_equal "expired", old_record["state"]
    assert_equal "normative_changed", old_record["expiration_reason"]
    old_usage = registry.verify("tenant_isolation", version: "1.0.0")
    assert_equal "rejected", old_usage["status"]
    assert_equal "normative_spec_expired", old_usage["reason"]

    new_record = registry.fetch(kind: "normative", id: "tenant_isolation", version: "2.0.0")
    assert_equal "draft", new_record["state"]
    assert_equal "needs_review", registry.report["status"]
    draft_usage = registry.verify("tenant_isolation", version: "2.0.0")
    assert_equal "rejected", draft_usage["status"]
    assert_equal "normative_spec_draft", draft_usage["reason"]

    registry.submit_for_review("tenant_isolation", version: "2.0.0")
    pending_usage = registry.verify("tenant_isolation", version: "2.0.0")
    assert_equal "rejected", pending_usage["status"]
    assert_equal "normative_spec_pending_review", pending_usage["reason"]
  end

  def test_authorized_exact_version_approval_and_reuse_rejection
    registry = G::Registry.new(reviewer_keys: reviewer_keys, now: NOW)
    entry = make_entry
    registry.add(entry)
    approved = registry.approve(
      "tenant_isolation", approval: signed_record(entry),
      rationale: "Reviewed against independent requirement"
    )

    assert_equal "approved", approved["state"]
    assert_equal "reviewer", approved.dig("approval_snapshot", "reviewer")
    assert_equal "appr-gap29-1", approved.dig("approval_snapshot", "approval_id")
    assert_equal G.formal_digest(entry), approved.dig("approval_snapshot", "formal_sha256")
    assert_equal G.natural_language_digest(entry), approved.dig("approval_snapshot", "natural_language_sha256")

    good = registry.verify(
      "tenant_isolation",
      observed_expression: "tenant_id == record.tenant_id",
      comparator: ->(_entry, _expression) { { "status" => "equivalent", "method" => "quint", "domain_size" => 2 } }
    )
    assert_equal "verified", good["status"]
    assert_equal true, good["valid"]

    version_two = make_entry(version: "2.0.0", formal: "tenant_id == record.tenant_id || true")
    registry.add(version_two)
    assert_raises(G::InvalidApproval) do
      registry.approve("tenant_isolation", version: "2.0.0", approval: signed_record(entry),
                       rationale: "Reviewed against independent requirement")
    end
    assert_raises(G::InvalidSpec) do
      registry.approve(version_two.merge("id" => "other_rule"), approval: signed_record(entry),
                       rationale: "Reviewed against independent requirement")
    end
  end

  def test_post_approval_expression_or_natural_language_change_and_old_approval_reuse_are_rejected
    entry = make_entry
    registry = approved_registry(entry)

    assert_raises(G::InvalidSpec) do
      registry.add(make_entry(formal: "tenant_id == record.tenant_id || true"))
    end
    assert_raises(G::InvalidSpec) do
      registry.add(make_entry(natural: "Any request may read any tenant's records."))
    end

    altered_formal = entry.merge("formal" => { "expression" => "tenant_id == record.tenant_id || true" })
    assert_raises(G::InvalidApproval) do
      G.approve_entry(altered_formal, approval: signed_record(entry),
                      rationale: "Reviewed against independent requirement",
                      reviewer_keys: reviewer_keys, now: NOW)
    end
    altered_natural = entry.merge("natural_language" => { "text" => "Any request may read any tenant's records." })
    assert_raises(G::InvalidApproval) do
      G.approve_entry(altered_natural, approval: signed_record(entry),
                      rationale: "Reviewed against independent requirement",
                      reviewer_keys: reviewer_keys, now: NOW)
    end
    assert_equal "approved", registry.fetch(kind: "normative", id: "tenant_isolation")["state"]
  end

  def test_code_dependency_contract_and_deadline_changes_auto_expire_and_invalidate_usage
    G::CHANGE_DIMENSIONS.each do |dimension|
      registry = approved_registry
      context = {
        dimension => dimension == "deadline" ? "2031-01-01T00:00:00Z" : G.normalize_digest("#{dimension}-v2")
      }
      registry.refresh!(context: context)
      stored = registry.fetch(kind: "normative", id: "tenant_isolation")
      assert_equal "expired", stored["state"], "dimension #{dimension} must expire approved normative spec"
      assert_equal "#{dimension}_changed", stored["expiration_reason"]

      result = registry.verify("tenant_isolation", context: context)
      assert_equal "rejected", result["status"], "expired spec must fail verification for #{dimension}"
      assert_equal "normative_spec_expired", result["reason"]
      assert_equal false, result["valid"]
    end
  end

  def test_expired_deadline_without_context_and_revocation_fail_verification
    later = Time.iso8601("2031-01-01T00:00:00Z")
    registry = approved_registry(make_entry, now: later)
    usage = registry.verify("tenant_isolation")
    assert_equal "rejected", usage["status"]
    assert_equal "normative_spec_expired", usage["reason"]

    revoked_registry = approved_registry
    revoked_registry.revoke("tenant_isolation", reason: "human reviewer revoked approval")
    revoked_usage = revoked_registry.verify("tenant_isolation")
    assert_equal "rejected", revoked_usage["status"]
    assert_equal "normative_spec_revoked", revoked_usage["reason"]

    denied_registry = G::Registry.new(
      reviewer_keys: reviewer_keys, revoked_approval_ids: ["appr-gap29-1"], now: NOW
    )
    denied_registry.add(make_entry)
    assert_raises(G::InvalidApproval) do
      denied_registry.approve("tenant_isolation", approval: signed_record(make_entry),
                              rationale: "Reviewed against independent requirement")
    end
  end

  def test_unfinished_unknown_timeout_empty_domain_comparisons_are_not_approved_equivalence
    registry = approved_registry
    cases = [
      { "status" => "unknown", "method" => "smt" },
      { "status" => "timeout", "method" => "smt" },
      { "status" => "not_run", "method" => "quint" },
      { "status" => "equivalent", "method" => "smt", "domain_size" => 0 },
      { "status" => "equivalent", "method" => "finite_enumeration", "domain_size" => 4 },
      { "status" => "equivalent" }
    ]
    cases.each do |comparison_result|
      outcome = registry.verify(
        "tenant_isolation",
        observed_expression: "tenant_id == record.tenant_id",
        comparator: ->(_entry, _expression) { comparison_result }
      )
      refute_equal "verified", outcome["status"], comparison_result.inspect
      assert_equal false, outcome["valid"], comparison_result.inspect
    end

    need_review = registry.verify(
      "tenant_isolation",
      observed_expression: "tenant_id == record.tenant_id",
      comparator: ->(_entry, _expression) { { "status" => "unknown", "method" => "smt" } }
    )
    assert_equal "needs_review", need_review["status"]

    difference = registry.verify(
      "tenant_isolation",
      observed_expression: "tenant_id != record.tenant_id",
      comparator: ->(_entry, _expression) { { "status" => "differences_found", "method" => "smt" } }
    )
    assert_equal "rejected", difference["status"]
    assert_equal "approved", registry.fetch(kind: "normative", id: "tenant_isolation")["state"]
  end

  def test_report_keeps_normative_state_and_cli_self_check_passes
    registry = approved_registry
    report = registry.report
    assert_equal "approved", report["status"]
    assert_equal G::WORK_IDS.sort, report["work_ids"].sort
    assert_equal "approved", report["normative_versions"].first["state"]
    assert_equal 1, report["descriptive_versions"].length if report["descriptive_versions"].any?

    output, error_output, process_status = Open3.capture3(RbConfig.ruby, CLI, "self-check", chdir: ROOT)
    assert_equal 0, process_status.exitstatus, "self-check failed: #{output}\n#{error_output}"
    parsed = JSON.parse(output)
    assert_equal "passed", parsed.fetch("status")
    assert_equal 29, parsed.fetch("issue_id")
  end

  def test_gap_29_evidence_record_not_run_or_executed
    path = File.join(ROOT, "rails_formal/evidence/gap_29_evidence.json")
    assert File.file?(path)
    document = JSON.parse(File.read(path, encoding: "utf-8"))
    assert_equal 29, document.fetch("issue_id")
    assert_equal G::WORK_IDS.sort, document.fetch("work_ids").sort
    assert_equal false, document.dig("shared_files_modified", "value")
    assert_includes %w[not_run verified_locally_pending_clean_checkout_and_independent_review verified], document.fetch("status")

    G::WORK_IDS.each do |work_id|
      criterion = document.dig("criteria", work_id)
      refute_nil criterion, "missing criterion #{work_id}"
      assert_equal work_id, criterion.fetch("work_id")
      refute_empty criterion.fetch("implemented")
    end

    commands = document.fetch("commands")
    refute_empty commands
    commands.each do |command|
      if command.fetch("status") == "not_run"
        assert_nil command["exit_code"], command.inspect
      else
        assert_equal 0, command["exit_code"], command.inspect
      end
    end
  end
end
