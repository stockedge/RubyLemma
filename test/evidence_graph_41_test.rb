# frozen_string_literal: true

require "digest"
require "json"
require "minitest/autorun"
require "time"
require_relative "../lib/rails_formal/spec_views"

class EvidenceGraph41Test < Minitest::Test
  V = RailsFormal::SpecViews
  ROOT = File.expand_path("..", __dir__)

  KEY = "evidence-graph-41-test-reviewer-key-2026"
  NOW = Time.utc(2026, 12, 14, 0, 0, 0)

  def reviewer_keys
    {
      "review-board" => {
        "key" => KEY,
        "key_id" => "rb-key-1",
        "authority" => ["approve_spec"],
        "scope" => ["*"],
        "active" => true
      }
    }
  end

  def sha_of(rel_path)
    Digest::SHA256.file(File.join(ROOT, rel_path)).hexdigest
  end

  def sign_approval(id:, version: "1.0.0", sha256:, approval_id: "appr-#{id}", reason: "approved by board", revoked: false)
    RailsFormal::TrustedApproval.sign(
      {
        "approval_id" => approval_id,
        "kind" => RailsFormal::TrustedApproval::APPROVAL_KIND,
        "reviewer" => "review-board",
        "requirement_id" => id,
        "version" => version,
        "sha256" => sha256,
        "reason" => reason,
        "scope" => id,
        "revoked" => revoked,
        "issued_at" => (NOW - 3600).iso8601,
        "expires_at" => (NOW + 86_400).iso8601
      },
      key: KEY
    )
  end

  def test_counterexample_a_cross_section_same_local_id_resolves_by_type_and_rejects_type_mismatch
    req_path = "test/fixtures/spec_views/provenance/requirement.md"
    spec_path = "test/fixtures/spec_views/provenance/spec.policy"
    proof_path = "test/fixtures/spec_views/provenance/proof.lean"

    # requirements has id="X", proofs ALSO has id="X".
    # spec:S has requirement_ids: ["X"] — MUST resolve to requirement:X, NEVER proof:X!
    provenance = {
      "requirements" => [{
        "id" => "X",
        "statement" => "balance non-negative",
        "version" => "1.0.0",
        "path" => req_path,
        "sha256" => sha_of(req_path),
        "approval_record" => sign_approval(id: "X", sha256: sha_of(req_path))
      }],
      "specs" => [{
        "id" => "S",
        "property_id" => "balance_prop",
        "requirement_ids" => ["X"],
        "version" => "1.0.0",
        "path" => spec_path,
        "sha256" => sha_of(spec_path)
      }],
      "proofs" => [{
        "id" => "X",
        "spec_ids" => ["S"],
        "target_property" => "balance_prop",
        "lean_verified" => true,
        "version" => "1.0.0",
        "path" => proof_path,
        "sha256" => sha_of(proof_path)
      }]
    }
    graph = V::ProvenanceGraph.new(root: ROOT, provenance: provenance, reviewer_keys: reviewer_keys, now: NOW).to_h
    assert_equal "valid", graph.fetch("status")
    spec_edge = graph.fetch("edges").find { |e| e["from"] == "spec:S" }
    assert_equal "requirement:X", spec_edge.fetch("to"), "spec:S must resolve to requirement:X, not proof:X"
    proof_edge = graph.fetch("edges").find { |e| e["from"] == "proof:X" }
    assert_equal "spec:S", proof_edge.fetch("to")
    assert_equal "verified_support", proof_edge.fetch("support_status")

    # Explicit type-mismatched reference: spec:S referencing "proof:X" in requirement_ids -> INVALID!
    provenance["specs"].first["requirement_ids"] = ["proof:X"]
    bad = V::ProvenanceGraph.new(root: ROOT, provenance: provenance, reviewer_keys: reviewer_keys, now: NOW).to_h
    assert_equal "invalid", bad.fetch("status")
    refute_empty bad.fetch("type_mismatched_edges")
    assert_equal "proof", bad.fetch("type_mismatched_edges").first.fetch("actual_target_kind")
  end

  def test_counterexample_b_duplicate_and_conflicting_nodes_in_same_section_are_rejected
    req_path = "test/fixtures/spec_views/provenance/requirement.md"
    provenance = {
      "requirements" => [
        {
          "id" => "R1",
          "statement" => "statement A",
          "version" => "1.0.0",
          "path" => req_path,
          "sha256" => sha_of(req_path),
          "approval_record" => sign_approval(id: "R1", sha256: sha_of(req_path))
        },
        {
          "id" => "R1",
          "statement" => "conflicting statement B",
          "version" => "1.0.0",
          "path" => req_path,
          "sha256" => sha_of(req_path),
          "approved" => false
        }
      ]
    }
    graph = V::ProvenanceGraph.new(root: ROOT, provenance: provenance, reviewer_keys: reviewer_keys, now: NOW).to_h
    assert_equal "invalid", graph.fetch("status")
    assert_equal 1, graph.fetch("duplicate_nodes").length
    assert_equal "requirement:R1", graph.fetch("duplicate_nodes").first.fetch("id")
    # Both nodes are preserved (NOT silently dropped by uniq!)
    assert_equal 2, graph.fetch("nodes").count { |n| n["id"] == "requirement:R1" }
  end

  def test_counterexample_c_external_unverified_proof_and_self_declared_approval_rejected
    req_path = "test/fixtures/spec_views/provenance/requirement.md"
    spec_path = "test/fixtures/spec_views/provenance/spec.policy"
    provenance = {
      "requirements" => [{
        "id" => "R1",
        "statement" => "self-declared approved requirement",
        "intent_kind" => "approved",
        "approved" => true,
        "approver" => "arbitrary-self-declared-approver",
        "version" => "1.0.0",
        "path" => req_path,
        "sha256" => sha_of(req_path)
      }],
      "specs" => [{
        "id" => "S1",
        "requirement_ids" => ["R1"],
        "version" => "1.0.0",
        "path" => spec_path,
        "sha256" => sha_of(spec_path)
      }],
      "proofs" => [{
        "id" => "P1",
        "spec_ids" => ["S1"],
        "path" => "external:https://example.invalid/unverified_proof.lean",
        "version" => "1.0.0"
      }]
    }
    graph = V::ProvenanceGraph.new(root: ROOT, provenance: provenance, reviewer_keys: reviewer_keys, now: NOW).to_h
    refute_equal "valid", graph.fetch("status")
    assert_equal "needs_review", graph.fetch("status")
    assert_empty graph.fetch("approved_intent"), "self-declared approved=true must never enter approved_intent"
    assert_includes graph.fetch("unverified_approvals"), "requirement:R1"
    assert_includes graph.fetch("external_nodes"), "proof:P1"
    proof_node = graph.fetch("nodes").find { |n| n["id"] == "proof:P1" }
    assert_equal "external", proof_node.fetch("status")
    assert_equal "unverified", proof_node.fetch("verification_status")
  end

  def test_counterexample_d_unrelated_file_with_valid_hash_is_mismatched_or_declared_only
    req_path = "test/fixtures/spec_views/provenance/requirement.md"
    spec_path = "test/fixtures/spec_views/provenance/spec.policy"
    unrelated_path = "ISSUE_RESOLUTION_GOAL.md"

    # Case 1: Proof binds to a different property than the linked spec -> mismatched_support -> INVALID
    provenance = {
      "requirements" => [{
        "id" => "R1",
        "statement" => "leave balance",
        "version" => "1.0.0",
        "path" => req_path,
        "sha256" => sha_of(req_path),
        "approval_record" => sign_approval(id: "R1", sha256: sha_of(req_path))
      }],
      "specs" => [{
        "id" => "S1",
        "property_id" => "leave_balance_prop",
        "requirement_ids" => ["R1"],
        "version" => "1.0.0",
        "path" => spec_path,
        "sha256" => sha_of(spec_path)
      }],
      "proofs" => [{
        "id" => "P1",
        "spec_ids" => ["S1"],
        "target_property" => "unrelated_other_prop",
        "path" => unrelated_path,
        "sha256" => sha_of(unrelated_path),
        "version" => "1.0.0"
      }]
    }
    graph = V::ProvenanceGraph.new(root: ROOT, provenance: provenance, reviewer_keys: reviewer_keys, now: NOW).to_h
    assert_equal "invalid", graph.fetch("status")
    refute_empty graph.fetch("mismatched_support")
    edge = graph.fetch("edges").find { |e| e["from"] == "proof:P1" }
    assert_equal "mismatched_subject", edge.fetch("support_status")

    # Case 2: Valid file hash with NO semantic binding/attestation -> declared_only (NEVER verified_support!)
    provenance["proofs"].first.delete("target_property")
    declared_graph = V::ProvenanceGraph.new(root: ROOT, provenance: provenance, reviewer_keys: reviewer_keys, now: NOW).to_h
    edge2 = declared_graph.fetch("edges").find { |e| e["from"] == "proof:P1" }
    assert_equal "declared", edge2.fetch("link_status")
    assert_equal "declared_only", edge2.fetch("support_status")
  end

  def test_approval_revocation_staleness_and_bidirectional_edge_id_preservation
    req_path = "test/fixtures/spec_views/provenance/requirement.md"
    spec_path = "test/fixtures/spec_views/provenance/spec.policy"

    # 1. Revoked approval -> invalid
    revoked_prov = {
      "requirements" => [{
        "id" => "R1",
        "statement" => "revoked req",
        "version" => "1.0.0",
        "path" => req_path,
        "sha256" => sha_of(req_path),
        "approval_record" => sign_approval(id: "R1", sha256: sha_of(req_path), approval_id: "appr-revoked-1")
      }]
    }
    rev_graph = V::ProvenanceGraph.new(
      root: ROOT, provenance: revoked_prov, reviewer_keys: reviewer_keys,
      revoked_approval_ids: ["appr-revoked-1"], now: NOW
    ).to_h
    assert_equal "invalid", rev_graph.fetch("status")
    assert_includes rev_graph.fetch("revoked_approvals"), "requirement:R1"
    assert_empty rev_graph.fetch("approved_intent")

    # 2. Stale approval (version changed after signing) -> needs_review
    stale_prov = {
      "requirements" => [{
        "id" => "R1",
        "statement" => "updated req",
        "version" => "2.0.0",
        "path" => req_path,
        "sha256" => sha_of(req_path),
        "approval_record" => sign_approval(id: "R1", version: "1.0.0", sha256: sha_of(req_path))
      }]
    }
    stale_graph = V::ProvenanceGraph.new(root: ROOT, provenance: stale_prov, reviewer_keys: reviewer_keys, now: NOW).to_h
    assert_equal "needs_review", stale_graph.fetch("status")
    assert_includes stale_graph.fetch("stale_approvals"), "requirement:R1"
    assert_empty stale_graph.fetch("approved_intent")

    # 3. Path traversal outside repo root -> invalid_path -> invalid
    escape_prov = {
      "specs" => [{
        "id" => "S1",
        "path" => "../../outside_repo.txt",
        "sha256" => "a" * 64
      }]
    }
    esc_graph = V::ProvenanceGraph.new(root: ROOT, provenance: escape_prov, reviewer_keys: reviewer_keys, now: NOW).to_h
    assert_equal "invalid", esc_graph.fetch("status")
    assert_equal "invalid_path", esc_graph.fetch("nodes").first.fetch("status")

    # 4. Bidirectional edges preserve identical edge_id
    valid_prov = {
      "requirements" => [{
        "id" => "R1",
        "statement" => "valid req",
        "version" => "1.0.0",
        "path" => req_path,
        "sha256" => sha_of(req_path),
        "approval_record" => sign_approval(id: "R1", sha256: sha_of(req_path))
      }],
      "specs" => [{
        "id" => "S1",
        "requirement_ids" => ["R1"],
        "version" => "1.0.0",
        "path" => spec_path,
        "sha256" => sha_of(spec_path)
      }]
    }
    g = V::ProvenanceGraph.new(root: ROOT, provenance: valid_prov, reviewer_keys: reviewer_keys, now: NOW).to_h
    assert_equal "valid", g.fetch("status")
    fwd_ids = g.fetch("forward_edges").map { |e| e.fetch("edge_id") }
    bwd_ids = g.fetch("backward_edges").map { |e| e.fetch("edge_id") }
    assert_equal fwd_ids, bwd_ids
    refute_empty fwd_ids
  end
end
