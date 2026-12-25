# frozen_string_literal: true

require "digest"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "time"
require "tmpdir"
require_relative "../lib/rails_formal/spec_views"

class RuleEvidenceGraphRF41W1Test < Minitest::Test
  V = RailsFormal::SpecViews
  ROOT = File.expand_path("..", __dir__)
  FIXTURE = "test/fixtures/rule_evidence_graph"
  KEY = "rf41-w1-neutral-reviewer-key-2026"
  NOW = Time.utc(2026, 12, 15, 0, 0, 0)

  def reviewer_keys(authority: ["approve_spec"], scope: ["*"])
    {
      "review-board" => {
        "key" => KEY,
        "key_id" => "rf41-key-1",
        "authority" => authority,
        "scope" => scope,
        "active" => true
      }
    }
  end

  def sha_of(rel_path)
    Digest::SHA256.file(File.join(ROOT, rel_path)).hexdigest
  end

  def sign_approval(subject:, version:, sha256:, approval_id:, rule_id: nil, property_id: nil,
                    reason: "approved neutral fixture", scope: nil)
    record = {
      "approval_id" => approval_id,
      "kind" => RailsFormal::TrustedApproval::APPROVAL_KIND,
      "reviewer" => "review-board",
      "subject" => subject,
      "version" => version,
      "sha256" => sha256,
      "reason" => reason,
      "scope" => scope || subject,
      "issued_at" => (NOW - 3600).iso8601,
      "expires_at" => (NOW + 86_400).iso8601
    }
    record["rule_id"] = rule_id if rule_id
    record["property_id"] = property_id if property_id
    RailsFormal::TrustedApproval.sign(record, key: KEY)
  end

  def base_document
    rule_path = "#{FIXTURE}/business_rule.md"
    spec_path = "#{FIXTURE}/approved_spec.policy"
    code_path = "#{FIXTURE}/implementation.rb"
    rspec_path = "#{FIXTURE}/rspec_test.rb"
    quint_path = "#{FIXTURE}/model.qnt"
    lean_path = "#{FIXTURE}/proof.lean"
    counterexample_path = "#{FIXTURE}/counterexample.json"
    {
      "schema_version" => 3,
      "graph_version" => "2026-12-15-rf41-w1",
      "business_rules" => [{
        "id" => "BR1",
        "statement" => "used leave must not exceed annual total",
        "version" => "1.5.0",
        "path" => rule_path,
        "sha256" => sha_of(rule_path),
        "dependencies" => ["DEP1"],
        "assumption_ids" => ["A1"],
        "approval_record" => sign_approval(
          subject: "BR1", rule_id: "BR1", version: "1.5.0",
          sha256: sha_of(rule_path), approval_id: "approval-rule-BR1"
        )
      }],
      "approved_specs" => [{
        "id" => "AS1",
        "label" => "within_balance approved specification",
        "rule_ids" => ["BR1"],
        "property_id" => "within_balance",
        "version" => "2.0.0",
        "path" => spec_path,
        "sha256" => sha_of(spec_path),
        "approval_record" => sign_approval(
          subject: "AS1", rule_id: "BR1", property_id: "within_balance",
          version: "2.0.0", sha256: sha_of(spec_path),
          approval_id: "approval-spec-AS1"
        )
      }],
      "code" => [{
        "id" => "C1",
        "spec_ids" => ["AS1"],
        "version" => "1.0.0",
        "path" => code_path,
        "sha256" => sha_of(code_path),
        "source_span" => { "start_line" => 4, "end_line" => 6 }
      }],
      "rspec" => [{
        "id" => "RS1",
        "spec_ids" => ["AS1"],
        "code_ids" => ["C1"],
        "assumption_ids" => ["A1"],
        "version" => "1.0.0",
        "path" => rspec_path,
        "sha256" => sha_of(rspec_path)
      }],
      "quint" => [{
        "id" => "Q1",
        "spec_ids" => ["AS1"],
        "assumption_ids" => ["A1"],
        "dependency_ids" => ["DEP1"],
        "version" => "1.0.0",
        "path" => quint_path,
        "sha256" => sha_of(quint_path),
        "verification_scope" => "model_fixture_only"
      }],
      "lean" => [{
        "id" => "L1",
        "spec_ids" => ["AS1"],
        "assumption_ids" => ["A1"],
        "target_property" => "within_balance",
        "theorem_name" => "rule_evidence_graph_within_balance",
        "version" => "1.0.0",
        "path" => lean_path,
        "sha256" => sha_of(lean_path),
        "verification_scope" => "fixture_only_not_imported"
      }],
      "counterexamples" => [{
        "id" => "X1",
        "rule_ids" => ["BR1"],
        "spec_ids" => ["AS1"],
        "version" => "1.0.0",
        "path" => counterexample_path,
        "sha256" => sha_of(counterexample_path)
      }],
      "assumptions" => [{
        "id" => "A1",
        "statement" => "annual total is a nonnegative integer",
        "version" => "1.0.0"
      }],
      "dependencies" => [{
        "id" => "DEP1",
        "label" => "neutral leave policy version",
        "version" => "1.0.0"
      }],
      "contradictions" => []
    }
  end

  def build(document, keys: reviewer_keys, revoked: [])
    V::ProvenanceGraph.new(
      root: ROOT, provenance: document, reviewer_keys: keys,
      revoked_approval_ids: revoked, now: NOW
    )
  end

  def test_w1_versioned_graph_covers_business_rule_to_approved_spec_and_all_evidence_kinds
    document = base_document
    graph_obj = build(document)
    graph = graph_obj.to_h

    assert_equal 3, graph.fetch("schema_version")
    assert_equal "2026-12-15-rf41-w1", graph.fetch("graph_version")
    assert_match(/\A[0-9a-f]{64}\z/, graph.fetch("graph_digest"))
    assert_equal "valid", graph.fetch("status"), graph.fetch("stale_links").inspect

    kinds = graph.fetch("nodes").map { |node| node.fetch("kind") }.uniq.sort
    assert_equal %w[
      approved_spec assumption business_rule code counterexample dependency lean quint rspec
    ], kinds
    assert_includes graph.fetch("approved_intent"), "business_rule:BR1"
    assert_includes graph.fetch("approved_intent"), "approved_spec:AS1"

    assert_edge = lambda do |from, to|
      graph.fetch("edges").any? { |edge| edge["from"] == from && edge["to"] == to }
    end
    assert_edge.call("approved_spec:AS1", "business_rule:BR1")
    assert_edge.call("code:C1", "approved_spec:AS1")
    assert_edge.call("rspec:RS1", "approved_spec:AS1")
    assert_edge.call("rspec:RS1", "code:C1")
    assert_edge.call("quint:Q1", "approved_spec:AS1")
    assert_edge.call("quint:Q1", "dependency:DEP1")
    assert_edge.call("lean:L1", "approved_spec:AS1")
    assert_edge.call("counterexample:X1", "business_rule:BR1")
    assert_edge.call("business_rule:BR1", "dependency:DEP1")
    assert_edge.call("business_rule:BR1", "assumption:A1")

    code = graph.fetch("nodes").find { |node| node["id"] == "code:C1" }
    assert_equal({ "start_line" => 4, "end_line" => 6 }, code.fetch("source_span"))
    assert_equal sha_of("#{FIXTURE}/implementation.rb"), code.fetch("hash")
    assert_equal "declared", graph.fetch("nodes").find { |node| node["id"] == "assumption:A1" }.fetch("status")
    assert(graph.fetch("assumptions").any? { |row| row["node"] == "assumption:A1" })

    # Counterexample and Lean fixture are present artifacts, not silently promoted to verified support.
    lean_edge = graph.fetch("edges").find { |edge| edge["from"] == "lean:L1" }
    assert_equal "declared", lean_edge.fetch("link_status")
    assert_equal "declared_only", lean_edge.fetch("support_status")

    assert_equal graph.fetch("forward_edges").map { |edge| edge.fetch("edge_id") },
                 graph.fetch("backward_edges").map { |edge| edge.fetch("edge_id") }

    trace = graph_obj.trace("business_rule:BR1")
    %w[approved_spec:AS1 code:C1 rspec:RS1 quint:Q1 lean:L1 counterexample:X1].each do |node_id|
      assert_includes trace.fetch("upstream"), node_id
    end

    same = build(Marshal.load(Marshal.dump(document))).to_h
    assert_equal graph.fetch("graph_digest"), same.fetch("graph_digest")

    changed = base_document
    changed["business_rules"].first["statement"] = "changed neutral statement"
    refute_equal graph.fetch("graph_digest"), build(changed).to_h.fetch("graph_digest")
  end

  def test_w1_rejects_duplicate_ambiguous_and_type_mismatched_nodes_and_edges
    duplicate = base_document
    duplicate["approved_specs"] << duplicate["approved_specs"].first.merge("version" => "9.9.9")
    graph = build(duplicate).to_h
    assert_equal "invalid", graph.fetch("status")
    refute_empty graph.fetch("duplicate_nodes")
    assert_equal "approved_spec:AS1", graph.fetch("duplicate_nodes").first.fetch("id")
    assert_equal 2, graph.fetch("nodes").count { |node| node["id"] == "approved_spec:AS1" }

    mismatched = base_document
    mismatched["approved_specs"].first["rule_ids"] = ["lean:L1"]
    graph = build(mismatched).to_h
    assert_equal "invalid", graph.fetch("status")
    refute_empty graph.fetch("type_mismatched_edges")
    assert_equal "lean", graph.fetch("type_mismatched_edges").first.fetch("actual_target_kind")

    ambiguous = {
      "schema_version" => 3,
      "tests" => [{ "id" => "T1", "path" => "#{FIXTURE}/rspec_test.rb", "sha256" => sha_of("#{FIXTURE}/rspec_test.rb") }],
      "rspec" => [{ "id" => "T1", "path" => "#{FIXTURE}/rspec_test.rb", "sha256" => sha_of("#{FIXTURE}/rspec_test.rb") }],
      "code" => [{
        "id" => "C1", "test_ids" => ["T1"], "path" => "#{FIXTURE}/implementation.rb",
        "sha256" => sha_of("#{FIXTURE}/implementation.rb")
      }]
    }
    graph = build(ambiguous).to_h
    assert_equal "invalid", graph.fetch("status")
    refute_empty graph.fetch("ambiguous_references")

    cyclic = base_document
    cyclic["business_rules"].first["dependencies"] = ["BR1"]
    graph = build(cyclic).to_h
    assert_equal "invalid", graph.fetch("status")
    refute_empty graph.fetch("self_loops")
  end

  def test_w1_approval_binding_covers_self_declared_revoked_stale_authority_and_reuse
    self_declared = base_document
    self_declared["approved_specs"].first.delete("approval_record")
    self_declared["approved_specs"].first["approved"] = true
    self_declared["approved_specs"].first["intent_kind"] = "approved"
    self_declared["approved_specs"].first["approver"] = "arbitrary-self-declared"
    graph = build(self_declared).to_h
    assert_equal "needs_review", graph.fetch("status")
    refute_includes graph.fetch("approved_intent"), "approved_spec:AS1"
    assert_includes graph.fetch("unverified_approvals"), "approved_spec:AS1"

    wrong_authority = build(base_document, keys: reviewer_keys(authority: ["read_only"])).to_h
    assert_equal "needs_review", wrong_authority.fetch("status")
    assert_includes wrong_authority.fetch("unverified_approvals"), "approved_spec:AS1"
    refute_includes wrong_authority.fetch("approved_intent"), "approved_spec:AS1"

    revoked = build(base_document, revoked: ["approval-spec-AS1"]).to_h
    assert_equal "invalid", revoked.fetch("status")
    assert_includes revoked.fetch("revoked_approvals"), "approved_spec:AS1"
    refute_includes revoked.fetch("approved_intent"), "approved_spec:AS1"

    stale = base_document
    stale["approved_specs"].first["version"] = "3.0.0"
    graph = build(stale).to_h
    assert_equal "needs_review", graph.fetch("status")
    assert_includes graph.fetch("stale_approvals"), "approved_spec:AS1"
    refute_includes graph.fetch("approved_intent"), "approved_spec:AS1"

    reused = base_document
    reused["approved_specs"] << {
      "id" => "AS2",
      "rule_ids" => ["BR1"],
      "property_id" => "within_balance",
      "version" => "2.0.0",
      "path" => "#{FIXTURE}/approved_spec.policy",
      "sha256" => sha_of("#{FIXTURE}/approved_spec.policy"),
      "approval_record" => reused["approved_specs"].first["approval_record"]
    }
    graph = build(reused).to_h
    refute_equal "valid", graph.fetch("status")
    refute_includes graph.fetch("approved_intent"), "approved_spec:AS2"
  end

  def test_w1_detects_drift_and_unsupported_schema_version
    drift = base_document
    drift["code"].first["sha256"] = "0" * 64
    graph = build(drift).to_h
    assert_equal "needs_review", graph.fetch("status")
    assert_includes graph.fetch("drift"), "code:C1"
    refute_includes graph.fetch("approved_intent"), "code:C1"

    escape = base_document
    escape["code"].first["path"] = "../../outside.rb"
    graph = build(escape).to_h
    assert_equal "invalid", graph.fetch("status")
    assert_equal "invalid_path", graph.fetch("nodes").find { |node| node["id"] == "code:C1" }.fetch("status")

    unsupported = base_document
    unsupported["schema_version"] = 99
    graph = build(unsupported).to_h
    assert_equal "invalid", graph.fetch("status")
    refute_empty graph.fetch("unsupported_schema_versions")
  end

  def test_w1_provenance_cli_verifies_versioned_graph_and_strict_exit_codes
    Dir.mktmpdir do |dir|
      provenance_path = File.join(dir, "provenance.json")
      keys_path = File.join(dir, "reviewer_keys.json")
      File.write(provenance_path, JSON.pretty_generate(base_document))
      File.write(keys_path, JSON.pretty_generate(reviewer_keys))
      stdout, stderr, status = Open3.capture3(
        RbConfig.ruby, File.join(ROOT, "tools/spec_views.rb"), "provenance",
        "--provenance", provenance_path, "--root", ROOT,
        "--reviewer-keys", keys_path, "--now", NOW.iso8601, "--strict"
      )
      assert_equal 0, status.exitstatus, "#{stdout}\n#{stderr}"
      data = JSON.parse(stdout)
      assert_equal "valid", data.fetch("status")
      assert_equal "2026-12-15-rf41-w1", data.fetch("graph_version")

      self_declared = base_document
      self_declared["approved_specs"].first.delete("approval_record")
      self_declared["approved_specs"].first["approved"] = true
      File.write(provenance_path, JSON.pretty_generate(self_declared))
      _stdout, _stderr, status = Open3.capture3(
        RbConfig.ruby, File.join(ROOT, "tools/spec_views.rb"), "provenance",
        "--provenance", provenance_path, "--root", ROOT,
        "--reviewer-keys", keys_path, "--now", NOW.iso8601, "--strict"
      )
      refute_equal 0, status.exitstatus
    end
  end
end
