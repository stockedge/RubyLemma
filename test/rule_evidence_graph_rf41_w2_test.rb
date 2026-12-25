# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "time"
require "tmpdir"
require_relative "../lib/rails_formal/spec_views"
require_relative "../lib/rails_formal/evidence_graph_verifier"

class RuleEvidenceGraphRF41W2Test < Minitest::Test
  V = RailsFormal::SpecViews
  VF = RailsFormal::EvidenceGraphVerifier
  ROOT = File.expand_path("..", __dir__)
  FIXTURE = "test/fixtures/rule_evidence_graph"
  KEY = "rf41-w2-neutral-reviewer-key-2026"
  NOW = Time.utc(2026, 12, 15, 0, 0, 0)
  COMMIT = "a" * 40

  def reviewer_keys
    {
      "review-board" => {
        "key" => KEY,
        "key_id" => "rf41-w2-key-1",
        "authority" => ["approve_spec"],
        "scope" => ["*"],
        "active" => true
      }
    }
  end

  def sha_of(rel_path, root: ROOT)
    Digest::SHA256.file(File.join(root, rel_path)).hexdigest
  end

  def independent_span_digest(rel_path, root: ROOT)
    # Independent oracle: fixture implementation.rb lines 4..6 (def/body/end).
    lines = File.readlines(File.join(root, rel_path))
    Digest::SHA256.hexdigest(lines[3..5].join)
  end

  def sign_approval(subject:, version:, sha256:, approval_id:, rule_id: nil, property_id: nil)
    record = {
      "approval_id" => approval_id,
      "kind" => RailsFormal::TrustedApproval::APPROVAL_KIND,
      "reviewer" => "review-board",
      "subject" => subject,
      "version" => version,
      "sha256" => sha256,
      "reason" => "approved neutral fixture",
      "scope" => subject,
      "issued_at" => (NOW - 3600).iso8601,
      "expires_at" => (NOW + 86_400).iso8601
    }
    record["rule_id"] = rule_id if rule_id
    record["property_id"] = property_id if property_id
    RailsFormal::TrustedApproval.sign(record, key: KEY)
  end

  def base_document(root: ROOT)
    rule_path = "#{FIXTURE}/business_rule.md"
    spec_path = "#{FIXTURE}/approved_spec.policy"
    code_path = "#{FIXTURE}/implementation.rb"
    rspec_path = "#{FIXTURE}/rspec_test.rb"
    quint_path = "#{FIXTURE}/model.qnt"
    lean_path = "#{FIXTURE}/proof.lean"
    counterexample_path = "#{FIXTURE}/counterexample.json"
    {
      "schema_version" => 3,
      "graph_version" => "2026-12-15-rf41-w2",
      "business_rules" => [{
        "id" => "BR1",
        "statement" => "used leave must not exceed annual total",
        "version" => "1.5.0",
        "path" => rule_path,
        "sha256" => sha_of(rule_path, root: root),
        "dependencies" => ["DEP1"],
        "assumption_ids" => ["A1"],
        "approval_record" => sign_approval(
          subject: "BR1", rule_id: "BR1", version: "1.5.0",
          sha256: sha_of(rule_path, root: root), approval_id: "approval-rule-BR1"
        )
      }],
      "approved_specs" => [{
        "id" => "AS1",
        "label" => "within_balance approved specification",
        "rule_ids" => ["BR1"],
        "property_id" => "within_balance",
        "version" => "2.0.0",
        "path" => spec_path,
        "sha256" => sha_of(spec_path, root: root),
        "approval_record" => sign_approval(
          subject: "AS1", rule_id: "BR1", property_id: "within_balance",
          version: "2.0.0", sha256: sha_of(spec_path, root: root),
          approval_id: "approval-spec-AS1"
        )
      }],
      "code" => [{
        "id" => "C1",
        "spec_ids" => ["AS1"],
        "version" => "1.0.0",
        "path" => code_path,
        "sha256" => sha_of(code_path, root: root),
        "source_span" => { "start_line" => 4, "end_line" => 6 }
      }],
      "rspec" => [{
        "id" => "RS1",
        "spec_ids" => ["AS1"],
        "code_ids" => ["C1"],
        "assumption_ids" => ["A1"],
        "version" => "1.0.0",
        "path" => rspec_path,
        "sha256" => sha_of(rspec_path, root: root)
      }],
      "quint" => [{
        "id" => "Q1",
        "spec_ids" => ["AS1"],
        "assumption_ids" => ["A1"],
        "dependency_ids" => ["DEP1"],
        "version" => "1.0.0",
        "path" => quint_path,
        "sha256" => sha_of(quint_path, root: root),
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
        "sha256" => sha_of(lean_path, root: root),
        "verification_scope" => "fixture_only_not_imported"
      }],
      "counterexamples" => [{
        "id" => "X1",
        "rule_ids" => ["BR1"],
        "spec_ids" => ["AS1"],
        "version" => "1.0.0",
        "path" => counterexample_path,
        "sha256" => sha_of(counterexample_path, root: root)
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

  def with_commit_binding(document, commit: COMMIT)
    bound = Marshal.load(Marshal.dump(document))
    bound["commit"] = commit
    V::ProvenanceGraph::SECTIONS.each do |section|
      next unless bound[section].is_a?(Array)

      bound[section].each do |entry|
        next if entry["path"].nil? || entry["path"].to_s.strip.empty?

        entry["commit"] = commit
      end
    end
    bound
  end

  def build(document, root: ROOT, expected_commit: nil)
    V::ProvenanceGraph.new(
      root: root, provenance: document, reviewer_keys: reviewer_keys,
      now: NOW, expected_commit: expected_commit
    ).to_h
  end

  def verify(document, graph, root: ROOT, expected_commit: nil)
    VF.verify(
      root: root, provenance: document, graph: graph, reviewer_keys: reviewer_keys,
      now: NOW, expected_commit: expected_commit
    )
  end

  def graph_checks(report)
    report.fetch("checks").to_h { |row| [row.fetch("id"), row.fetch("status")] }
  end

  def test_w2_positive_graph_binds_commit_span_and_independent_verifier_agrees
    document = with_commit_binding(base_document)
    document["code"].first["source_span_sha256"] = independent_span_digest("#{FIXTURE}/implementation.rb")
    graph = build(document)

    assert_equal "valid", graph.fetch("status"), graph.fetch("source_span_issues").inspect
    assert_equal COMMIT, graph.fetch("target_commit")
    assert_empty graph.fetch("orphan_rules")
    assert_empty graph.fetch("different_commit_evidence")
    assert_empty graph.fetch("commit_unbound_nodes")
    assert_empty graph.fetch("source_span_drift")
    assert_empty graph.fetch("unsourced_edge_declarations")

    code = graph.fetch("nodes").find { |node| node["id"] == "code:C1" }
    assert_equal independent_span_digest("#{FIXTURE}/implementation.rb"), code.fetch("source_span_sha256")
    assert_equal "present", code.fetch("source_span_status")
    assert_equal "matched", code.fetch("commit_status")

    # Independent expected edge tuples, written explicitly rather than derived
    # from the generator implementation.
    expected_edges = [
      ["business_rule:BR1", "dependency:DEP1", "business_rule_dependency"],
      ["business_rule:BR1", "assumption:A1", "business_rule_assumption_id"],
      ["approved_spec:AS1", "business_rule:BR1", "approved_spec_rule_id"],
      ["code:C1", "approved_spec:AS1", "code_spec_id"],
      ["rspec:RS1", "approved_spec:AS1", "rspec_spec_id"],
      ["rspec:RS1", "code:C1", "rspec_code_id"],
      ["rspec:RS1", "assumption:A1", "rspec_assumption_id"],
      ["quint:Q1", "approved_spec:AS1", "quint_spec_id"],
      ["quint:Q1", "assumption:A1", "quint_assumption_id"],
      ["quint:Q1", "dependency:DEP1", "quint_dependency_id"],
      ["lean:L1", "approved_spec:AS1", "lean_spec_id"],
      ["lean:L1", "assumption:A1", "lean_assumption_id"],
      ["counterexample:X1", "business_rule:BR1", "counterexample_rule_id"],
      ["counterexample:X1", "approved_spec:AS1", "counterexample_spec_id"]
    ]
    actual_edges = graph.fetch("edges").map { |edge| [edge["from"], edge["to"], edge["kind"]] }
    assert_equal expected_edges.sort, actual_edges.sort
    assert_equal graph.fetch("forward_edges").map { |edge| edge["edge_id"] },
                 graph.fetch("backward_edges").map { |edge| edge["edge_id"] }

    lean_edge = graph.fetch("edges").find { |edge| edge["from"] == "lean:L1" }
    assert_equal "declared_only", lean_edge.fetch("support_status")
    assert_includes graph.fetch("unproven_links").map { |row| row["edge_id"] }, lean_edge.fetch("edge_id")
    assert_includes graph.fetch("limitations").join("\n"), "unproven_links"

    report = verify(document, graph)
    assert_equal "passed", report.fetch("status"), report.fetch("errors").inspect
    assert report.fetch("checks").all? { |row| row.fetch("status") == "passed" }
    assert_equal 3, report.dig("expected", "expected_schema_version")

    graph_schema = JSON.parse(File.read(File.join(ROOT, "rails_formal/schemas/provenance-graph.schema.json")))
    assert_empty graph_schema.fetch("required") - graph.keys
    verification_schema = JSON.parse(File.read(File.join(ROOT, "rails_formal/schemas/evidence-graph-verification.schema.json")))
    assert_empty verification_schema.fetch("required") - report.keys
  end

  def test_w2_detects_source_span_change_out_of_range_and_post_emission_file_change
    document = with_commit_binding(base_document)
    document["code"].first["source_span_sha256"] = independent_span_digest("#{FIXTURE}/implementation.rb")

    changed_span = Marshal.load(Marshal.dump(document))
    changed_span["code"].first["source_span"] = { "start_line" => 4, "end_line" => 5 }
    span_graph = build(changed_span)
    assert_equal "needs_review", span_graph.fetch("status")
    assert_includes span_graph.fetch("source_span_drift"), "code:C1"
    code = span_graph.fetch("nodes").find { |node| node["id"] == "code:C1" }
    assert_equal "mismatch", code.fetch("source_span_status")
    assert_equal "drift", code.fetch("status")
    assert_equal "passed", verify(changed_span, span_graph).fetch("status")

    out_of_range = Marshal.load(Marshal.dump(document))
    out_of_range["code"].first["source_span"] = { "start_line" => 4, "end_line" => 999 }
    range_graph = build(out_of_range)
    assert_equal "invalid", range_graph.fetch("status")
    assert(range_graph.fetch("source_span_issues").any? { |row| row["type"] == "invalid_span" })
    assert_equal "invalid_span", range_graph.fetch("nodes").find { |node| node["id"] == "code:C1" }.fetch("status")

    Dir.mktmpdir do |dir|
      copied_fixture = File.join(dir, FIXTURE)
      FileUtils.mkdir_p(File.dirname(copied_fixture))
      FileUtils.cp_r(File.join(ROOT, FIXTURE), copied_fixture)
      temp_document = with_commit_binding(base_document(root: dir))
      temp_document["code"].first["source_span_sha256"] = independent_span_digest("#{FIXTURE}/implementation.rb", root: dir)
      emitted = build(temp_document, root: dir)
      assert_equal "valid", emitted.fetch("status")
      assert_equal "passed", verify(temp_document, emitted, root: dir).fetch("status")

      # Change the source lines after the graph was emitted. Even if the
      # provenance still carries the old whole-file hash, the independent
      # verifier recomputes both file and span digests from disk.
      File.write(File.join(dir, FIXTURE, "implementation.rb"), "def within_balance?(used, total)\n  true\nend\n")
      failed = verify(temp_document, emitted, root: dir)
      assert_equal "failed", failed.fetch("status")
      assert_equal "failed", graph_checks(failed).fetch("file_hashes_and_source_spans")
    end
  end

  def test_w2_detects_orphan_rule_and_rejects_summary_only_edges
    orphan = {
      "schema_version" => 3,
      "business_rules" => [{
        "id" => "BR1",
        "statement" => "rule without specification, code, test, proof or counterexample",
        "version" => "1.0.0",
        "path" => "#{FIXTURE}/business_rule.md",
        "sha256" => sha_of("#{FIXTURE}/business_rule.md"),
        "dependencies" => ["DEP1"],
        "approval_record" => sign_approval(
          subject: "BR1", rule_id: "BR1", version: "1.0.0",
          sha256: sha_of("#{FIXTURE}/business_rule.md"), approval_id: "approval-orphan-BR1"
        )
      }],
      "dependencies" => [{ "id" => "DEP1", "label" => "dangling dependency", "version" => "1.0.0" }],
      "contradictions" => []
    }
    orphan_graph = build(orphan)
    assert_equal "needs_review", orphan_graph.fetch("status")
    assert_equal ["business_rule:BR1"], orphan_graph.fetch("orphan_rules")
    assert_equal "passed", verify(orphan, orphan_graph).fetch("status")

    document = with_commit_binding(base_document)
    document["code"].first["source_span_sha256"] = independent_span_digest("#{FIXTURE}/implementation.rb")
    document["edges"] = [
      { "from" => "business_rule:BR1", "to" => "lean:L1", "kind" => "summary_claim" }
    ]
    document["summary"] = {
      "text" => "prose summary",
      "edges" => [
        { "from" => "code:C1", "to" => "lean:L1", "kind" => "summary_code_lean" }
      ]
    }
    summary_graph = build(document)
    assert_equal "invalid", summary_graph.fetch("status")
    assert_equal 2, summary_graph.fetch("unsourced_edge_declarations").length
    refute(summary_graph.fetch("edges").any? { |edge| edge["kind"].start_with?("summary_") })

    clean_document = with_commit_binding(base_document)
    clean_document["code"].first["source_span_sha256"] = independent_span_digest("#{FIXTURE}/implementation.rb")
    clean_graph = build(clean_document)
    refute_equal summary_graph.fetch("graph_digest"), clean_graph.fetch("graph_digest")
  end

  def test_w2_detects_different_commit_evidence_and_unbound_commit
    document = with_commit_binding(base_document)
    document["code"].first["source_span_sha256"] = independent_span_digest("#{FIXTURE}/implementation.rb")
    wrong = Marshal.load(Marshal.dump(document))
    wrong["lean"].first["commit"] = "b" * 40
    wrong_graph = build(wrong)
    assert_equal "needs_review", wrong_graph.fetch("status")
    assert_equal ["lean:L1"], wrong_graph.fetch("different_commit_evidence").map { |row| row["id"] }
    lean = wrong_graph.fetch("nodes").find { |node| node["id"] == "lean:L1" }
    assert_equal "stale_commit", lean.fetch("status")
    assert_equal "unverified", lean.fetch("verification_status")
    assert_includes wrong_graph.fetch("stale_links"), "lean:L1"
    assert_equal "passed", verify(wrong, wrong_graph).fetch("status")

    unbound = Marshal.load(Marshal.dump(document))
    unbound["rspec"].first.delete("commit")
    unbound_graph = build(unbound)
    assert_equal "needs_review", unbound_graph.fetch("status")
    assert_equal ["rspec:RS1"], unbound_graph.fetch("commit_unbound_nodes")

    mismatch_expected = build(document, expected_commit: "c" * 40)
    assert_equal "invalid", mismatch_expected.fetch("status")
    refute_empty mismatch_expected.fetch("commit_binding_errors")
  end

  def test_w2_detects_cyclic_evidence_and_unproven_links
    cyclic = with_commit_binding(base_document)
    cyclic["code"].first["source_span_sha256"] = independent_span_digest("#{FIXTURE}/implementation.rb")
    cyclic["business_rules"] << {
      "id" => "BR2",
      "statement" => "second neutral rule",
      "version" => "1.0.0",
      "path" => "#{FIXTURE}/business_rule.md",
      "sha256" => sha_of("#{FIXTURE}/business_rule.md"),
      "dependencies" => ["BR1"],
      "approval_record" => sign_approval(
        subject: "BR2", rule_id: "BR2", version: "1.0.0",
        sha256: sha_of("#{FIXTURE}/business_rule.md"), approval_id: "approval-rule-BR2"
      )
    }
    cyclic["business_rules"].first["dependencies"] << "BR2"
    cycle_graph = build(cyclic)
    assert_equal "invalid", cycle_graph.fetch("status")
    refute_empty cycle_graph.fetch("cycles")
    assert_equal "passed", verify(cyclic, cycle_graph).fetch("status")

    # Self-declared lean_verified=true without matching target subject binding
    # remains declared_only and is listed as an unproven link.
    unbound_subject = with_commit_binding(base_document)
    unbound_subject["code"].first["source_span_sha256"] = independent_span_digest("#{FIXTURE}/implementation.rb")
    unbound_subject["lean"].first["lean_verified"] = true
    unbound_subject["lean"].first.delete("target_property")
    unproven_graph = build(unbound_subject)
    edge = unproven_graph.fetch("edges").find { |row| row["from"] == "lean:L1" }
    assert_equal "present", unproven_graph.fetch("nodes").find { |node| node["id"] == "lean:L1" }.fetch("status")
    assert_equal "verified", unproven_graph.fetch("nodes").find { |node| node["id"] == "lean:L1" }.fetch("verification_status")
    assert_equal "declared_only", edge.fetch("support_status")
    assert_includes unproven_graph.fetch("unproven_links").map { |row| row["edge_id"] }, edge.fetch("edge_id")
    assert_equal "passed", verify(unbound_subject, unproven_graph).fetch("status")
  end

  def test_w2_independent_verifier_rejects_tampered_graph
    document = with_commit_binding(base_document)
    document["code"].first["source_span_sha256"] = independent_span_digest("#{FIXTURE}/implementation.rb")
    graph = build(document)
    assert_equal "passed", verify(document, graph).fetch("status")

    tampered = Marshal.load(Marshal.dump(graph))
    tampered["status"] = "invalid"
    report = verify(document, tampered)
    assert_equal "failed", report.fetch("status")
    assert_equal "failed", graph_checks(report).fetch("status_recomputation")

    tampered = Marshal.load(Marshal.dump(graph))
    tampered["edges"].first["support_status"] = "verified_support"
    report = verify(document, tampered)
    assert_equal "failed", report.fetch("status")
    assert_equal "failed", graph_checks(report).fetch("support_and_unproven_links")

    tampered = Marshal.load(Marshal.dump(graph))
    tampered["edges"] << {
      "edge_id" => "edge:forged:business_rule:BR1->lean:L1:summary_claim",
      "from" => "business_rule:BR1", "to" => "lean:L1", "kind" => "summary_claim",
      "direction" => "forward", "link_status" => "declared", "support_status" => "verified_support"
    }
    report = verify(document, tampered)
    assert_equal "failed", report.fetch("status")
    assert_equal "failed", graph_checks(report).fetch("explicit_edges_and_bidirectionality")

    tampered = Marshal.load(Marshal.dump(graph))
    tampered["backward_edges"].first["edge_id"] = "edge:different"
    report = verify(document, tampered)
    assert_equal "failed", report.fetch("status")
    assert_equal "failed", graph_checks(report).fetch("explicit_edges_and_bidirectionality")

    tampered = Marshal.load(Marshal.dump(graph))
    tampered["approved_intent"] << "lean:L1"
    report = verify(document, tampered)
    assert_equal "failed", report.fetch("status")
    assert_equal "failed", graph_checks(report).fetch("approval_binding")
  end

  def test_w2_mutations_that_disable_validation_are_detected_by_regressions
    Dir.mktmpdir do |dir|
      FileUtils.cp_r(File.join(ROOT, "lib"), File.join(dir, "lib"))
      spec_views_path = File.join(dir, "lib", "rails_formal", "spec_views.rb")
      original = File.read(spec_views_path)

      mismatched = with_commit_binding(base_document)
      mismatched["code"].first["source_span_sha256"] = independent_span_digest("#{FIXTURE}/implementation.rb")
      mismatched["proofs"] = [{
        "id" => "P1",
        "version" => "1.0.0",
        "path" => "#{FIXTURE}/proof.lean",
        "sha256" => sha_of("#{FIXTURE}/proof.lean"),
        "commit" => COMMIT
      }]
      mismatched["approved_specs"].first["rule_ids"] = ["BR1", "proof:P1"]

      duplicate = with_commit_binding(base_document)
      duplicate["code"].first["source_span_sha256"] = independent_span_digest("#{FIXTURE}/implementation.rb")
      duplicate["assumptions"] << {
        "id" => "A1",
        "statement" => "conflicting duplicate assumption",
        "version" => "9.9.9"
      }

      summary = with_commit_binding(base_document)
      summary["code"].first["source_span_sha256"] = independent_span_digest("#{FIXTURE}/implementation.rb")
      summary["edges"] = [{ "from" => "business_rule:BR1", "to" => "lean:L1", "kind" => "summary_claim" }]

      span = with_commit_binding(base_document)
      span["code"].first["source_span_sha256"] = independent_span_digest("#{FIXTURE}/implementation.rb")
      span["code"].first["source_span"] = { "start_line" => 4, "end_line" => 5 }

      orphan = {
        "schema_version" => 3,
        "business_rules" => [{
          "id" => "BR1", "statement" => "orphan", "version" => "1.0.0",
          "path" => "#{FIXTURE}/business_rule.md", "sha256" => sha_of("#{FIXTURE}/business_rule.md"),
          "approval_record" => sign_approval(
            subject: "BR1", rule_id: "BR1", version: "1.0.0",
            sha256: sha_of("#{FIXTURE}/business_rule.md"), approval_id: "approval-orphan-mutation"
          )
        }],
        "dependencies" => [{ "id" => "DEP1", "label" => "unused", "version" => "1.0.0" }],
        "contradictions" => []
      }

      begin
        assert_equal "invalid", run_copied_generator(dir, mismatched, reviewer_keys, NOW).fetch("status")
        assert_equal "invalid", run_copied_generator(dir, duplicate, reviewer_keys, NOW).fetch("status")
        assert_equal "invalid", run_copied_generator(dir, summary, reviewer_keys, NOW).fetch("status")
        assert_equal "needs_review", run_copied_generator(dir, span, reviewer_keys, NOW).fetch("status")
        assert_equal "needs_review", run_copied_generator(dir, orphan, reviewer_keys, NOW).fetch("status")
      ensure
        File.write(spec_views_path, original)
      end

      mutations = {
        "type_mismatch" => ["type_mismatched_edges.any? ||", ""],
        "duplicate_nodes" => ["duplicate_nodes.any? ||", ""],
        "summary_only_edges" => ["unsourced_edge_declarations.any? ||", ""],
        "span_drift" => [
          'status = "drift" if status == "present"',
          'status = "present" if status == "present"'
        ],
        "orphan_rule" => ["orphan_rules.any? ||", ""]
      }
      expectations = {
        "type_mismatch" => [mismatched, "invalid"],
        "duplicate_nodes" => [duplicate, "invalid"],
        "summary_only_edges" => [summary, "invalid"],
        "span_drift" => [span, "needs_review"],
        "orphan_rule" => [orphan, "needs_review"]
      }
      mutations.each do |name, (from, to)|
        assert_includes original, from, "mutation anchor missing for #{name}"
        File.write(spec_views_path, original.sub(from, to))
        document, expected = expectations.fetch(name)
        mutated = run_copied_generator(dir, document, reviewer_keys, NOW)
        refute_equal expected, mutated.fetch("status"),
                     "mutation #{name} was not detected by the RF41.W2 regression expectation"
      end
    end
  end

  def test_w2_provenance_verify_cli_help_and_exit_codes
    Dir.mktmpdir do |dir|
      document = with_commit_binding(base_document)
      document["code"].first["source_span_sha256"] = independent_span_digest("#{FIXTURE}/implementation.rb")
      graph = build(document)
      provenance_path = File.join(dir, "provenance.json")
      graph_path = File.join(dir, "graph.json")
      keys_path = File.join(dir, "keys.json")
      File.write(provenance_path, JSON.pretty_generate(document))
      File.write(graph_path, JSON.pretty_generate(graph))
      File.write(keys_path, JSON.pretty_generate(reviewer_keys))

      stdout, _stderr, status = Open3.capture3(
        RbConfig.ruby, File.join(ROOT, "tools/spec_views.rb"), "provenance-verify", "--help"
      )
      assert_equal 0, status.exitstatus
      assert_includes stdout, "--provenance"

      stdout, stderr, status = Open3.capture3(
        RbConfig.ruby, File.join(ROOT, "tools/spec_views.rb"), "provenance-verify",
        "--provenance", provenance_path, "--graph", graph_path,
        "--root", ROOT, "--reviewer-keys", keys_path, "--now", NOW.iso8601,
        "--expected-commit", COMMIT
      )
      assert_equal 0, status.exitstatus, "#{stdout}\n#{stderr}"
      assert_equal "passed", JSON.parse(stdout).fetch("status")

      tampered = Marshal.load(Marshal.dump(graph))
      tampered["status"] = "invalid"
      File.write(graph_path, JSON.pretty_generate(tampered))
      _stdout, _stderr, status = Open3.capture3(
        RbConfig.ruby, File.join(ROOT, "tools/spec_views.rb"), "provenance-verify",
        "--provenance", provenance_path, "--graph", graph_path,
        "--root", ROOT, "--reviewer-keys", keys_path, "--now", NOW.iso8601,
        "--expected-commit", COMMIT
      )
      refute_equal 0, status.exitstatus

      _stdout, _stderr, status = Open3.capture3(
        RbConfig.ruby, File.join(ROOT, "tools/spec_views.rb"), "provenance-verify",
        "--provenance", provenance_path
      )
      refute_equal 0, status.exitstatus
    end
  end

  private

  def run_copied_generator(dir, document, keys, now)
    script = <<~RUBY
      require "json"
      require "time"
      require "rails_formal/spec_views"
      doc = JSON.parse(File.read(ARGV[0]))
      keys = JSON.parse(File.read(ARGV[1]))
      graph = RailsFormal::SpecViews::ProvenanceGraph.new(
        root: ARGV[2], provenance: doc, reviewer_keys: keys, now: Time.iso8601(ARGV[3])
      ).to_h
      puts JSON.generate(graph)
    RUBY
    doc_path = File.join(dir, "doc.json")
    keys_path = File.join(dir, "keys.json")
    File.write(doc_path, JSON.generate(document))
    File.write(keys_path, JSON.generate(keys))
    stdout, stderr, status = Open3.capture3(
      RbConfig.ruby, "-I", File.join(dir, "lib"), "-e", script,
      doc_path, keys_path, ROOT, now.iso8601
    )
    raise "copied generator failed: #{stderr}" unless status.success?

    JSON.parse(stdout)
  end
end
