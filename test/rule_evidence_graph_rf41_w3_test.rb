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
require_relative "../lib/rails_formal/evidence_graph_query"
require_relative "../lib/rails_formal/evidence_graph_evidence"
require_relative "../lib/rails_formal/neutral_rails_demo"
require_relative "../lib/rails_formal/validation"

class RuleEvidenceGraphRF41W3Test < Minitest::Test
  V = RailsFormal::SpecViews
  Q = RailsFormal::EvidenceGraphQuery
  E = RailsFormal::EvidenceGraphEvidence
  D = RailsFormal::NeutralRailsDemo
  ROOT = File.expand_path("..", __dir__)
  FIXTURE = "test/fixtures/rule_evidence_graph"
  W3 = "#{FIXTURE}/rf41_w3"
  PROV_PATH = "#{W3}/provenance.json"
  KEYS_PATH = "#{W3}/reviewer_keys.json"
  EXPECTATIONS_PATH = "#{W3}/independent_expectations.json"
  NOW = Time.utc(2026, 12, 15, 0, 0, 0)
  COMMIT = "a" * 40
  TOOL = File.join(ROOT, "tools/spec_views.rb")
  EVIDENCE_TOOL = File.join(ROOT, "tools/evidence_graph_evidence.rb")
  RAILS_DEMO_TOOL = File.join(ROOT, "tools/rails_demo.rb")

  def read_json(path)
    JSON.parse(File.read(File.join(ROOT, path), encoding: "utf-8"))
  end

  def expectations
    @expectations ||= read_json(EXPECTATIONS_PATH)
  end

  def provenance
    @provenance ||= read_json(PROV_PATH)
  end

  def keys
    @keys ||= read_json(KEYS_PATH)
  end

  def copy(value)
    JSON.parse(JSON.generate(value))
  end

  def build_graph(document, reviewer_keys: keys, revoked: [])
    V::ProvenanceGraph.new(
      root: ROOT, provenance: document, reviewer_keys: reviewer_keys,
      revoked_approval_ids: revoked, now: NOW, expected_commit: COMMIT
    ).to_h
  end

  def query_document(document, rule_id: "BR1", changed_paths: ["#{FIXTURE}/implementation.rb"],
                     reviewer_keys: keys, revoked: [])
    Q.from_provenance(
      root: ROOT, provenance: document, rule_id: rule_id, changed_paths: changed_paths,
      reviewer_keys: reviewer_keys, revoked_approval_ids: revoked, now: NOW,
      expected_commit: COMMIT
    )
  end

  def run_tool(tool, *arguments)
    Open3.capture3(RbConfig.ruby, tool, *arguments, chdir: ROOT)
  end

  def minimal_demo_report
    {
      "schema_version" => 1,
      "kind" => D::KIND,
      "issue" => "#198",
      "task" => "W-RF01.3",
      "feature" => "RF01.C2",
      "status" => "passed",
      "proof_status" => "not_proved",
      "proved_specifications" => [],
      "explicit_execution_allow" => true,
      "expectations" => { "path" => "neutral_expectations.json", "sha256" => "0" * 64, "selected_path_ids" => [] },
      "targets" => {},
      "spec_map" => { "status" => "not_run", "proof_status" => "not_proved", "unverified_requirements" => [], "unknowns" => [] },
      "unknowns" => [],
      "counterexamples" => [],
      "provenance" => { "proved_specifications" => [], "rule" => "neutral fixture" }
    }
  end

  def test_w3_rule_query_matches_independent_expectations_and_builds_human_agent_display
    result = query_document(provenance)
    assert_same result, RailsFormal::Validation.rule_evidence_query!(result)
    assert_equal "valid", result.fetch("status")
    assert_equal "valid", result.fetch("graph_status")
    assert_equal "rails_formal_rule_evidence_query", result.fetch("kind")
    assert_equal expectations.fetch("rule_id"), result.dig("rule_resolution", "input")
    assert_equal "resolved", result.dig("rule_resolution", "status")
    assert_equal "business_rule:BR1", result.dig("rule_resolution", "qualified_id")

    expectations.fetch("expected_rule").each do |key, expected|
      assert_equal expected, result.dig("rule", key), "rule field #{key}"
    end
    assert_equal expectations.fetch("expected_supporting_node_ids"), result.dig("rationale", "supporting_node_ids")
    assert_equal expectations.fetch("expected_dependency_node_ids"), result.dig("rationale", "dependency_node_ids")
    assert_equal expectations.fetch("expected_trace_node_ids"), result.dig("rationale", "trace_node_ids")
    assert_equal expectations.fetch("expected_evidence_kinds"), result.dig("summary", "evidence_kinds")
    actual_edges = result.dig("rationale", "edges").map { |edge| [edge["from"], edge["to"], edge["kind"]] }.sort
    assert_equal expectations.fetch("expected_edge_tuples").map { |row| row.map(&:to_s) }.sort, actual_edges
    assert_equal({ "declared_only" => 14 }, result.dig("summary", "support_status_counts"))
    assert_equal 0, result.dig("summary", "verified_support_edge_ids").length
    assert_equal 14, result.dig("summary", "unproven_link_count")
    assert_equal expectations.fetch("expected_approved_information"), result.dig("rationale", "approved_information")
    assert_equal expectations.fetch("expected_inferred_hypotheses"), result.dig("rationale", "inferred_hypotheses")
    assert_equal expectations.fetch("expected_unverified_approvals"), result.dig("rationale", "unverified_approvals")

    code = result.dig("rationale", "by_kind", "code").first
    span = expectations.fetch("expected_source_span")
    assert_equal "code:C1", code.fetch("id")
    assert_equal span.fetch("expected_sha256"), code.fetch("source_span_sha256")
    assert_equal span.fetch("expected_status"), code.fetch("source_span_status")
    assert_equal Digest::SHA256.file(File.join(ROOT, span.fetch("path"))).hexdigest, code.fetch("hash")

    impact = result.fetch("change_impact")
    expected_impact = expectations.fetch("expected_change_impact")
    assert_equal expected_impact.fetch("expected_directly_affected_nodes"), impact.fetch("directly_affected_nodes")
    assert_equal expected_impact.fetch("expected_affected_nodes"), impact.fetch("affected_nodes")
    assert_equal expected_impact.fetch("expected_affected_rules"), impact.fetch("affected_rules")
    assert_equal expected_impact.fetch("expected_affects_queried_rule"), impact.fetch("affects_queried_rule")
    assert_equal expected_impact.fetch("expected_status"), impact.fetch("status")
    assert_equal expected_impact.fetch("expected_check_ids"), impact.fetch("checks_to_run").map { |row| row["id"] }.sort
    assert_empty impact.fetch("unmapped_paths")
    assert_equal "present", impact.dig("affected_source_spans", 0, "source_span_status")

    unmapped = Q.query(
      build_graph(provenance), rule_id: "BR1",
      changed_paths: [expected_impact.fetch("unmapped_path")]
    )
    assert_equal expected_impact.fetch("expected_unmapped_status"), unmapped.dig("change_impact", "status")
    assert_equal [expected_impact.fetch("unmapped_path")], unmapped.dig("change_impact", "unmapped_paths")
    assert_empty unmapped.dig("change_impact", "affected_nodes")

    markdown = Q.render_markdown(result)
    expectations.fetch("expected_markdown_markers").each do |marker|
      assert_includes markdown, marker
    end
    assert_includes markdown, "declared_only"
    assert_includes markdown, "support=declared_only"
    refute_includes markdown, "support=verified_support"
    assert_equal markdown, Q.render_markdown(copy(result))

    preferred = Q.query(build_graph(provenance), rule_id: "business_rule:BR1",
                        changed_paths: ["#{FIXTURE}/implementation.rb"])
    assert_equal result.fetch("rule"), preferred.fetch("rule")
    assert_equal result.fetch("summary"), preferred.fetch("summary")
    assert_empty result.fetch("related_issues") - %w[#41 #84 #95 #198 #43]

    # An unattested/failed execution is displayed as-is and never promoted to verified support.
    failed_doc = copy(provenance)
    failed_doc["code"].first["execution_status"] = "failed"
    failed = query_document(failed_doc)
    failed_code = failed.dig("rationale", "by_kind", "code").first
    assert_equal "failed", failed_code.fetch("verification_status")
    assert_equal 0, failed.dig("summary", "verified_support_edge_ids").length
    assert(failed.dig("rationale", "edges").all? { |edge| edge["support_status"] == "declared_only" })

    external_doc = copy(provenance)
    external_doc["code"].first["path"] = "external:outside.rb"
    external = query_document(external_doc)
    assert_equal "needs_review", external.fetch("status")
    assert_includes external.dig("rationale", "external_nodes"), "code:C1"
    external_code = external.dig("rationale", "by_kind", "code").first
    assert_equal "external", external_code.fetch("status")
    assert_equal "unverified", external_code.fetch("verification_status")
  end

  def test_w3_detects_drift_stale_revoked_self_declared_cycles_contradictions_and_unknowns
    unknown = query_document(provenance, rule_id: expectations.dig("expected_negative", "unknown_rule"))
    assert_equal "unknown_rule", unknown.fetch("status")
    assert_nil unknown.fetch("rule")
    assert_equal "unknown", unknown.dig("rule_resolution", "status")
    assert_empty unknown.dig("change_impact", "affected_nodes")
    RailsFormal::Validation.rule_evidence_query!(unknown)

    mismatch = query_document(provenance, rule_id: expectations.dig("expected_negative", "type_mismatch_rule"))
    assert_equal "invalid_reference", mismatch.fetch("status")
    assert_equal "type_mismatch", mismatch.dig("rule_resolution", "status")
    assert_nil mismatch.fetch("rule")
    RailsFormal::Validation.rule_evidence_query!(mismatch)

    ambiguous_doc = copy(provenance)
    duplicate_rule = copy(ambiguous_doc.fetch("business_rules").first)
    duplicate_rule["statement"] = "conflicting duplicate rule"
    ambiguous_doc["business_rules"] << duplicate_rule
    ambiguous = query_document(ambiguous_doc)
    assert_equal "ambiguous_rule", ambiguous.fetch("status")
    assert_equal "ambiguous", ambiguous.dig("rule_resolution", "status")
    assert_operator ambiguous.dig("rule_resolution", "candidates").length, :>, 1

    assert_raises(Q::InvalidInput) do
      Q.query(build_graph(provenance), rule_id: "BR1",
              changed_paths: [expectations.dig("expected_negative", "unsafe_changed_path")])
    end

    drift_doc = copy(provenance)
    drift_doc["code"].first["sha256"] = "0" * 64
    drift = query_document(drift_doc)
    assert_equal "needs_review", drift.fetch("graph_status")
    assert_equal "needs_review", drift.fetch("status")
    assert_includes drift.dig("rationale", "drift"), "code:C1"
    drift_code = drift.dig("rationale", "by_kind", "code").first
    assert_equal "drift", drift_code.fetch("status")
    assert_equal "unverified", drift_code.fetch("verification_status")
    assert_equal 0, drift.dig("summary", "verified_support_count").to_i

    stale_doc = copy(provenance)
    stale_doc["approved_specs"].first["version"] = "3.0.0"
    stale = query_document(stale_doc)
    assert_equal "needs_review", stale.fetch("status")
    assert_includes stale.dig("rationale", "stale_approvals"), "approved_spec:AS1"
    refute_includes stale.dig("rationale", "approved_information"), "approved_spec:AS1"

    revoked = query_document(provenance, revoked: ["approval-spec-AS1"])
    assert_equal "invalid", revoked.fetch("status")
    assert_includes revoked.dig("rationale", "revoked_approvals"), "approved_spec:AS1"
    refute_includes revoked.dig("rationale", "approved_information"), "approved_spec:AS1"

    self_doc = copy(provenance)
    self_doc["approved_specs"].first.delete("approval_record")
    self_doc["approved_specs"].first["approved"] = true
    self_doc["approved_specs"].first["intent_kind"] = "approved"
    self_doc["approved_specs"].first["approver"] = "arbitrary-self-declared"
    self_declared = query_document(self_doc)
    assert_equal "needs_review", self_declared.fetch("status")
    assert_includes self_declared.dig("rationale", "unverified_approvals"), "approved_spec:AS1"
    refute_includes self_declared.dig("rationale", "approved_information"), "approved_spec:AS1"
    assert_includes self_declared.dig("rationale", "approved_information"), "business_rule:BR1"

    cyclic_doc = copy(provenance)
    cyclic_doc["business_rules"].first["dependencies"] = ["BR1"]
    cyclic = query_document(cyclic_doc)
    assert_equal "invalid", cyclic.fetch("status")
    assert(cyclic.dig("rationale", "cycles").any? { |cycle| Array(cycle).include?("business_rule:BR1") })

    contradiction_doc = copy(provenance)
    contradiction_doc["contradictions"] = [{
      "between" => %w[spec:AS1 counterexample:X1],
      "status" => "unresolved",
      "description" => "open counterexample contradicts the proof"
    }]
    contradiction = query_document(contradiction_doc)
    assert_equal "invalid", contradiction.fetch("status")
    assert_equal 1, contradiction.dig("rationale", "unresolved_contradictions").length

    commit_doc = copy(provenance)
    commit_doc["lean"].first["commit"] = "b" * 40
    wrong_commit = query_document(commit_doc)
    assert_equal "needs_review", wrong_commit.fetch("status")
    assert_includes wrong_commit.dig("rationale", "different_commit_evidence").map { |row| row["id"] }, "lean:L1"
    lean = wrong_commit.dig("rationale", "by_kind", "lean").first
    assert_equal "stale_commit", lean.fetch("status")
    assert_equal "unverified", lean.fetch("verification_status")
  end

  def test_w3_cli_rule_query_help_exit_codes_and_markdown
    stdout, stderr, status = run_tool(TOOL, "rule-query", "--help")
    assert_equal 0, status.exitstatus, "#{stdout}\n#{stderr}"
    assert_includes stdout, "RF41.W3"
    assert_includes stdout, "--provenance"
    assert_includes stdout, "--rule"
    assert_includes stdout, "Exit codes"

    _stdout, stderr, status = run_tool(TOOL, "rule-query", "--rule", "BR1")
    assert_equal 2, status.exitstatus
    assert_includes stderr, "--provenance is required"
    _stdout, stderr, status = run_tool(TOOL, "rule-query", "--provenance", PROV_PATH)
    assert_equal 2, status.exitstatus
    assert_includes stderr, "--rule is required"

    Dir.mktmpdir("rf41-w3-cli-") do |dir|
      output = File.join(dir, "query.json")
      markdown_path = File.join(dir, "query.md")
      stdout, stderr, status = run_tool(
        TOOL, "rule-query", "--provenance", PROV_PATH, "--rule", "BR1",
        "--changed-path", "#{FIXTURE}/implementation.rb", "--root", ROOT,
        "--reviewer-keys", KEYS_PATH, "--now", NOW.iso8601,
        "--expected-commit", COMMIT, "--output", output, "--markdown", markdown_path
      )
      assert_equal 0, status.exitstatus, "#{stdout}\n#{stderr}"
      data = JSON.parse(File.read(output))
      assert_equal "valid", data.fetch("status")
      assert_equal "business_rule:BR1", data.dig("rule", "id")
      RailsFormal::Validation.rule_evidence_query!(data)
      assert_includes File.read(markdown_path), "# Rule evidence trace: business_rule:BR1"
      assert_includes File.read(markdown_path), "declared_only"

      unknown_output = File.join(dir, "unknown.json")
      _stdout, _stderr, status = run_tool(
        TOOL, "rule-query", "--provenance", PROV_PATH, "--rule", "BR404",
        "--root", ROOT, "--reviewer-keys", KEYS_PATH, "--now", NOW.iso8601,
        "--expected-commit", COMMIT, "--output", unknown_output
      )
      assert_equal 1, status.exitstatus
      unknown = JSON.parse(File.read(unknown_output))
      assert_equal "unknown_rule", unknown.fetch("status")
      RailsFormal::Validation.rule_evidence_query!(unknown)

      _stdout, stderr, status = run_tool(
        TOOL, "rule-query", "--provenance", PROV_PATH, "--rule", "BR1",
        "--changed-path", "../outside.rb", "--root", ROOT,
        "--reviewer-keys", KEYS_PATH, "--now", NOW.iso8601, "--output", File.join(dir, "bad.json")
      )
      assert_equal 2, status.exitstatus
      assert_includes stderr, "repository-relative"

      bad_provenance = File.join(dir, "bad_provenance.json")
      File.write(bad_provenance, "{ not json")
      _stdout, stderr, status = run_tool(
        TOOL, "rule-query", "--provenance", bad_provenance, "--rule", "BR1", "--root", ROOT
      )
      assert_equal 2, status.exitstatus
      assert_includes stderr, "spec_views rule-query"
    end
  end

  def test_w3_connects_to_198_neutral_demo_and_43_comprehension_gate
    Dir.mktmpdir("rf41-w3-198-") do |workspace|
      report = D.apply_rule_evidence(
        minimal_demo_report, workspace: workspace, provenance: provenance, rule_id: "BR1",
        root: ROOT, changed_paths: ["#{FIXTURE}/implementation.rb"], reviewer_keys: keys,
        now: NOW, expected_commit: COMMIT
      )
      assert_equal "passed", report.fetch("status")
      assert_equal "valid", report.dig("rule_evidence", "status")
      assert_equal false, report.dig("rule_evidence", "affects_report_status")
      assert_equal %w[#198 #41 #43], report.dig("rule_evidence", "issue_links")
      RailsFormal::Validation.neutral_rails_demo!(report)
      artifacts = report.dig("rule_evidence", "artifacts")
      %w[query_json markdown].each do |key|
        artifact = artifacts.fetch(key)
        path = File.join(workspace, artifact.fetch("path"))
        assert File.file?(path)
        assert_equal artifact.fetch("sha256"), Digest::SHA256.file(path).hexdigest
      end
      text = D.render_text(report)
      assert_includes text, "rule_evidence: status=valid rule=business_rule:BR1"
      assert_includes text, "rule_evidence_issues: #198 #41 #43"
      assert_includes File.read(File.join(workspace, artifacts.dig("markdown", "path"))),
                      "declared_only"

      invalid_doc = copy(provenance)
      invalid_doc["code"].first["sha256"] = "0" * 64
      failed_report = D.apply_rule_evidence(
        minimal_demo_report, workspace: File.join(workspace, "failed"),
        provenance: invalid_doc, rule_id: "BR1", root: ROOT,
        reviewer_keys: keys, now: NOW, expected_commit: COMMIT
      )
      assert_equal "failed", failed_report.fetch("status")
      assert_equal "needs_review", failed_report.dig("rule_evidence", "status")
      assert_equal true, failed_report.dig("rule_evidence", "affects_report_status")
      assert_includes failed_report.fetch("reason"), "needs_review"
      RailsFormal::Validation.neutral_rails_demo!(failed_report)
    end

    stdout, stderr, status = run_tool(RAILS_DEMO_TOOL, "--help")
    assert_equal 0, status.exitstatus, "#{stdout}\n#{stderr}"
    assert_includes stdout, "RF41.W3"
    assert_includes stdout, "--rule-provenance"

    study = read_json("test/fixtures/spec_views/comprehension_study.json")
    valid_query = query_document(provenance)
    gate = V::ComprehensionGate.new(study, rule_evidence: [valid_query]).evaluate
    assert_equal "ready_for_analysis", gate.fetch("status")
    assert_equal "valid", gate.dig("rule_evidence", "status")
    assert_equal 1, gate.dig("rule_evidence", "views").length
    assert_includes gate.dig("rule_evidence", "issue_links"), "#43"
    assert_includes gate.dig("rule_evidence", "issue_links"), "#198"

    bound_study = copy(study)
    bound_study["tasks"].first["rule_id"] = "BR1"
    bound_gate = V::ComprehensionGate.new(bound_study, rule_evidence: [valid_query]).evaluate
    assert_equal "ready_for_analysis", bound_gate.fetch("status")
    binding = bound_gate.dig("rule_evidence", "task_bindings").find { |row| row["task_id"] == bound_study["tasks"].first["id"] }
    assert_equal true, binding.fetch("has_rule_evidence")
    assert_equal ["business_rule:BR1"], binding.fetch("matched_rule_ids")

    invalid_doc = copy(provenance)
    invalid_doc["code"].first["sha256"] = "0" * 64
    invalid_query = query_document(invalid_doc)
    invalid_gate = V::ComprehensionGate.new(study, rule_evidence: [invalid_query]).evaluate
    assert_equal "insufficient_evidence", invalid_gate.fetch("status")
    assert(invalid_gate.fetch("problems").any? { |problem| problem.include?("rule evidence") })
    assert_equal "invalid", invalid_gate.dig("rule_evidence", "status")

    Dir.mktmpdir("rf41-w3-43-") do |dir|
      output = File.join(dir, "gate.json")
      markdown_path = File.join(dir, "rule.md")
      stdout, stderr, status = run_tool(
        TOOL, "comprehension", "--study", "test/fixtures/spec_views/comprehension_study.json",
        "--rule-provenance", PROV_PATH, "--rule", "BR1",
        "--changed-path", "#{FIXTURE}/implementation.rb", "--root", ROOT,
        "--reviewer-keys", KEYS_PATH, "--now", NOW.iso8601,
        "--expected-commit", COMMIT, "--output", output, "--rule-markdown", markdown_path
      )
      assert_equal 0, status.exitstatus, "#{stdout}\n#{stderr}"
      data = JSON.parse(File.read(output))
      assert_equal "ready_for_analysis", data.fetch("status")
      assert_equal "valid", data.dig("rule_evidence", "views", 0, "query_status")
      assert_includes File.read(markdown_path), "# Rule evidence trace: business_rule:BR1"
      assert_includes File.read(markdown_path), "## Change impact"

      bad_provenance = File.join(dir, "drift_provenance.json")
      drift_doc = copy(provenance)
      drift_doc["code"].first["sha256"] = "0" * 64
      File.write(bad_provenance, JSON.pretty_generate(drift_doc))
      bad_output = File.join(dir, "bad_gate.json")
      _stdout, _stderr, status = run_tool(
        TOOL, "comprehension", "--study", "test/fixtures/spec_views/comprehension_study.json",
        "--rule-provenance", bad_provenance, "--rule", "BR1", "--root", ROOT,
        "--reviewer-keys", KEYS_PATH, "--now", NOW.iso8601,
        "--expected-commit", COMMIT, "--output", bad_output
      )
      assert_equal 1, status.exitstatus
      bad_gate = JSON.parse(File.read(bad_output))
      assert_equal "insufficient_evidence", bad_gate.fetch("status")
      assert_equal "needs_review", bad_gate.dig("rule_evidence", "views", 0, "query_status")

      _stdout, stderr, status = run_tool(TOOL, "comprehension", "--study",
                                         "test/fixtures/spec_views/comprehension_study.json",
                                         "--rule", "BR1")
      assert_equal 2, status.exitstatus
      assert_includes stderr, "--rule-provenance is required"
    end
  end

  def test_w3_mutations_that_promote_status_or_declared_only_are_detected
    Dir.mktmpdir("rf41-w3-mutation-") do |dir|
      FileUtils.cp_r(File.join(ROOT, "lib"), File.join(dir, "lib"))
      query_path = File.join(dir, "lib", "rails_formal", "evidence_graph_query.rb")
      original = File.read(query_path)
      script = <<~RUBY
        require "json"
        require "time"
        require "rails_formal/evidence_graph_query"
        doc = JSON.parse(File.read(ARGV[0]))
        keys = JSON.parse(File.read(ARGV[1]))
        root = ARGV[2]
        now = Time.utc(2026, 12, 15, 0, 0, 0)
        commit = "a" * 40
        graph = RailsFormal::SpecViews::ProvenanceGraph.new(
          root: root, provenance: doc, reviewer_keys: keys, now: now, expected_commit: commit
        ).to_h
        result = RailsFormal::EvidenceGraphQuery.query(graph, rule_id: "BR1", changed_paths: [ARGV[3]])
        puts JSON.generate(result)
      RUBY
      drift_doc = copy(provenance)
      drift_doc["code"].first["sha256"] = "0" * 64
      doc_path = File.join(dir, "doc.json")
      keys_path = File.join(dir, "keys.json")
      File.write(doc_path, JSON.generate(drift_doc))
      File.write(keys_path, JSON.generate(keys))
      run_mutated = lambda do
        stdout, stderr, status = Open3.capture3(
          RbConfig.ruby, "-I", File.join(dir, "lib"), "-e", script,
          doc_path, keys_path, ROOT, "#{FIXTURE}/implementation.rb"
        )
        raise "mutated query failed: #{stderr}" unless status.success?

        JSON.parse(stdout)
      end

      assert_equal "needs_review", run_mutated.call.fetch("status")
      anchor = 'status = graph_status'
      assert_includes original, anchor
      File.write(query_path, original.sub(anchor, 'status = "valid"'))
      mutated = run_mutated.call
      assert_equal "valid", mutated.fetch("status")
      refute_equal "needs_review", mutated.fetch("status"),
                   "mutation promoting graph status was not detected by expectation"

      edge_anchor = '"edges" => relevant_edges,'
      assert_includes original, edge_anchor
      File.write(query_path, original.sub(edge_anchor,
        '"edges" => relevant_edges.map { |edge| edge.merge("support_status" => "verified_support") },'))
      stdout, stderr, status = Open3.capture3(
        RbConfig.ruby, "-I", File.join(dir, "lib"), "-e", script,
        File.join(dir, "doc.json"), File.join(dir, "keys.json"), ROOT,
        "#{FIXTURE}/implementation.rb"
      )
      assert status.success?, stderr
      mutated_edges = JSON.parse(stdout).dig("rationale", "edges")
      assert(mutated_edges.any? { |edge| edge["support_status"] == "verified_support" },
             "mutation promoting declared_only edges was not observable by independent expectations")
      File.write(query_path, original)
    end
  end

  def test_w3_evidence_tool_binds_w1_w3_commands_digests_expectations_and_unmet_items
    stdout, stderr, status = run_tool(EVIDENCE_TOOL, "--help")
    assert_equal 0, status.exitstatus, "#{stdout}\n#{stderr}"
    assert_includes stdout, "Issue #41 RF41.W3"
    assert_includes stdout, "RF.41.C1"
    assert_includes stdout, "#84/#95"
    assert_includes stdout, "#198/#43"

    _stdout, stderr, status = run_tool(EVIDENCE_TOOL, "--root", ROOT)
    assert_equal 2, status.exitstatus
    assert_includes stderr, "--output FILE is required"

    Dir.mktmpdir("rf41-w3-evidence-") do |dir|
      output = File.join(dir, "report.json")
      artifacts = File.join(dir, "artifacts")
      stdout, stderr, status = run_tool(
        EVIDENCE_TOOL, "--root", ROOT, "--output", output, "--execute",
        "--timeout", "120", "--repository", "rf41-w3-neutral",
        "--artifacts-dir", artifacts
      )
      assert_equal 0, status.exitstatus, "#{stdout}\n#{stderr}"
      report = JSON.parse(File.read(output))
      assert_same report, RailsFormal::Validation.evidence_graph_evidence!(report)
      assert_equal "valid", report.fetch("status")
      assert_equal 41, report.fetch("issue_id")
      assert_equal "RF41.W3", report.fetch("task_id")
      assert_equal "RF.41.C1", report.fetch("feature_id")
      %w[RF41.W1 RF41.W2 RF41.W3 RF.41.C1].sort.each { |criterion| assert_includes report.fetch("criteria"), criterion }
      %w[#84 #95 #198 #43 #41].each { |issue| assert_includes report.fetch("related_issues"), issue }
      %w[RF41.W1 RF41.W2 RF41.W3].each do |task|
        rows = report.dig("bindings", "targets", task)
        refute_empty rows
        rows.each do |row|
          assert row.fetch("exists"), row.fetch("path")
          assert_equal Digest::SHA256.file(File.join(ROOT, row.fetch("path"))).hexdigest, row.fetch("sha256")
        end
      end
      assert_equal EXPECTATIONS_PATH, report.dig("bindings", "independent_expectations", 0, "path")
      assert_equal false, report.dig("bindings", "independent_expectations", 0, "generated_by_implementation")

      assert_equal "passed", report.dig("independent_expectations_check", "status")
      assert_empty report.dig("independent_expectations_check", "mismatches")
      assert_empty report.dig("independent_expectations_check", "empty_domains")
      assert_empty report.dig("independent_expectations_check", "self_declared_promotions")

      observations = report.fetch("observations")
      expected_obs = expectations.fetch("expected_observations")
      assert_equal expected_obs.fetch("node_count"), observations.fetch("node_count")
      assert_equal expected_obs.fetch("edge_count"), observations.fetch("edge_count")
      assert_equal expected_obs.fetch("declared_only_count"), observations.fetch("declared_only_count")
      assert_equal expected_obs.fetch("verified_support_count"), observations.fetch("verified_support_count")
      assert_equal expected_obs.fetch("approved_information_count"), observations.fetch("approved_information_count")
      assert_equal expected_obs.fetch("inferred_hypothesis_count"), observations.fetch("inferred_hypothesis_count")
      assert_equal expected_obs.fetch("unresolved_contradiction_count"), observations.fetch("unresolved_contradiction_count")
      assert_equal expected_obs.fetch("affected_node_count"), observations.fetch("affected_node_count")
      assert_equal expected_obs.fetch("check_count"), observations.fetch("check_count")
      assert_equal true, observations.fetch("all_query_node_hashes_match_files")
      assert_equal true, observations.fetch("all_edges_declared_only_not_verified")
      assert_equal true, observations.fetch("markdown_has_issue_links")
      assert_empty observations.fetch("empty_domains")
      assert_empty observations.fetch("self_declared_promotions")
      assert_equal "unknown_rule", observations.dig("negative_query_results", "unknown_rule_status")
      assert_equal "invalid_reference", observations.dig("negative_query_results", "type_mismatch_status")
      assert_equal true, observations.dig("negative_query_results", "unsafe_changed_path_rejected")
      assert_equal "needs_review", observations.dig("negative_query_results", "drift_query_status")
      assert_equal "needs_review", observations.dig("negative_query_results", "self_declared_query_status")
      assert_equal "invalid", observations.dig("negative_query_results", "cyclic_query_status")
      assert_equal "invalid", observations.dig("negative_query_results", "contradiction_query_status")

      execution = report.fetch("execution")
      assert_equal "executed", execution.fetch("mode")
      assert_equal true, execution.fetch("all_executed")
      assert_equal true, execution.fetch("all_passed")
      assert_equal "passed", execution.fetch("status")
      assert_operator execution.fetch("commands").length, :>=, 10
      execution.fetch("commands").each do |command|
        assert_equal "passed", command.fetch("status"), command.inspect
        assert_equal command.fetch("expected_exit_code"), command.fetch("exit_code")
        assert_match(/\A[0-9a-f]{64}\z/, command.fetch("stdout_sha256"))
        assert_match(/\A[0-9a-f]{64}\z/, command.fetch("stderr_sha256"))
        next unless command["test_summary"]

        assert_operator command.dig("test_summary", "runs"), :>, 0
        assert_equal 0, command.dig("test_summary", "failures")
        assert_equal 0, command.dig("test_summary", "errors")
        assert_equal 0, command.dig("test_summary", "skips")
      end
      assert(execution.fetch("commands").any? { |command| command["id"] == "RF41.W1.regression" })
      assert(execution.fetch("commands").any? { |command| command["id"] == "RF41.W2.regression" })
      assert(execution.fetch("commands").any? { |command| command["id"] == "RF41.W3.cli_rule_query" })
      assert(execution.fetch("commands").any? { |command| command["id"] == "RF41.W3.cli_comprehension_rule" })
      unknown_command = execution.fetch("commands").find { |command| command["id"] == "RF41.W3.cli_rule_query_unknown" }
      assert_equal 1, unknown_command.fetch("exit_code")
      assert_equal 1, unknown_command.fetch("expected_exit_code")

      report.fetch("artifacts").fetch("output_artifacts").each do |artifact|
        path = File.join(artifacts, artifact.fetch("path"))
        assert File.file?(path), "missing artifact #{artifact['path']}"
        assert_equal Digest::SHA256.file(path).hexdigest, artifact.fetch("sha256")
      end
      report.fetch("inputs").fetch("artifacts").each do |artifact|
        path = File.join(ROOT, artifact.fetch("path"))
        assert File.file?(path), "missing input artifact #{artifact['path']}"
        assert_equal Digest::SHA256.file(path).hexdigest, artifact.fetch("sha256")
      end

      proof = report.fetch("proof")
      assert_equal "not_proved", proof.fetch("proof_status")
      assert_empty proof.fetch("theorems")
      refute_empty proof.fetch("assumptions")
      refute_empty proof.fetch("tcb")
      refute_empty proof.fetch("unmet")
      assert proof.fetch("unmet").join("\n").include?("Lean")
      assert proof.fetch("unmet").join("\n").include?("41.G4")

      encoded = JSON.generate(report)
      refute_includes encoded, dir.tr("\\", "/")
      refute_includes encoded, ROOT.tr("\\", "/")
      assert_equal "bound", report.dig("criterion_status", "RF.41.C1", "status")

      # Validation rejects tampered statuses, failures, skips, empty domains,
      # self-declared promotion, proof promotion, missing targets, and path leaks.
      tampered = copy(report)
      tampered["issues"] = ["self-declared issue"]
      assert_raises(ArgumentError) { RailsFormal::Validation.evidence_graph_evidence!(tampered) }

      tampered = copy(report)
      tampered.fetch("execution").fetch("commands").first["exit_code"] = 1
      assert_raises(ArgumentError) { RailsFormal::Validation.evidence_graph_evidence!(tampered) }

      tampered = copy(report)
      tampered.fetch("execution").fetch("commands").first["test_summary"]["skips"] = 1
      assert_raises(ArgumentError) { RailsFormal::Validation.evidence_graph_evidence!(tampered) }

      tampered = copy(report)
      tampered.fetch("independent_expectations_check")["mismatches"] = ["tampered mismatch"]
      assert_raises(ArgumentError) { RailsFormal::Validation.evidence_graph_evidence!(tampered) }

      tampered = copy(report)
      tampered.fetch("observations")["empty_domains"] = ["trace_nodes"]
      assert_raises(ArgumentError) { RailsFormal::Validation.evidence_graph_evidence!(tampered) }

      tampered = copy(report)
      tampered.fetch("observations")["self_declared_promotions"] = ["rule"]
      assert_raises(ArgumentError) { RailsFormal::Validation.evidence_graph_evidence!(tampered) }

      tampered = copy(report)
      tampered.fetch("proof")["proof_status"] = "proved"
      assert_raises(ArgumentError) { RailsFormal::Validation.evidence_graph_evidence!(tampered) }

      tampered = copy(report)
      tampered.dig("bindings", "targets", "RF41.W3").first["exists"] = false
      assert_raises(ArgumentError) { RailsFormal::Validation.evidence_graph_evidence!(tampered) }

      tampered = copy(report)
      tampered.dig("artifacts", "output_artifacts").first["path"] = "C:/absolute/leak.json"
      assert_raises(ArgumentError) { RailsFormal::Validation.evidence_graph_evidence!(tampered) }

      tampered = copy(report)
      tampered.fetch("execution")["all_passed"] = false
      assert_raises(ArgumentError) { RailsFormal::Validation.evidence_graph_evidence!(tampered) }

      tampered = copy(report)
      tampered["status"] = "not_executed"
      assert_raises(ArgumentError) { RailsFormal::Validation.evidence_graph_evidence!(tampered) }

      # Query validation rejects promotion or mismatched summaries.
      query = query_document(provenance)
      tampered_query = copy(query)
      tampered_query["summary"]["verified_support_edge_ids"] = ["edge:fake"]
      assert_raises(ArgumentError) { RailsFormal::Validation.rule_evidence_query!(tampered_query) }
      tampered_query = copy(query)
      tampered_query["rationale"]["approved_information"] << "lean:L1"
      assert_raises(ArgumentError) { RailsFormal::Validation.rule_evidence_query!(tampered_query) }
    end
  end

  def test_w3_evidence_without_execute_and_bad_expectations_fail_closed
    Dir.mktmpdir("rf41-w3-evidence-negative-") do |dir|
      output = File.join(dir, "not-executed.json")
      _stdout, stderr, status = run_tool(EVIDENCE_TOOL, "--root", ROOT, "--output", output)
      assert_equal 1, status.exitstatus, stderr
      report = JSON.parse(File.read(output))
      assert_equal "not_executed", report.fetch("status")
      assert_equal "not_run", report.dig("execution", "mode")
      assert_equal false, report.dig("execution", "all_executed")
      assert_equal "not_run", report.dig("criterion_status", "RF41.W3", "status")
      assert_equal "incomplete", report.dig("criterion_status", "RF.41.C1", "status")
      assert_same report, RailsFormal::Validation.evidence_graph_evidence!(report)

      bad_expectations = read_json(EXPECTATIONS_PATH)
      bad_expectations.fetch("expected_rule")["statement"] = "changed independent expectation"
      bad_path = File.join(dir, "bad_expectations.json")
      File.write(bad_path, JSON.pretty_generate(bad_expectations) + "\n")
      bad_output = File.join(dir, "bad.json")
      _stdout, stderr, status = run_tool(
        EVIDENCE_TOOL, "--root", ROOT, "--output", bad_output, "--execute",
        "--timeout", "120", "--expectations", bad_path
      )
      assert_equal 1, status.exitstatus, stderr
      bad = JSON.parse(File.read(bad_output))
      assert_equal "invalid", bad.fetch("status")
      assert_equal "failed", bad.dig("independent_expectations_check", "status")
      assert(bad.dig("independent_expectations_check", "mismatches").any? { |item| item.include?("rule_field:statement") })

      wrong_kind = read_json(EXPECTATIONS_PATH)
      wrong_kind["kind"] = "wrong"
      wrong_path = File.join(dir, "wrong_kind.json")
      File.write(wrong_path, JSON.pretty_generate(wrong_kind))
      _stdout, stderr, status = run_tool(
        EVIDENCE_TOOL, "--root", ROOT, "--output", File.join(dir, "wrong.json"),
        "--expectations", wrong_path
      )
      assert_equal 2, status.exitstatus
      assert_includes stderr, "expectations kind is invalid"
    end
  end

  def test_w3_command_classification_never_treats_skips_failures_or_timeouts_as_passed
    with_failure = E.run_test_command(
      ROOT,
      { "id" => "fake_failure", "task" => "RF41.W3",
        "argv" => ["-e", "puts '1 runs, 1 assertions, 1 failures, 0 errors, 0 skips'"] },
      5
    )
    assert_equal 0, with_failure.fetch("exit_code")
    assert_equal "failed", with_failure.fetch("status")

    with_skip = E.run_test_command(
      ROOT,
      { "id" => "fake_skip", "task" => "RF41.W3",
        "argv" => ["-e", "puts '1 runs, 1 assertions, 0 failures, 0 errors, 1 skips'"] },
      5
    )
    assert_equal "failed", with_skip.fetch("status")

    previous_report = Thread.report_on_exception
    Thread.report_on_exception = false
    with_timeout = E.run_test_command(
      ROOT,
      { "id" => "fake_timeout", "task" => "RF41.W3",
        "argv" => ["-e", "sleep 3"] },
      1
    )
    assert_equal "timeout", with_timeout.fetch("status")
    assert_equal true, with_timeout.fetch("timed_out")
  ensure
    Thread.report_on_exception = previous_report unless previous_report.nil?
  end
end
