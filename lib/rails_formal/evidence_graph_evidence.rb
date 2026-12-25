# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "time"
require "timeout"
require "tmpdir"
require_relative "spec_views"
require_relative "evidence_graph_query"

module RailsFormal
  # Issue #41 RF41.W3 / RF.41.C1: bind the one-rule evidence/impact query and
  # display, W1/W2/W3 targets, executed commands/exits, input/output digests,
  # independent expectations, observations, and proof/assumption/unmet
  # boundaries to #84/#95 and related issues (#198/#43).
  module EvidenceGraphEvidence
    class InvalidInput < ArgumentError; end

    KIND = "rails_formal_evidence_graph_evidence"
    EXPECTATIONS_KIND = "rf41_w3_independent_expectations"
    SCHEMA_NAME = "evidence-graph-evidence"
    DEFAULT_EXPECTATIONS = "test/fixtures/rule_evidence_graph/rf41_w3/independent_expectations.json"
    RELATED_ISSUES = %w[#84 #95 #198 #43 #41].freeze
    CRITERIA = %w[RF41.W1 RF41.W2 RF41.W3 RF.41.C1].freeze
    W3_DIR = "test/fixtures/rule_evidence_graph/rf41_w3"
    FIXTURE_DIR = "test/fixtures/rule_evidence_graph"
    TARGET_FILES = {
      "RF41.W1" => [
        "lib/rails_formal/spec_views.rb",
        "rails_formal/schemas/provenance-graph.schema.json",
        "test/rule_evidence_graph_rf41_w1_test.rb",
        "#{FIXTURE_DIR}/business_rule.md",
        "#{FIXTURE_DIR}/approved_spec.policy",
        "#{FIXTURE_DIR}/implementation.rb",
        "#{FIXTURE_DIR}/rspec_test.rb",
        "#{FIXTURE_DIR}/model.qnt",
        "#{FIXTURE_DIR}/proof.lean",
        "#{FIXTURE_DIR}/counterexample.json"
      ],
      "RF41.W2" => [
        "lib/rails_formal/evidence_graph_verifier.rb",
        "rails_formal/schemas/evidence-graph-verification.schema.json",
        "test/rule_evidence_graph_rf41_w2_test.rb",
        "lib/rails_formal/spec_views.rb",
        "tools/spec_views.rb"
      ],
      "RF41.W3" => [
        "lib/rails_formal/evidence_graph_query.rb",
        "rails_formal/schemas/rule-evidence-query.schema.json",
        "lib/rails_formal/evidence_graph_evidence.rb",
        "tools/evidence_graph_evidence.rb",
        "rails_formal/schemas/evidence-graph-evidence.schema.json",
        "rails_formal/schemas/neutral-rails-demo.schema.json",
        "lib/rails_formal/validation.rb",
        "lib/rails_formal/spec_views.rb",
        "lib/rails_formal/neutral_rails_demo.rb",
        "tools/rails_demo.rb",
        "tools/spec_views.rb",
        "test/rule_evidence_graph_rf41_w3_test.rb",
        DEFAULT_EXPECTATIONS,
        "#{W3_DIR}/provenance.json",
        "#{W3_DIR}/reviewer_keys.json"
      ]
    }.freeze
    REGRESSION_TESTS = [
      {
        "id" => "RF41.W1.regression",
        "task" => "RF41.W1",
        "argv" => ["test/rule_evidence_graph_rf41_w1_test.rb"]
      },
      {
        "id" => "RF41.W2.regression",
        "task" => "RF41.W2",
        "argv" => ["test/rule_evidence_graph_rf41_w2_test.rb"]
      },
      {
        "id" => "RF41.W3.existing_evidence_graph",
        "task" => "RF41.W3",
        "argv" => ["test/evidence_graph_41_test.rb"]
      },
      {
        "id" => "RF41.W3.spec_views_provenance",
        "task" => "RF41.W3",
        "argv" => ["test/spec_views_test.rb", "--name", "/test_provenance_graph|test_comprehension_gate/"]
      },
      {
        "id" => "RF41.W3.comprehension_protocol",
        "task" => "RF41.W3",
        "argv" => ["test/comprehension_protocol_test.rb"]
      },
      {
        "id" => "RF41.W3.neutral_demo_help",
        "task" => "RF41.W3",
        "argv" => ["test/neutral_rails_demo_test.rb", "--name", "/test_help/"]
      }
    ].freeze

    module_function

    def file_sha256(path)
      Digest::SHA256.file(path).hexdigest
    end

    def load_json(path)
      JSON.parse(File.binread(path).force_encoding("UTF-8"))
    rescue JSON::ParserError => error
      raise InvalidInput, "JSON is invalid for #{File.basename(path)}: #{error.message}"
    rescue SystemCallError, IOError => error
      raise InvalidInput, "cannot read #{File.basename(path)}: #{error.class}"
    end

    def git_output(root, *argv)
      stdout, _stderr, status = Open3.capture3("git", "-C", root, *argv)
      status.success? ? stdout.strip : nil
    rescue Errno::ENOENT
      nil
    end

    def tool_versions
      git_version = begin
        stdout, _stderr, status = Open3.capture3("git", "--version")
        status.success? ? stdout.strip : "unavailable"
      rescue Errno::ENOENT
        "unavailable"
      end
      {
        "ruby" => RUBY_VERSION,
        "ruby_platform" => RUBY_PLATFORM,
        "ruby_bin" => File.basename(RbConfig.ruby),
        "git" => git_version,
        "minitest" => defined?(Minitest::VERSION) ? Minitest::VERSION : "bundled_with_ruby"
      }
    end

    def verify(root:, execute: false, timeout_seconds: 120, repository: nil, artifacts_dir: nil,
               expectations_path: nil, now: Time.now.utc)
      raise InvalidInput, "timeout_seconds must be a positive integer" unless
        timeout_seconds.is_a?(Integer) && timeout_seconds.positive?

      expanded_root = File.expand_path(root.to_s)
      raise InvalidInput, "repository root does not exist: #{expanded_root}" unless File.directory?(expanded_root)

      expectations_abs = if expectations_path
        File.absolute_path?(expectations_path.to_s) ? File.expand_path(expectations_path.to_s) : File.expand_path(expectations_path.to_s, expanded_root)
      else
        File.expand_path(DEFAULT_EXPECTATIONS, expanded_root)
      end
      expectations = load_json(expectations_abs)
      validate_expectations!(expectations)

      issues = []
      targets = build_targets(expanded_root, issues)
      FileUtils.mkdir_p(artifacts_dir) if artifacts_dir
      work_dir = artifacts_dir ? File.expand_path(artifacts_dir) : Dir.mktmpdir("rf41-w3-evidence-")
      begin
        provenance_path = File.expand_path(expectations.fetch("provenance_path"), expanded_root)
        keys_path = File.expand_path(expectations.fetch("reviewer_keys_path"), expanded_root)
        provenance = load_json(provenance_path)
        keys = load_json(keys_path)
        evaluation_now = Time.iso8601(expectations.fetch("now"))
        expected_commit = expectations.fetch("expected_commit")

        graph = RailsFormal::SpecViews::ProvenanceGraph.new(
          root: expanded_root, provenance: provenance, reviewer_keys: keys,
          now: evaluation_now, expected_commit: expected_commit
        ).to_h
        changed_path = expectations.dig("expected_change_impact", "changed_path")
        result = RailsFormal::EvidenceGraphQuery.query(
          graph, rule_id: expectations.fetch("rule_id"), changed_paths: [changed_path]
        )
        markdown = RailsFormal::EvidenceGraphQuery.render_markdown(result) + "\n"
        query_json = JSON.pretty_generate(result) + "\n"
        File.binwrite(File.join(work_dir, "rule_query_BR1.json"), query_json)
        File.binwrite(File.join(work_dir, "rule_query_BR1.md"), markdown)

        checks, mismatches, observations, self_declared_promotions, empty_domains =
          check_independent_expectations(
            expanded_root, expectations, graph, result, markdown,
            provenance: provenance, keys: keys, evaluation_now: evaluation_now,
            expected_commit: expected_commit
          )
        issues.concat(mismatches)
        issues.concat(self_declared_promotions.map { |item| "self-declared promotion detected: #{item}" })
        issues.concat(empty_domains.map { |item| "empty domain: #{item}" })
        independent_status = mismatches.empty? && self_declared_promotions.empty? && empty_domains.empty? ? "passed" : "failed"

        commands = execute ? run_commands(expanded_root, work_dir, timeout_seconds, expectations) : planned_commands(expectations)
        if !execute
          issues << "commands were not executed (--execute was not supplied)"
        else
          commands.each do |command|
            next if command["status"] == "passed"

            issues << "command #{command['id']} status=#{command['status']} exit_code=#{command['exit_code']} expected=#{command['expected_exit_code']}"
          end
        end
        all_executed = execute && commands.all? { |command| command["status"] != "not_run" }
        all_passed = execute && commands.all? { |command| command["status"] == "passed" }
        execution_report = {
          "mode" => execute ? "executed" : "not_run",
          "all_executed" => all_executed,
          "all_passed" => all_passed,
          "commands" => commands,
          "status" => all_passed ? "passed" : (execute ? "failed" : "not_executed")
        }

        commit = git_output(expanded_root, "rev-parse", "HEAD")
        commit_exists = commit && !git_output(expanded_root, "cat-file", "-e", "#{commit}^{commit}").nil?
        status_short = git_output(expanded_root, "status", "--short") || ""
        repository_report = {
          "label" => repository || "working_checkout",
          "commit" => commit,
          "commit_verification" => {
            "status" => commit_exists ? "valid" : "invalid",
            "method" => "git cat-file -e HEAD^{commit}"
          },
          "working_tree_dirty" => !status_short.strip.empty?,
          "dirty_path_count" => status_short.lines.length,
          "note" => "Content is bound by per-file SHA-256 digests; the commit plus dirty state records whether the worktree matched HEAD at execution time."
        }
        issues << "repository commit is unavailable or invalid" unless commit_exists

        input_artifacts = build_input_artifacts(expanded_root, expectations_abs, provenance_path, keys_path, provenance)
        output_artifacts = build_output_artifacts(work_dir)
        issues = issues.uniq
        status = if !execute
                   "not_executed"
                 elsif issues.empty? && independent_status == "passed" && execution_report["status"] == "passed"
                   "valid"
                 else
                   "invalid"
                 end
        reason = case status
                 when "valid"
                   "single-rule evidence/impact query, display, independent expectations, negative checks, and all executed regression/CLI commands passed without skips or unknown promotion"
                 when "not_executed"
                   "validation completed but commands were not executed; not accepted as verified"
                 else
                   issues.first(5).join("; ")
                 end

        proof = {
          "proof_status" => "not_proved",
          "theorems" => [],
          "assumptions" => [
            "Neutral fixtures only; no customer, internal, or production data is included.",
            "The graph is generated by the versioned ProvenanceGraph implementation from the supplied neutral provenance and reviewer keys; graph validity is checked independently by W2 verifier tests/CLI, not re-proved here.",
            "Single-rule query/display observes graph statuses and approval bindings without upgrading declared_only links or self-declared approvals.",
            "Change impact is limited to declared graph paths and edges; undeclared dependencies and directory/glob changes remain out of scope.",
            "Issue links (#198/#43) record integration points; a comprehension study fixture is not a human study result and a neutral demo integration is not production verification."
          ],
          "tcb" => [
            "Ruby runtime and Minitest test harness",
            "Git revision lookup",
            "SHA-256 file digests",
            "checked-in neutral fixture expectations (hand-authored, independent of query implementation)",
            "neutral HMAC reviewer keys for fixture approval verification"
          ],
          "unmet" => [
            "No Lean theorem binds the RF41.W3 query/display implementation or this evidence report to source semantics; W3 is a connection/evidence task and does not satisfy 41.R5 by itself.",
            "Independent human review (41.G4) and #84 assurance ledger synchronization (41.G5) are not completed by this report.",
            "#43 human comprehension study was not executed; only the gate/display connection with neutral fixtures is checked.",
            "#198 full neutral Rails demo execution with rule evidence attachment is covered by targeted tests/CLI checks, not re-run in full inside this evidence generator.",
            "No proof that the declared graph captures undeclared business dependencies or whole-system truth; status=valid remains structural only."
          ]
        }

        report = {
          "schema_version" => 1,
          "kind" => KIND,
          "issue_id" => 41,
          "task_id" => "RF41.W3",
          "feature_id" => "RF.41.C1",
          "criteria" => CRITERIA,
          "related_issues" => RELATED_ISSUES,
          "status" => status,
          "reason" => reason,
          "generated_at" => now.utc.iso8601,
          "repository" => repository_report,
          "tool_versions" => tool_versions,
          "bindings" => {
            "targets" => targets,
            "independent_expectations" => [
              {
                "id" => "rf41_w3_query_display_expectations",
                "path" => expectations_abs.start_with?("#{expanded_root}#{File::SEPARATOR}") ? relative_path(expanded_root, expectations_abs) : File.basename(expectations_abs),
                "sha256" => file_sha256(expectations_abs),
                "origin" => expectations["note"],
                "generated_by_implementation" => false
              },
              {
                "id" => "rf41_w2_independent_edge_expectations",
                "path" => "test/rule_evidence_graph_rf41_w2_test.rb",
                "sha256" => file_sha256(File.join(expanded_root, "test/rule_evidence_graph_rf41_w2_test.rb")),
                "origin" => "checked-in W2 independent verifier regression expectations; not produced by the W3 query implementation",
                "generated_by_implementation" => false
              }
            ],
            "related_issues" => RELATED_ISSUES,
            "criteria" => CRITERIA
          },
          "inputs" => {
            "artifacts" => input_artifacts,
            "input_artifact_hashes" => input_artifacts.to_h { |entry| [entry.fetch("path"), entry.fetch("sha256")] }
          },
          "artifacts" => {
            "output_artifacts" => output_artifacts,
            "output_artifact_hashes" => output_artifacts.to_h { |entry| [entry.fetch("name"), entry.fetch("sha256")] }
          },
          "independent_expectations_check" => {
            "status" => independent_status,
            "sha256" => file_sha256(expectations_abs),
            "checks" => checks,
            "mismatches" => mismatches,
            "empty_domains" => empty_domains,
            "self_declared_promotions" => self_declared_promotions
          },
          "observations" => observations,
          "execution" => execution_report,
          "proof" => proof,
          "criterion_status" => {
            "RF41.W1" => {
              "status" => command_status(commands, "RF41.W1.regression"),
              "targets" => targets.fetch("RF41.W1").map { |entry| entry["path"] }
            },
            "RF41.W2" => {
              "status" => command_status(commands, "RF41.W2.regression"),
              "targets" => targets.fetch("RF41.W2").map { |entry| entry["path"] }
            },
            "RF41.W3" => {
              "status" => if status == "valid"
                            "passed"
                          elsif !execute
                            "not_run"
                          else
                            "failed"
                          end,
              "targets" => targets.fetch("RF41.W3").map { |entry| entry["path"] },
              "cli_commands" => commands.select { |command| command["id"].to_s.start_with?("RF41.W3.cli") }.map { |command| command["id"] }
            },
            "RF.41.C1" => {
              "status" => status == "valid" ? "bound" : "incomplete",
              "note" => "Binds W1-W3 targets, commands/exits, input/output digests, independent expectations, real observations, proof/assumptions/unmet, and related issues; it does not close Issue #41."
            }
          },
          "limitations" => [
            "Status valid concerns only executed checks and supplied neutral fixtures; it is not a whole-system proof or Issue #41 completion.",
            "Not-run, unknown, empty-domain, self-declared, skipped, timed-out, or failed checks are never reported as success.",
            "The report must not contain absolute developer paths; commands use portable paths and artifacts use basenames.",
            "The W1/W2/W3 evidence separates declaration/support status from semantic proof; approved information is limited to verified approvals."
          ],
          "issues" => issues
        }
        [report, status == "valid" ? 0 : 1]
      ensure
        FileUtils.remove_entry(work_dir) if !artifacts_dir && work_dir && File.directory?(work_dir)
      end
    end

    def validate_expectations!(document)
      raise InvalidInput, "expectations schema_version must be 1" unless document["schema_version"] == 1
      raise InvalidInput, "expectations kind is invalid" unless document["kind"] == EXPECTATIONS_KIND
      %w[expected_rule expected_change_impact expected_observations expected_negative].each do |key|
        raise InvalidInput, "expectations #{key} section is missing" unless document[key].is_a?(Hash)
      end
      raise InvalidInput, "expected edge tuples must be non-empty" unless document["expected_edge_tuples"].is_a?(Array) && !document["expected_edge_tuples"].empty?
      raise InvalidInput, "expected trace node ids must be non-empty" unless document["expected_trace_node_ids"].is_a?(Array) && !document["expected_trace_node_ids"].empty?
      raise InvalidInput, "expected markdown markers must be non-empty" unless document["expected_markdown_markers"].is_a?(Array) && !document["expected_markdown_markers"].empty?
      raise InvalidInput, "rule_id must be non-empty" if document["rule_id"].to_s.strip.empty?
      document
    end

    def build_targets(root, issues)
      TARGET_FILES.to_h do |task, paths|
        rows = paths.map do |path|
          absolute = File.expand_path(path, root)
          exists = File.file?(absolute)
          issues << "target file #{path} is missing" unless exists
          {
            "path" => path,
            "exists" => exists,
            "sha256" => exists ? file_sha256(absolute) : nil,
            "bytes" => exists ? File.size(absolute) : nil
          }
        end
        [task, rows]
      end
    end

    def check_independent_expectations(root, expectations, graph, result, markdown,
                                       provenance:, keys:, evaluation_now:, expected_commit:)
      checks = []
      mismatches = []
      check = lambda do |id, expected, actual, matched = nil|
        matched = expected == actual if matched.nil?
        checks << { "id" => id, "expected" => expected, "actual" => actual, "matched" => matched }
        mismatches << "#{id}: expected #{expected.inspect}, got #{actual.inspect}" unless matched
        matched
      end

      check.call("query_status", "valid", result["status"])
      check.call("graph_status", "valid", graph["status"])
      check.call("rule_resolution_status", "resolved", result.dig("rule_resolution", "status"))
      expectations.fetch("expected_rule").each do |key, expected|
        check.call("rule_field:#{key}", expected, result.dig("rule", key))
      end

      support_node = expectations.dig("expected_source_span", "node_id")
      code_node = result.dig("rationale", "by_kind", "code")&.find { |node| node["id"] == support_node }
      span = expectations.fetch("expected_source_span")
      span_lines = File.readlines(File.join(root, span.fetch("path")))
      computed_span = Digest::SHA256.hexdigest(span_lines[(span.fetch("start_line") - 1)...span.fetch("end_line")].join)
      check.call("source_span_digest_independent", span.fetch("expected_sha256"), computed_span)
      check.call("source_span_node_digest", computed_span, code_node && code_node["source_span_sha256"])
      check.call("source_span_node_status", span.fetch("expected_status"), code_node && code_node["source_span_status"])
      check.call("source_span_range", { "start_line" => span.fetch("start_line"), "end_line" => span.fetch("end_line") },
                 code_node && code_node["source_span"])

      check.call("supporting_node_ids", expectations.fetch("expected_supporting_node_ids"), result.dig("rationale", "supporting_node_ids"))
      check.call("dependency_node_ids", expectations.fetch("expected_dependency_node_ids"), result.dig("rationale", "dependency_node_ids"))
      check.call("trace_node_ids", expectations.fetch("expected_trace_node_ids"), result.dig("rationale", "trace_node_ids"))
      check.call("evidence_kinds", expectations.fetch("expected_evidence_kinds"), result.dig("summary", "evidence_kinds"))
      actual_edges = Array(result.dig("rationale", "edges")).map { |edge| [edge["from"], edge["to"], edge["kind"]] }.sort
      expected_edges = expectations.fetch("expected_edge_tuples").map { |row| row.map(&:to_s) }.sort
      check.call("edge_tuples", expected_edges, actual_edges)
      check.call("support_status_counts", expectations.fetch("expected_support_status_counts"), result.dig("summary", "support_status_counts"))
      check.call("verified_support_count", expectations.fetch("expected_verified_support_count"), Array(result.dig("summary", "verified_support_edge_ids")).length)
      check.call("unproven_link_count", expectations.fetch("expected_unproven_link_count"), result.dig("summary", "unproven_link_count"))

      check.call("approved_information", expectations.fetch("expected_approved_information"), result.dig("rationale", "approved_information"))
      check.call("inferred_hypotheses", expectations.fetch("expected_inferred_hypotheses"), result.dig("rationale", "inferred_hypotheses"))
      check.call("unverified_approvals", expectations.fetch("expected_unverified_approvals"), result.dig("rationale", "unverified_approvals"))
      check.call("unresolved_contradictions", expectations.fetch("expected_unresolved_contradictions"), result.dig("rationale", "unresolved_contradictions"))
      assumption_nodes = Array(result.dig("rationale", "by_kind", "assumption")).map { |node| node["id"] }.sort
      check.call("assumption_nodes", expectations.fetch("expected_assumption_node_ids"), assumption_nodes)
      dependency_nodes = Array(result.dig("rationale", "by_kind", "dependency")).map { |node| node["id"] }.sort
      check.call("dependency_nodes", expectations.fetch("expected_dependency_node_ids_for_assumptions"), dependency_nodes)

      impact = result.fetch("change_impact")
      expected_impact = expectations.fetch("expected_change_impact")
      check.call("directly_affected_nodes", expected_impact.fetch("expected_directly_affected_nodes"), impact["directly_affected_nodes"])
      check.call("affected_nodes", expected_impact.fetch("expected_affected_nodes"), impact["affected_nodes"])
      check.call("affected_rules", expected_impact.fetch("expected_affected_rules"), impact["affected_rules"])
      check.call("affects_queried_rule", expected_impact.fetch("expected_affects_queried_rule"), impact["affects_queried_rule"])
      check.call("change_impact_status", expected_impact.fetch("expected_status"), impact["status"])
      check.call("check_ids", expected_impact.fetch("expected_check_ids"), impact.fetch("checks_to_run").map { |row| row["id"] }.sort)
      check.call("unmapped_paths", expected_impact.fetch("expected_unmapped_paths"), impact["unmapped_paths"])

      unmapped_result = RailsFormal::EvidenceGraphQuery.query(
        graph, rule_id: expectations.fetch("rule_id"),
        changed_paths: [expected_impact.fetch("unmapped_path")]
      )
      check.call("unmapped_change_status", expected_impact.fetch("expected_unmapped_status"),
                 unmapped_result.dig("change_impact", "status"))
      check.call("unmapped_change_paths", [expected_impact.fetch("unmapped_path")],
                 unmapped_result.dig("change_impact", "unmapped_paths"))
      check.call("unmapped_change_has_no_affected_nodes", [],
                 unmapped_result.dig("change_impact", "affected_nodes"))

      expectations.fetch("expected_markdown_markers").each do |marker|
        present = markdown.include?(marker)
        checks << { "id" => "markdown_marker:#{marker}", "expected" => true, "actual" => present, "matched" => present }
        mismatches << "Markdown display missing marker #{marker.inspect}" unless present
      end

      negative = expectations.fetch("expected_negative")
      unknown = RailsFormal::EvidenceGraphQuery.query(graph, rule_id: negative.fetch("unknown_rule"))
      check.call("negative_unknown_rule_status", "unknown_rule", unknown["status"])
      check.call("negative_unknown_rule_is_nil", nil, unknown["rule"])
      check.call("negative_unknown_resolution_status", "unknown", unknown.dig("rule_resolution", "status"))

      mismatch = RailsFormal::EvidenceGraphQuery.query(graph, rule_id: negative.fetch("type_mismatch_rule"))
      check.call("negative_type_mismatch_status", "invalid_reference", mismatch["status"])
      check.call("negative_type_mismatch_resolution", "type_mismatch", mismatch.dig("rule_resolution", "status"))

      unsafe_raised = nil
      begin
        RailsFormal::EvidenceGraphQuery.query(graph, rule_id: expectations.fetch("rule_id"),
                                              changed_paths: [negative.fetch("unsafe_changed_path")])
      rescue RailsFormal::EvidenceGraphQuery::InvalidInput => error
        unsafe_raised = error.message
      end
      checks << {
        "id" => "negative_unsafe_changed_path_rejected",
        "expected" => true,
        "actual" => !unsafe_raised.nil?,
        "matched" => !unsafe_raised.nil?
      }
      mismatches << "unsafe changed path was not rejected" if unsafe_raised.nil?

      drift_doc = deep_copy(provenance)
      drift_doc["code"].first["sha256"] = "0" * 64
      drift_graph = build_graph(root, drift_doc, keys, evaluation_now, expected_commit)
      drift_query = RailsFormal::EvidenceGraphQuery.query(drift_graph, rule_id: expectations.fetch("rule_id"))
      drift_expected = negative.fetch("drift")
      check.call("negative_drift_graph_status", drift_expected.fetch("expected_graph_status"), drift_graph["status"])
      check.call("negative_drift_query_status", drift_expected.fetch("expected_query_status"), drift_query["status"])
      check.call("negative_drift_node_listed", [drift_expected.fetch("expected_drift_node")],
                 drift_graph.fetch("drift"))
      drift_code = drift_query.dig("rationale", "by_kind", "code")&.first
      check.call("negative_drift_code_status", drift_expected.fetch("expected_code_status"), drift_code && drift_code["status"])
      check.call("negative_drift_code_verification", drift_expected.fetch("expected_code_verification_status"),
                 drift_code && drift_code["verification_status"])

      self_doc = deep_copy(provenance)
      self_doc["approved_specs"].first.delete("approval_record")
      self_doc["approved_specs"].first["approved"] = true
      self_doc["approved_specs"].first["intent_kind"] = "approved"
      self_doc["approved_specs"].first["approver"] = "arbitrary-self-declared"
      self_graph = build_graph(root, self_doc, keys, evaluation_now, expected_commit)
      self_query = RailsFormal::EvidenceGraphQuery.query(self_graph, rule_id: expectations.fetch("rule_id"))
      self_expected = negative.fetch("self_declared")
      check.call("negative_self_declared_graph_status", self_expected.fetch("expected_graph_status"), self_graph["status"])
      check.call("negative_self_declared_query_status", self_expected.fetch("expected_query_status"), self_query["status"])
      check.call("negative_self_declared_unverified", [self_expected.fetch("expected_unverified_approval")],
                 self_query.dig("rationale", "unverified_approvals"))
      check.call("negative_self_declared_not_approved",
                 false, Array(self_query.dig("rationale", "approved_information")).include?(self_expected.fetch("forbidden_approved_information")))

      cyclic_doc = deep_copy(provenance)
      cyclic_doc["business_rules"].first["dependencies"] = ["BR1"]
      cyclic_graph = build_graph(root, cyclic_doc, keys, evaluation_now, expected_commit)
      cyclic_query = RailsFormal::EvidenceGraphQuery.query(cyclic_graph, rule_id: expectations.fetch("rule_id"))
      cyclic_expected = negative.fetch("cyclic")
      check.call("negative_cyclic_graph_status", cyclic_expected.fetch("expected_graph_status"), cyclic_graph["status"])
      check.call("negative_cyclic_query_status", cyclic_expected.fetch("expected_query_status"), cyclic_query["status"])
      check.call("negative_cyclic_cycle_surfaced", true,
                 Array(cyclic_query.dig("rationale", "cycles")).any? { |cycle| Array(cycle).include?(cyclic_expected.fetch("expected_cycle_contains")) })

      contradiction_doc = deep_copy(provenance)
      contradiction_doc["contradictions"] = [{
        "between" => %w[spec:AS1 counterexample:X1],
        "status" => "unresolved",
        "description" => negative.dig("contradiction", "description")
      }]
      contradiction_graph = build_graph(root, contradiction_doc, keys, evaluation_now, expected_commit)
      contradiction_query = RailsFormal::EvidenceGraphQuery.query(contradiction_graph, rule_id: expectations.fetch("rule_id"))
      contradiction_expected = negative.fetch("contradiction")
      check.call("negative_contradiction_graph_status", contradiction_expected.fetch("expected_graph_status"), contradiction_graph["status"])
      check.call("negative_contradiction_query_status", contradiction_expected.fetch("expected_query_status"), contradiction_query["status"])
      check.call("negative_contradiction_count", contradiction_expected.fetch("expected_count"),
                 Array(contradiction_query.dig("rationale", "unresolved_contradictions")).length)

      self_declared_promotions = []
      trace_ids = result.dig("rationale", "trace_node_ids") || []
      graph_edges = Array(graph["edges"]).select { |edge| trace_ids.include?(edge["from"]) && trace_ids.include?(edge["to"]) }
      query_edges = Array(result.dig("rationale", "edges"))
      unless canonical_edges(graph_edges) == canonical_edges(query_edges)
        self_declared_promotions << "query_edges_differ_from_graph_edges"
      end
      graph_rule = Array(graph["nodes"]).find { |node| node["id"] == result.dig("rule", "id") }
      %w[id kind local_id status verification_status hash expected_sha256 approved approval_status approver intent_kind basis_kind source_span_status commit_status].each do |key|
        unless graph_rule.nil? && result["rule"].nil? || graph_rule && result["rule"] && graph_rule[key] == result["rule"][key]
          self_declared_promotions << "rule_field_mismatch:#{key}"
        end
      end
      expected_status = %w[valid needs_review invalid].include?(graph["status"]) ? graph["status"] : "invalid"
      self_declared_promotions << "query_status_upgraded:#{graph['status']}->#{result['status']}" unless result["status"] == expected_status
      inferred_ids = Array(result.dig("rationale", "inferred_hypotheses"))
      unless (inferred_ids & Array(result.dig("rationale", "approved_information"))).empty?
        self_declared_promotions << "inferred_hypothesis_in_approved_information"
      end
      approved_ids = Array(result.dig("rationale", "approved_information"))
      approved_nodes = result.dig("rationale", "by_kind").values.flatten(1).select do |node|
        node.is_a?(Hash) && approved_ids.include?(node["id"])
      end
      approved_nodes.each do |node|
        next if node["approval_status"] == "verified_approved"

        self_declared_promotions << "unverified_node_in_approved_information:#{node['id']}"
      end

      all_hashes_match = true
      Array(result.dig("rationale", "by_kind")).each do |_kind, rows|
        Array(rows).each do |node|
          path = node["path"].to_s
          next if path.empty? || path.start_with?("external:")

          absolute = File.expand_path(path, root)
          if !File.file?(absolute) || file_sha256(absolute) != node["hash"]
            all_hashes_match = false
            self_declared_promotions << "node_hash_mismatch:#{node['id']}"
          end
        end
      end
      all_declared_only = Array(result.dig("rationale", "edges")).all? { |edge| edge["support_status"] == "declared_only" } &&
                          Array(result.dig("summary", "verified_support_edge_ids")).empty?
      markdown_has_links = %w[#198 #43 #84 #95].all? { |issue| markdown.include?(issue) }

      empty_domains = []
      empty_domains << "trace_nodes" if trace_ids.empty?
      empty_domains << "edges" if query_edges.empty?
      empty_domains << "supporting_nodes" if Array(result.dig("rationale", "supporting_node_ids")).empty?
      empty_domains << "affected_nodes" if Array(impact["affected_nodes"]).empty?
      empty_domains << "checks_to_run" if Array(impact["checks_to_run"]).empty?

      observations = {
        "rule_id" => result.dig("rule", "id").to_s,
        "query_status" => result["status"],
        "graph_status" => graph["status"],
        "node_count" => result.dig("summary", "node_count").to_i,
        "edge_count" => result.dig("summary", "edge_count").to_i,
        "declared_only_count" => Array(result.dig("summary", "declared_only_edge_ids")).length,
        "verified_support_count" => Array(result.dig("summary", "verified_support_edge_ids")).length,
        "unproven_link_count" => result.dig("summary", "unproven_link_count").to_i,
        "approved_information_count" => Array(result.dig("rationale", "approved_information")).length,
        "inferred_hypothesis_count" => Array(result.dig("rationale", "inferred_hypotheses")).length,
        "unresolved_contradiction_count" => Array(result.dig("rationale", "unresolved_contradictions")).length,
        "affected_node_count" => Array(impact["affected_nodes"]).length,
        "check_count" => Array(impact["checks_to_run"]).length,
        "change_impact_status" => impact["status"],
        "all_query_node_hashes_match_files" => all_hashes_match,
        "all_edges_declared_only_not_verified" => all_declared_only,
        "markdown_has_issue_links" => markdown_has_links,
        "negative_query_results" => {
          "unknown_rule_status" => unknown["status"],
          "type_mismatch_status" => mismatch["status"],
          "unsafe_changed_path_rejected" => !unsafe_raised.nil?,
          "drift_query_status" => drift_query["status"],
          "self_declared_query_status" => self_query["status"],
          "cyclic_query_status" => cyclic_query["status"],
          "contradiction_query_status" => contradiction_query["status"]
        },
        "criterion_support_regression_note" => "W1/W2 independent verifier regressions are executed separately; this query never upgrades declared_only to verified_support.",
        "empty_domains" => empty_domains.uniq,
        "self_declared_promotions" => self_declared_promotions.uniq
      }
      [checks, mismatches, observations, observations["self_declared_promotions"], observations["empty_domains"]]
    end

    def deep_copy(value)
      JSON.parse(JSON.generate(value))
    end

    def build_graph(root, provenance, keys, now, expected_commit)
      RailsFormal::SpecViews::ProvenanceGraph.new(
        root: root, provenance: provenance, reviewer_keys: keys,
        now: now, expected_commit: expected_commit
      ).to_h
    end

    def canonical_edges(edges)
      Array(edges).map do |edge|
        {
          "edge_id" => edge["edge_id"], "from" => edge["from"], "to" => edge["to"],
          "kind" => edge["kind"], "link_status" => edge["link_status"],
          "support_status" => edge["support_status"]
        }
      end.sort_by { |edge| edge["edge_id"].to_s }
    end

    def planned_commands(expectations)
      specs = REGRESSION_TESTS + cli_specs(expectations)
      specs.map do |spec|
        {
          "id" => spec.fetch("id"),
          "task" => spec.fetch("task"),
          "command" => spec.fetch("argv"),
          "mode" => "planned",
          "exit_code" => nil,
          "expected_exit_code" => spec.fetch("expected_exit_code", 0),
          "status" => "not_run",
          "timeout_seconds" => nil,
          "stdout_sha256" => nil,
          "stderr_sha256" => nil,
          "duration_ms" => nil,
          "test_summary" => nil
        }
      end
    end

    def cli_specs(expectations)
      prov = expectations.fetch("provenance_path")
      keys = expectations.fetch("reviewer_keys_path")
      rule = expectations.fetch("rule_id")
      changed = expectations.dig("expected_change_impact", "changed_path")
      now = expectations.fetch("now")
      commit = expectations.fetch("expected_commit")
      [
        {
          "id" => "RF41.W3.cli_rule_query",
          "task" => "RF41.W3",
          "command_kind" => "rule_query",
          "argv" => ["ruby", "tools/spec_views.rb", "rule-query",
                     "--provenance", prov, "--rule", rule, "--changed-path", changed,
                     "--root", "<ROOT>", "--reviewer-keys", keys, "--now", now,
                     "--expected-commit", commit, "--output", "<ARTIFACTS>/rule_query_cli.json",
                     "--markdown", "<ARTIFACTS>/rule_query_cli.md"],
          "expected_exit_code" => 0,
          "stdout_contains" => []
        },
        {
          "id" => "RF41.W3.cli_rule_query_unknown",
          "task" => "RF41.W3",
          "command_kind" => "rule_query_unknown",
          "argv" => ["ruby", "tools/spec_views.rb", "rule-query",
                     "--provenance", prov, "--rule", expectations.dig("expected_negative", "unknown_rule"),
                     "--root", "<ROOT>", "--reviewer-keys", keys, "--now", now,
                     "--expected-commit", commit, "--output", "<ARTIFACTS>/rule_query_unknown_cli.json"],
          "expected_exit_code" => 1,
          "stdout_contains" => []
        },
        {
          "id" => "RF41.W3.cli_comprehension_rule",
          "task" => "RF41.W3",
          "command_kind" => "comprehension_rule",
          "argv" => ["ruby", "tools/spec_views.rb", "comprehension",
                     "--study", "test/fixtures/spec_views/comprehension_study.json",
                     "--rule-provenance", prov, "--rule", rule, "--changed-path", changed,
                     "--root", "<ROOT>", "--reviewer-keys", keys, "--now", now,
                     "--expected-commit", commit, "--output", "<ARTIFACTS>/comprehension_rule.json",
                     "--rule-markdown", "<ARTIFACTS>/comprehension_rule.md"],
          "expected_exit_code" => 0,
          "stdout_contains" => []
        },
        {
          "id" => "RF41.W3.cli_rails_demo_help",
          "task" => "RF41.W3",
          "command_kind" => "rails_demo_help",
          "argv" => ["ruby", "tools/rails_demo.rb", "--help"],
          "expected_exit_code" => 0,
          "stdout_contains" => ["RF41.W3", "--rule-provenance", "--rule-id"]
        }
      ]
    end

    def run_commands(root, work_dir, timeout_seconds, expectations)
      commands = REGRESSION_TESTS.map { |spec| run_test_command(root, spec, timeout_seconds) }
      cli_specs(expectations).each do |spec|
        commands << run_cli_command(root, spec, work_dir, timeout_seconds)
      end
      commands
    end

    def expanded_cli_argv(root, work_dir, spec)
      spec.fetch("argv").map do |arg|
        if arg == "<ROOT>"
          root
        elsif arg == "<ARTIFACTS>"
          work_dir
        elsif arg.is_a?(String) && arg.start_with?("<ARTIFACTS>/")
          File.join(work_dir, arg.delete_prefix("<ARTIFACTS>/"))
        else
          arg
        end
      end
    end

    def run_test_command(root, spec, timeout_seconds)
      argv = [RbConfig.ruby, *spec.fetch("argv")]
      started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
      stdout = ""
      stderr = ""
      exit_code = nil
      timed_out = false
      begin
        Timeout.timeout(timeout_seconds) do
          stdout, stderr, status = Open3.capture3(*argv, chdir: root)
          exit_code = status.exitstatus
        end
      rescue Timeout::Error
        timed_out = true
      rescue SystemCallError => error
        stderr = "#{error.class}: #{error.message}"
      end
      duration_ms = ((Process.clock_gettime(Process::CLOCK_MONOTONIC) - started) * 1000).round
      summary = parse_test_summary(stdout + "\n" + stderr)
      expected_exit = spec.fetch("expected_exit_code", 0)
      passed = !timed_out && exit_code == expected_exit && summary &&
               summary["runs"].to_i.positive? && summary["failures"].to_i.zero? &&
               summary["errors"].to_i.zero? && summary["skips"].to_i.zero?
      status_label = if timed_out
                       "timeout"
                     elsif passed
                       "passed"
                     elsif exit_code == 0 && summary.nil?
                       "unknown"
                     else
                       "failed"
                     end
      {
        "id" => spec.fetch("id"),
        "task" => spec.fetch("task"),
        "command" => ["ruby", *spec.fetch("argv")],
        "mode" => "executed",
        "exit_code" => exit_code,
        "expected_exit_code" => expected_exit,
        "status" => status_label,
        "timed_out" => timed_out,
        "timeout_seconds" => timeout_seconds,
        "duration_ms" => duration_ms,
        "stdout_sha256" => Digest::SHA256.hexdigest(stdout.to_s),
        "stderr_sha256" => Digest::SHA256.hexdigest(stderr.to_s),
        "test_summary" => summary
      }
    end

    def run_cli_command(root, spec, work_dir, timeout_seconds)
      argv = expanded_cli_argv(root, work_dir, spec)
      ruby_index = argv.index("ruby")
      argv[ruby_index] = RbConfig.ruby if ruby_index
      started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
      stdout = ""
      stderr = ""
      exit_code = nil
      timed_out = false
      begin
        Timeout.timeout(timeout_seconds) do
          stdout, stderr, status = Open3.capture3(*argv, chdir: root)
          exit_code = status.exitstatus
        end
      rescue Timeout::Error
        timed_out = true
      rescue SystemCallError => error
        stderr = "#{error.class}: #{error.message}"
      end
      duration_ms = ((Process.clock_gettime(Process::CLOCK_MONOTONIC) - started) * 1000).round
      expected_exit = spec.fetch("expected_exit_code", 0)
      markers_ok = Array(spec["stdout_contains"]).all? { |marker| stdout.include?(marker) }
      passed = !timed_out && exit_code == expected_exit && markers_ok
      display = portable_display(argv, root, work_dir)
      {
        "id" => spec.fetch("id"),
        "task" => spec.fetch("task"),
        "command" => display,
        "mode" => "executed",
        "exit_code" => exit_code,
        "expected_exit_code" => expected_exit,
        "status" => timed_out ? "timeout" : (passed ? "passed" : "failed"),
        "timed_out" => timed_out,
        "timeout_seconds" => timeout_seconds,
        "duration_ms" => duration_ms,
        "stdout_sha256" => Digest::SHA256.hexdigest(stdout.to_s),
        "stderr_sha256" => Digest::SHA256.hexdigest(stderr.to_s),
        "stdout_contains" => Array(spec["stdout_contains"]),
        "test_summary" => nil
      }
    end

    def portable_display(argv, root, work_dir)
      root_norm = File.expand_path(root)
      work_norm = File.expand_path(work_dir)
      result = []
      argv.each_with_index do |arg, index|
        expanded = arg.is_a?(String) ? File.expand_path(arg) : nil
        if index.zero? && expanded == File.expand_path(RbConfig.ruby)
          result << "ruby"
        elsif expanded == work_norm
          result << "<artifacts>"
        elsif expanded && expanded.start_with?("#{work_norm}#{File::SEPARATOR}")
          relative = expanded.delete_prefix("#{work_norm}#{File::SEPARATOR}").tr("\\", "/")
          result << "<artifacts>/#{relative}"
        elsif expanded == root_norm
          result << "<root>"
        elsif expanded && expanded.start_with?("#{root_norm}#{File::SEPARATOR}")
          relative = expanded.delete_prefix("#{root_norm}#{File::SEPARATOR}").tr("\\", "/")
          result << relative
        else
          result << arg
        end
      end
      result
    end

    def build_input_artifacts(root, expectations_abs, provenance_path, keys_path, provenance)
      paths = [expectations_abs, provenance_path, keys_path]
      Array(provenance).each do |_section, entries|
        next unless entries.is_a?(Array)

        entries.each do |entry|
          next unless entry.is_a?(Hash) && entry["path"].is_a?(String) && !entry["path"].start_with?("external:")

          paths << File.expand_path(entry["path"], root)
        end
      end
      paths << File.join(root, "rails_formal/schemas/provenance-graph.schema.json")
      paths << File.join(root, "rails_formal/schemas/rule-evidence-query.schema.json")
      paths.uniq.map do |absolute|
        next unless File.file?(absolute)

        {
          "path" => relative_path(root, absolute),
          "sha256" => file_sha256(absolute),
          "bytes" => File.size(absolute)
        }
      end.compact.sort_by { |row| row["path"] }
    end

    def build_output_artifacts(work_dir)
      candidates = [
        ["query_json", "rule_query_BR1.json"],
        ["query_markdown", "rule_query_BR1.md"],
        ["cli_query_json", "rule_query_cli.json"],
        ["cli_query_markdown", "rule_query_cli.md"],
        ["cli_unknown_json", "rule_query_unknown_cli.json"],
        ["comprehension_json", "comprehension_rule.json"],
        ["comprehension_markdown", "comprehension_rule.md"]
      ]
      candidates.filter_map do |role, name|
        absolute = File.join(work_dir, name)
        next unless File.file?(absolute)

        {
          "role" => role,
          "name" => name,
          "path" => name,
          "sha256" => file_sha256(absolute),
          "bytes" => File.size(absolute)
        }
      end
    end

    def relative_path(root, absolute)
      root_norm = File.expand_path(root)
      absolute_norm = File.expand_path(absolute)
      prefix = "#{root_norm}#{File::SEPARATOR}"
      if absolute_norm.start_with?(prefix)
        absolute_norm.delete_prefix(prefix).tr("\\", "/")
      else
        File.basename(absolute_norm)
      end
    end

    def parse_test_summary(text)
      match = text.match(/^(\d+) runs, (\d+) assertions, (\d+) failures, (\d+) errors, (\d+) skips/m)
      return nil unless match

      {
        "runs" => match[1].to_i,
        "assertions" => match[2].to_i,
        "failures" => match[3].to_i,
        "errors" => match[4].to_i,
        "skips" => match[5].to_i
      }
    end

    def command_status(commands, id)
      command = commands.find { |entry| entry["id"] == id }
      return "not_run" unless command

      command["status"] == "passed" ? "passed" : command["status"]
    end
  end
end
