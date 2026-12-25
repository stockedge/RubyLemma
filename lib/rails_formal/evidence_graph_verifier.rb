# frozen_string_literal: true

require "digest"
require "json"
require "time"
require_relative "trusted_approval"

module RailsFormal
  # Independent checker for the #41 v3 rule evidence graph (RF41.W2).
  #
  # This module deliberately does NOT call ProvenanceGraph. It re-derives node
  # identity, explicit source-referenced edges, file/span digests, commit
  # binding, cycles, orphan rules, support statuses, approval bindings, and the
  # graph status directly from the raw provenance document and the filesystem.
  # A self-reported status=valid in the emitted graph is never trusted.
  module EvidenceGraphVerifier
    SECTION_KINDS = {
      "business_rules" => "business_rule",
      "approved_specs" => "approved_spec",
      "requirements" => "requirement",
      "specs" => "spec",
      "tests" => "test",
      "rspec" => "rspec",
      "code" => "code",
      "contracts" => "contract",
      "quint" => "quint",
      "lean" => "lean",
      "proofs" => "proof",
      "counterexamples" => "counterexample",
      "assumptions" => "assumption",
      "dependencies" => "dependency"
    }.freeze
    SECTIONS = SECTION_KINDS.keys.freeze
    RELATIONS = {
      "business_rules" => %w[dependencies spec_ids assumption_ids],
      "approved_specs" => %w[rule_ids requirement_ids assumption_ids],
      "requirements" => %w[dependencies assumption_ids],
      "specs" => %w[requirement_ids rule_ids assumption_ids],
      "tests" => %w[spec_ids rspec_ids assumption_ids],
      "rspec" => %w[spec_ids code_ids assumption_ids],
      "code" => %w[test_ids rspec_ids spec_ids assumption_ids],
      "contracts" => %w[spec_ids code_ids assumption_ids],
      "quint" => %w[spec_ids assumption_ids dependency_ids],
      "lean" => %w[spec_ids contract_ids assumption_ids],
      "proofs" => %w[spec_ids contract_ids assumption_ids],
      "counterexamples" => %w[spec_ids requirement_ids rule_ids],
      "assumptions" => [],
      "dependencies" => []
    }.freeze
    RELATION_TARGETS = {
      "business_rules" => {
        "dependencies" => %w[business_rule dependency],
        "spec_ids" => %w[approved_spec spec],
        "assumption_ids" => %w[assumption]
      },
      "approved_specs" => {
        "rule_ids" => %w[business_rule],
        "requirement_ids" => %w[requirement],
        "assumption_ids" => %w[assumption]
      },
      "requirements" => {
        "dependencies" => %w[requirement business_rule],
        "assumption_ids" => %w[assumption]
      },
      "specs" => {
        "requirement_ids" => %w[requirement],
        "rule_ids" => %w[business_rule],
        "assumption_ids" => %w[assumption]
      },
      "tests" => {
        "spec_ids" => %w[spec approved_spec],
        "rspec_ids" => %w[rspec],
        "assumption_ids" => %w[assumption]
      },
      "rspec" => {
        "spec_ids" => %w[approved_spec spec],
        "code_ids" => %w[code],
        "assumption_ids" => %w[assumption]
      },
      "code" => {
        "test_ids" => %w[test rspec],
        "rspec_ids" => %w[rspec],
        "spec_ids" => %w[approved_spec spec],
        "assumption_ids" => %w[assumption]
      },
      "contracts" => {
        "spec_ids" => %w[spec approved_spec],
        "code_ids" => %w[code],
        "assumption_ids" => %w[assumption]
      },
      "quint" => {
        "spec_ids" => %w[approved_spec spec],
        "assumption_ids" => %w[assumption],
        "dependency_ids" => %w[dependency business_rule]
      },
      "lean" => {
        "spec_ids" => %w[approved_spec spec],
        "contract_ids" => %w[contract],
        "assumption_ids" => %w[assumption]
      },
      "proofs" => {
        "spec_ids" => %w[spec approved_spec],
        "contract_ids" => %w[contract],
        "assumption_ids" => %w[assumption]
      },
      "counterexamples" => {
        "spec_ids" => %w[spec approved_spec],
        "requirement_ids" => %w[requirement],
        "rule_ids" => %w[business_rule]
      },
      "assumptions" => {},
      "dependencies" => {}
    }.freeze
    APPROVED_INTENT_KINDS = %w[business_rule requirement approved_spec].freeze
    RULE_COVERAGE_KINDS = %w[
      approved_spec spec code rspec test lean proof quint contract counterexample
    ].freeze
    REQUIRED_GRAPH_FIELDS = %w[
      schema_version kind graph_version graph_digest status nodes edges
      forward_edges backward_edges duplicate_nodes invalid_node_ids
      type_mismatched_edges ambiguous_references duplicate_edges self_loops
      missing_links mismatched_support external_nodes cycles stale_links drift
      source_span_issues source_span_drift target_commit different_commit_evidence
      commit_unbound_nodes commit_binding_errors orphan_rules unproven_links
      unsourced_edge_declarations unresolved_contradictions approved_intent
      unverified_approvals revoked_approvals stale_approvals inferred_hypotheses
      unapproved_requirements unsupported_schema_versions assumptions limitations
    ].freeze
    CHECK_IDS = %w[
      graph_identity_and_schema typed_node_identity
      explicit_edges_and_bidirectionality file_hashes_and_source_spans
      commit_binding cycles_and_orphan_rules support_and_unproven_links
      approval_binding status_recomputation
    ].freeze

    def self.verify(**kwargs)
      Verifier.new(**kwargs).report
    end

    class Verifier
      def initialize(root:, provenance:, graph:, reviewer_keys: {}, trusted_reviewers: [],
                     revoked_approval_ids: [], now: Time.now.utc, expected_commit: nil)
        @root = File.expand_path(root)
        @provenance = provenance
        @graph = graph
        @reviewer_keys = reviewer_keys || {}
        @trusted_reviewers = trusted_reviewers || []
        @revoked_approval_ids = Array(revoked_approval_ids).map(&:to_s)
        @now = now
        repository = @provenance["repository"].is_a?(Hash) ? @provenance["repository"] : {}
        declared_commit = @provenance["commit"] || repository["commit"] || repository["revision"]
        @declared_commit = declared_commit && !declared_commit.to_s.strip.empty? ? declared_commit.to_s : nil
        @expected_commit = expected_commit && !expected_commit.to_s.strip.empty? ? expected_commit.to_s : nil
        @target_commit = @expected_commit || @declared_commit
        @failures = Hash.new { |hash, key| hash[key] = [] }
        @evidence = {}
      end

      def report
        sections = @provenance.transform_keys(&:to_s)
        expected_nodes = derive_nodes(sections)
        expected_by_id = {}
        expected_nodes.each { |node| expected_by_id[node["id"]] ||= node }
        expected_edges = derive_edges(sections, expected_by_id)
        expected_lists = derive_issue_lists(sections, expected_nodes, expected_edges, expected_by_id)

        check_graph_shape
        check_nodes(expected_nodes)
        check_edges(expected_edges)
        check_files_and_spans(expected_nodes)
        check_commit_binding(expected_nodes, expected_lists)
        check_cycles_and_orphans(sections, expected_nodes, expected_edges, expected_lists)
        check_support_and_unproven(expected_edges, expected_by_id, expected_lists)
        check_approvals(expected_nodes, expected_lists)
        check_status(sections, expected_nodes, expected_edges, expected_lists)

        checks = CHECK_IDS.map do |id|
          rows = @failures[id]
          { "id" => id, "status" => rows.empty? ? "passed" : "failed", "failures" => rows }
        end
        errors = CHECK_IDS.flat_map { |id| @failures[id].map { |message| "#{id}: #{message}" } }
        {
          "schema_version" => 1,
          "kind" => "rails_formal_evidence_graph_independent_verification",
          "verifier" => "independent_reimplementation_v1",
          "status" => errors.empty? ? "passed" : "failed",
          "checks" => checks,
          "errors" => errors,
          "expected" => @evidence,
          "observed" => {
            "status" => @graph["status"],
            "node_count" => Array(@graph["nodes"]).length,
            "edge_count" => Array(@graph["edges"]).length
          },
          "limitations" => [
            "This verifier checks declaration, source-reference, hash/span, commit, cycle, orphan, support-status, and approval consistency against the supplied provenance and files.",
            "It does not prove that a declared-but-unattested link semantically entails a business rule, and a passed result is not whole-system truth."
          ]
        }
      end

      private

      def fail!(check, message)
        @failures[check] << message
      end

      def derive_nodes(sections)
        nodes = []
        sections.each do |section, entries|
          next unless SECTIONS.include?(section)

          kind = SECTION_KINDS.fetch(section)
          Array(entries).each do |entry|
            entry = {} unless entry.is_a?(Hash)
            raw_id = entry["id"].to_s
            local_id = if raw_id.include?(":")
              raw_id.split(":", 2).last
            else
              raw_id
            end
            id = "#{kind}:#{local_id}"
            nodes << build_expected_node(section, kind, local_id, id, entry)
          end
        end
        nodes
      end

      def build_expected_node(section, kind, local_id, id, entry)
        path = entry["path"]
        expected = entry["sha256"] || entry["expected_sha256"]
        actual = nil
        status = if path.nil?
          %w[assumption dependency].include?(kind) ? "declared" : "unverified"
        elsif path.to_s.start_with?("external:")
          "external"
        else
          absolute = File.expand_path(path, @root)
          if !absolute.start_with?("#{@root}/") && absolute != @root
            "invalid_path"
          elsif !File.file?(absolute)
            "missing"
          else
            actual = Digest::SHA256.file(absolute).hexdigest
            if expected && actual != expected
              "drift"
            elsif expected.nil?
              "unverified"
            else
              "present"
            end
          end
        end

        span = entry["source_span"] || entry["span"]
        span_status = "not_applicable"
        span_digest = nil
        span_issue = nil
        if span
          unless span.is_a?(Hash)
            span_status = "invalid"
            span_issue = { "type" => "invalid_span", "reason" => "source_span must be an object" }
            status = "invalid_span"
          else
            start_line = span["start_line"]
            end_line = span["end_line"]
            unless start_line.is_a?(Integer) && end_line.is_a?(Integer) && start_line >= 1 && end_line >= start_line
              span_status = "invalid"
              span_issue = {
                "type" => "invalid_span",
                "span" => span,
                "reason" => "source_span requires integer start_line/end_line with 1 <= start_line <= end_line"
              }
              status = "invalid_span"
            end
            if span_issue.nil?
              span_absolute = path.nil? ? nil : File.expand_path(path, @root)
              inside_root = span_absolute && (span_absolute.start_with?("#{@root}/") || span_absolute == @root)
              if inside_root && File.file?(span_absolute)
                lines = File.readlines(span_absolute)
                if end_line > lines.length
                  span_status = "out_of_range"
                  span_issue = {
                    "type" => "invalid_span",
                    "span" => span,
                    "line_count" => lines.length,
                    "reason" => "source_span end_line exceeds file line count"
                  }
                  status = "invalid_span"
                else
                  span_digest = Digest::SHA256.hexdigest(lines[(start_line - 1)...end_line].join)
                  expected_span_digest = entry["source_span_sha256"] || span["sha256"]
                  if expected_span_digest && expected_span_digest.to_s != span_digest
                    span_status = "mismatch"
                    span_issue = {
                      "type" => "source_span_drift",
                      "span" => { "start_line" => start_line, "end_line" => end_line },
                      "expected_sha256" => expected_span_digest.to_s,
                      "actual_sha256" => span_digest,
                      "reason" => "source_span content digest does not match expected source span"
                    }
                    status = "drift" if status == "present"
                  elsif expected_span_digest
                    span_status = "present"
                  else
                    span_status = "unattested"
                  end
                end
              elsif status != "present" && status != "drift"
                span_status = "unverified"
              end
            end
          end
        end

        commit_status = "unchecked"
        if @target_commit
          commit_values = [entry["commit"], entry["revision"]].compact.map(&:to_s).reject(&:empty?)
          if path.nil? || path.to_s.strip.empty?
            commit_status = "not_required"
          elsif commit_values.empty?
            commit_status = "unbound"
            status = "stale_commit" if status == "present"
          elsif commit_values.all? { |value| value == @target_commit }
            commit_status = "matched"
          else
            commit_status = "mismatched"
            status = "stale_commit" if status == "present"
          end
        end

        approval = verify_approval(section, kind, local_id, entry, actual, expected)
        verification_status = if status != "present"
          "unverified"
        elsif entry["execution_status"] == "failed" || entry["execution_status"] == "unknown"
          entry["execution_status"]
        elsif entry["lean_verified"] == true || entry["execution_status"] == "passed" || entry["attestation_verified"] == true
          "verified"
        else
          "present_unattested"
        end

        {
          "id" => id,
          "kind" => kind,
          "local_id" => local_id,
          "path" => path,
          "revision" => entry["revision"],
          "commit" => entry["commit"],
          "source_span" => span,
          "source_span_sha256" => span_digest,
          "source_span_status" => span_status,
          "source_span_issue" => span_issue,
          "commit_status" => commit_status,
          "version" => entry["version"],
          "hash" => actual,
          "expected_sha256" => expected,
          "status" => status,
          "verification_status" => verification_status,
          "drift" => status == "drift",
          "approver" => approval[:approver],
          "approved" => approval[:approved],
          "approval_status" => approval[:status],
          "intent_kind" => approval[:intent_kind],
          "property_id" => entry["property_id"],
          "target_property" => entry["target_property"],
          "subject_property" => entry["subject_property"],
          "target_spec_sha256" => entry["target_spec_sha256"],
          "theorem_name" => entry["theorem_name"],
          "verification_scope" => entry["verification_scope"],
          "statement" => entry["statement"]
        }
      end

      def verify_approval(section, kind, local_id, entry, actual_hash, expected_hash)
        record = entry["approval_record"] || entry["approval"]
        claims_approved = entry["approved"] == true || entry["intent_kind"] == "approved"
        requires_approval = claims_approved || section == "approved_specs"
        if record.is_a?(Hash)
          if record["revoked"] == true || !record["revoked_at"].to_s.strip.empty? ||
             @revoked_approval_ids.include?(record["approval_id"].to_s)
            return { status: "revoked", approved: false, intent_kind: "revoked", approver: record["reviewer"] }
          end

          content_sha = actual_hash || expected_hash
          expected = {}
          subject_bound = false
          if record.key?("requirement_id")
            expected["requirement_id"] = local_id
            subject_bound = true
          end
          if record.key?("subject")
            expected["subject"] = local_id
            subject_bound = true
          end
          if kind == "business_rule" && record.key?("rule_id")
            expected["rule_id"] = local_id
            subject_bound = true
          end
          if kind == "approved_spec" && !subject_bound
            return { status: "unverified_approval", approved: false, intent_kind: "unverified", approver: record["reviewer"] }
          end

          if entry["version"] && !entry["version"].to_s.strip.empty?
            expected["version"] = entry["version"]
          end
          if content_sha
            expected["sha256"] = content_sha
          end
          if entry["property_id"] && !entry["property_id"].to_s.strip.empty?
            expected["property_id"] = entry["property_id"] if kind == "approved_spec" || record.key?("property_id")
          end
          if entry["statement"] && record.key?("statement_sha256")
            expected["statement_sha256"] = Digest::SHA256.hexdigest(entry["statement"].to_s)
          end
          if kind == "approved_spec"
            rule_ids = Array(entry["rule_ids"]).map(&:to_s)
            record_rule = record["rule_id"]
            record_rule = Array(record["rule_ids"]).first if record_rule.nil? && record.key?("rule_ids")
            if rule_ids.any? && (record_rule.nil? || !rule_ids.include?(record_rule.to_s))
              return { status: "unverified_approval", approved: false, intent_kind: "unverified", approver: record["reviewer"] }
            end
          end

          begin
            verified = TrustedApproval.verify(
              record,
              reviewer_keys: @reviewer_keys,
              trusted_reviewers: @trusted_reviewers,
              now: @now,
              revoked_ids: @revoked_approval_ids,
              expected: expected,
              required_authority: "approve_spec",
              subject_scope: local_id
            )
            return { status: "unverified_approval", approved: false, intent_kind: "unverified", approver: record["reviewer"] } if record["reason"].to_s.strip.empty?

            { status: "verified_approved", approved: true, intent_kind: "approved", approver: verified["reviewer"] }
          rescue TrustedApproval::Invalid => e
            msg = e.message.to_s
            st = if msg.include?("revoked")
              "revoked"
            elsif msg.include?("does not match") || msg.include?("expired") || msg.include?("not yet valid")
              "stale_approval"
            else
              "unverified_approval"
            end
            { status: st, approved: false, intent_kind: st == "revoked" ? "revoked" : "unverified", approver: record["reviewer"] }
          end
        elsif requires_approval
          { status: "unverified_approval", approved: false, intent_kind: "unverified", approver: entry["approver"] }
        elsif entry["intent_kind"] == "inferred" || entry["basis_kind"] == "inferred_hypothesis"
          { status: "inferred_hypothesis", approved: false, intent_kind: "inferred", approver: nil }
        elsif %w[business_rule requirement].include?(kind)
          { status: "unapproved", approved: false, intent_kind: "unapproved", approver: nil }
        else
          { status: "not_applicable", approved: false, intent_kind: entry["intent_kind"], approver: nil }
        end
      end

      def resolve_ref(raw_ref, allowed_kinds, known_ids)
        ref = raw_ref.to_s
        if ref.include?(":")
          ref_kind, = ref.split(":", 2)
          return [ref, :type_mismatch, ref_kind] unless allowed_kinds.include?(ref_kind)

          [ref, nil, nil]
        elsif allowed_kinds.length == 1
          ["#{allowed_kinds.first}:#{ref}", nil, nil]
        else
          candidates = allowed_kinds.map { |kind| "#{kind}:#{ref}" }.select { |id| known_ids.key?(id) }
          if candidates.length > 1
            [ref, :ambiguous, candidates]
          elsif candidates.length == 1
            [candidates.first, nil, nil]
          else
            ["#{allowed_kinds.first}:#{ref}", nil, nil]
          end
        end
      end

      def derive_edges(sections, nodes_by_id)
        known_ids = nodes_by_id.keys.to_h { |id| [id, true] }
        edges = []
        sections.each do |section, entries|
          next unless SECTIONS.include?(section)

          kind = SECTION_KINDS.fetch(section)
          Array(entries).each do |entry|
            entry = {} unless entry.is_a?(Hash)
            from_id = "#{kind}:#{entry['id'].to_s.include?(':') ? entry['id'].to_s.split(':', 2).last : entry['id']}"
            source_node = nodes_by_id[from_id]
            RELATIONS.fetch(section, []).each do |relation|
              allowed_kinds = RELATION_TARGETS.fetch(section).fetch(relation)
              relation_name = relation == "dependencies" ? "dependency" : relation.delete_suffix("s")
              edge_kind = "#{kind}_#{relation_name}"
              Array(entry[relation]).each do |raw_ref|
                target_id, error, detail = resolve_ref(raw_ref, allowed_kinds, known_ids)
                target_node = nodes_by_id[target_id]
                support = expected_support(source_node, target_node)
                edges << {
                  "from" => from_id,
                  "to" => target_id,
                  "kind" => edge_kind,
                  "relation" => relation,
                  "error" => error,
                  "detail" => detail,
                  "support_status" => support[:status],
                  "support_reason" => support[:reason]
                }
              end
            end
          end
        end
        edges
      end

      def expected_support(source_node, target_node)
        return { status: "unverified", reason: "source or target node missing" } unless source_node && target_node
        return { status: "unverified", reason: "source node status is #{source_node['status']}" } unless source_node["status"] == "present"

        src_prop = source_node["target_property"] || source_node["subject_property"]
        tgt_prop = target_node["property_id"] || target_node["target_property"]
        if src_prop && !src_prop.to_s.strip.empty? && tgt_prop && !tgt_prop.to_s.strip.empty? && src_prop.to_s != tgt_prop.to_s
          return { status: "mismatched_subject", reason: "source binds to property #{src_prop.inspect} but linked target is #{tgt_prop.inspect}" }
        end

        src_spec_sha = source_node["target_spec_sha256"]
        if src_spec_sha && target_node["hash"] && src_spec_sha != target_node["hash"]
          return { status: "mismatched_subject", reason: "source target_spec_sha256 does not match linked target hash" }
        end

        if source_node["verification_status"] == "verified" &&
           ((!src_prop.to_s.strip.empty? && src_prop.to_s == tgt_prop.to_s) ||
            (src_spec_sha && src_spec_sha == target_node["hash"]))
          { status: "verified_support", reason: "verified execution/proof bound to target subject" }
        else
          { status: "declared_only", reason: "link declared with valid file hash; semantic support not independently verified" }
        end
      end

      def derive_issue_lists(sections, expected_nodes, expected_edges, nodes_by_id)
        duplicate_nodes = expected_nodes.group_by { |node| node["id"] }.select { |_id, rows| rows.length > 1 }.keys
        missing = expected_edges.reject { |edge| nodes_by_id.key?(edge["to"]) }
        self_loops = expected_edges.select { |edge| edge["from"] == edge["to"] }
        type_mismatch = expected_edges.select { |edge| edge["error"] == :type_mismatch }
        ambiguous = expected_edges.select { |edge| edge["error"] == :ambiguous }
        seen = {}
        duplicate_edges = expected_edges.select do |edge|
          key = [edge["from"], edge["to"], edge["kind"]]
          duplicate = seen.key?(key)
          seen[key] = true
          duplicate
        end
        mismatched_support = expected_edges.select { |edge| edge["support_status"] == "mismatched_subject" }
        cycles = expected_cycles(expected_nodes, expected_edges)
        neighbors = Hash.new { |hash, key| hash[key] = [] }
        expected_edges.each do |edge|
          neighbors[edge["from"]] << edge["to"]
          neighbors[edge["to"]] << edge["from"]
        end
        orphan_rules = expected_nodes.select { |node| node["kind"] == "business_rule" }.map { |node| node["id"] }.uniq.select do |id|
          neighbors[id].none? { |other| RULE_COVERAGE_KINDS.include?(other.split(":", 2).first.to_s) }
        end
        source_span_issues = expected_nodes.filter_map do |node|
          issue = node["source_span_issue"]
          issue ? issue.merge("node" => node["id"]) : nil
        end
        source_span_drift = source_span_issues.select { |row| row["type"] == "source_span_drift" }.map { |row| row["node"] }.uniq
        different_commit = expected_nodes.select { |node| node["commit_status"] == "mismatched" }.map do |node|
          {
            "id" => node["id"],
            "expected_commit" => @target_commit,
            "actual_commit" => node["commit"] || node["revision"],
            "commit" => node["commit"],
            "revision" => node["revision"]
          }
        end
        commit_unbound = expected_nodes.select { |node| node["commit_status"] == "unbound" }.map { |node| node["id"] }
        commit_errors = if @expected_commit && @declared_commit && @expected_commit != @declared_commit
          [{
            "expected_commit" => @expected_commit,
            "declared_commit" => @declared_commit,
            "reason" => "provenance document commit differs from the expected target commit"
          }]
        else
          []
        end
        unsourced = expected_unsourced_edges
        {
          duplicate_nodes: duplicate_nodes,
          missing_links: missing,
          self_loops: self_loops,
          type_mismatched_edges: type_mismatch,
          ambiguous_references: ambiguous,
          duplicate_edges: duplicate_edges,
          mismatched_support: mismatched_support,
          cycles: cycles,
          orphan_rules: orphan_rules,
          source_span_issues: source_span_issues,
          source_span_drift: source_span_drift,
          different_commit_evidence: different_commit,
          commit_unbound_nodes: commit_unbound,
          commit_binding_errors: commit_errors,
          unsourced_edge_declarations: unsourced
        }
      end

      def expected_unsourced_edges
        rows = []
        if @provenance.key?("edges")
          value = @provenance["edges"]
          if value.is_a?(Array)
            value.each { |edge| rows << { "source" => "provenance.edges", "edge" => edge } }
          elsif !value.nil?
            rows << { "source" => "provenance.edges", "edge" => value, "reason" => "edge declaration must be an array" }
          end
        end
        %w[summary edge_summary link_summary].each do |key|
          value = @provenance[key]
          next unless value.is_a?(Hash)
          next unless value.key?("edges") || value.key?("links")

          field = value.key?("edges") ? "edges" : "links"
          list = value[field]
          if list.is_a?(Array)
            list.each { |edge| rows << { "source" => "provenance.#{key}.#{field}", "edge" => edge } }
          elsif !list.nil?
            rows << { "source" => "provenance.#{key}.#{field}", "edge" => list, "reason" => "edge declaration must be an array" }
          end
        end
        rows
      end

      def expected_cycles(nodes, edges)
        adjacency = edges.group_by { |edge| edge["from"] }.transform_values { |rows| rows.map { |row| row["to"] } }
        visiting = {}
        visited = {}
        found = []
        walk = lambda do |node, path|
          return if visited[node]

          if visiting[node]
            start = path.index(node) || 0
            found << (path[start..] + [node])
            return
          end
          visiting[node] = true
          Array(adjacency[node]).each { |child| walk.call(child, path + [node]) }
          visiting.delete(node)
          visited[node] = true
        end
        nodes.map { |node| node["id"] }.each { |id| walk.call(id, []) }
        found.uniq
      end

      def canonical(value)
        case value
        when Hash
          value.keys.map(&:to_s).sort.each_with_object({}) do |key, out|
            original = value.key?(key) ? key : value.keys.find { |candidate| candidate.to_s == key }
            out[key] = canonical(value[original])
          end
        when Array
          value.map { |item| canonical(item) }
        else
          value
        end
      end

      def check_graph_shape
        id = "graph_identity_and_schema"
        unless @graph.is_a?(Hash)
          fail!(id, "graph must be an object")
          return
        end
        missing = REQUIRED_GRAPH_FIELDS.reject { |field| @graph.key?(field) }
        fail!(id, "missing required graph fields: #{missing.join(', ')}") unless missing.empty?
        fail!(id, "expected schema_version 3, got #{@graph['schema_version'].inspect}") unless @graph["schema_version"] == 3
        fail!(id, "expected kind rails_formal_provenance_graph, got #{@graph['kind'].inspect}") unless @graph["kind"] == "rails_formal_provenance_graph"
        expected_digest = Digest::SHA256.hexdigest(JSON.generate(canonical(@provenance)))
        fail!(id, "graph_digest does not match canonical provenance document") unless @graph["graph_digest"] == expected_digest
      end

      def check_nodes(expected_nodes)
        id = "typed_node_identity"
        graph_nodes = Array(@graph["nodes"])
        fail!(id, "node count mismatch: expected #{expected_nodes.length}, got #{graph_nodes.length}") unless graph_nodes.length == expected_nodes.length
        compared = [expected_nodes.length, graph_nodes.length].min
        compared.times do |index|
          expected = expected_nodes[index]
          actual = graph_nodes[index]
          next fail!(id, "node #{index} is not an object") unless actual.is_a?(Hash)

          if actual["id"] != expected["id"]
            fail!(id, "node #{index} id expected #{expected['id'].inspect}, got #{actual['id'].inspect}")
            next
          end
          %w[kind local_id path status verification_status hash expected_sha256 drift source_span
             source_span_sha256 source_span_status commit_status approved approval_status intent_kind
             commit revision].each do |field|
            fail!(id, "node #{expected['id']} field #{field} expected #{expected[field].inspect}, got #{actual[field].inspect}") unless actual[field] == expected[field]
          end
        end
      end

      def check_edges(expected_edges)
        id = "explicit_edges_and_bidirectionality"
        graph_edges = Array(@graph["edges"])
        fail!(id, "edge count mismatch: expected #{expected_edges.length}, got #{graph_edges.length}") unless graph_edges.length == expected_edges.length
        compared = [expected_edges.length, graph_edges.length].min
        compared.times do |index|
          expected = expected_edges[index]
          actual = graph_edges[index]
          next fail!(id, "edge #{index} is not an object") unless actual.is_a?(Hash)

          %w[from to kind support_status].each do |field|
            fail!(id, "edge #{index} #{field} expected #{expected[field].inspect}, got #{actual[field].inspect}") unless actual[field] == expected[field]
          end
          fail!(id, "edge #{index} direction must be forward") unless actual["direction"] == "forward"
          fail!(id, "edge #{index} link_status must be declared") unless actual["link_status"] == "declared"
          fail!(id, "edge #{index} missing edge_id") if actual["edge_id"].to_s.empty?
        end
        forward_ids = graph_edges.map { |edge| edge["edge_id"] }
        fail!(id, "duplicate forward edge_id values are not allowed") unless forward_ids.uniq.length == forward_ids.length
        forward_rows = Array(@graph["forward_edges"])
        backward_rows = Array(@graph["backward_edges"])
        fail!(id, "forward_edges must equal edges") unless forward_rows == graph_edges
        fail!(id, "backward_edges count mismatch") unless backward_rows.length == graph_edges.length
        backward_rows.each do |edge|
          original = graph_edges.find { |row| row["edge_id"] == edge["edge_id"] }
          if original.nil?
            fail!(id, "backward edge_id #{edge['edge_id'].inspect} does not exist in forward edges")
            next
          end
          fail!(id, "backward edge #{edge['edge_id']} must reverse source/target") unless edge["from"] == original["to"] && edge["to"] == original["from"]
          fail!(id, "backward edge #{edge['edge_id']} must keep forward edge_id and direction=backward") unless edge["direction"] == "backward"
        end
      end

      def check_files_and_spans(expected_nodes)
        id = "file_hashes_and_source_spans"
        graph_nodes = Array(@graph["nodes"]).select { |node| node.is_a?(Hash) }
        graph_nodes.each do |node|
          expected = expected_nodes.find { |candidate| candidate["id"] == node["id"] }
          next if expected.nil?

          fail!(id, "node #{node['id']} path/hash/status mismatch with filesystem") unless node["hash"] == expected["hash"] && node["status"] == expected["status"]
          fail!(id, "node #{node['id']} source_span digest/status mismatch") unless
            node["source_span_sha256"] == expected["source_span_sha256"] && node["source_span_status"] == expected["source_span_status"]
        end
        @evidence["expected_source_span_drift"] = expected_nodes.filter_map do |node|
          node["id"] if node["source_span_status"] == "mismatch"
        end
        if Array(@graph["source_span_drift"]) != @evidence["expected_source_span_drift"]
          fail!(id, "source_span_drift list does not match independently recomputed span mismatches")
        end
      end

      def check_commit_binding(expected_nodes, expected_lists)
        id = "commit_binding"
        fail!(id, "target_commit expected #{@target_commit.inspect}, got #{@graph['target_commit'].inspect}") unless @graph["target_commit"] == @target_commit
        actual_mismatch = Array(@graph["different_commit_evidence"]).map { |row| row.is_a?(Hash) ? row["id"] : row }
        expected_mismatch = expected_lists.fetch(:different_commit_evidence).map { |row| row["id"] }
        fail!(id, "different_commit_evidence mismatch: expected #{expected_mismatch.inspect}, got #{actual_mismatch.inspect}") unless actual_mismatch == expected_mismatch
        fail!(id, "commit_unbound_nodes mismatch") unless Array(@graph["commit_unbound_nodes"]) == expected_lists.fetch(:commit_unbound_nodes)
        fail!(id, "commit_binding_errors mismatch") unless Array(@graph["commit_binding_errors"]).length == expected_lists.fetch(:commit_binding_errors).length
        expected_nodes.each do |node|
          fail!(id, "node #{node['id']} commit_status expected #{node['commit_status'].inspect}") unless
            Array(@graph["nodes"]).any? { |row| row.is_a?(Hash) && row["id"] == node["id"] && row["commit_status"] == node["commit_status"] }
        end
        @evidence["expected_different_commit_evidence"] = expected_mismatch
        @evidence["expected_commit_unbound_nodes"] = expected_lists.fetch(:commit_unbound_nodes)
      end

      def check_cycles_and_orphans(_sections, expected_nodes, expected_edges, expected_lists)
        id = "cycles_and_orphan_rules"
        expected_cycles = expected_lists.fetch(:cycles)
        actual_cycles = Array(@graph["cycles"])
        if expected_cycles.empty?
          fail!(id, "graph reports cycles #{actual_cycles.inspect} but independent graph has none") unless actual_cycles.empty?
        else
          fail!(id, "independent graph has #{expected_cycles.length} cycle(s) but graph reports none") if actual_cycles.empty?
          actual_cycles.each do |cycle|
            next fail!(id, "cycle entry must be an array") unless cycle.is_a?(Array) && cycle.length >= 2
            fail!(id, "cycle #{cycle.inspect} does not close") unless cycle.first == cycle.last
            cycle.each_cons(2) do |from, to|
              unless expected_edges.any? { |edge| edge["from"] == from && edge["to"] == to }
                fail!(id, "cycle edge #{from} -> #{to} is not an explicit source-referenced edge")
              end
            end
          end
        end
        expected_orphans = expected_lists.fetch(:orphan_rules)
        fail!(id, "orphan_rules mismatch: expected #{expected_orphans.inspect}, got #{Array(@graph['orphan_rules']).inspect}") unless Array(@graph["orphan_rules"]) == expected_orphans
        @evidence["expected_orphan_rules"] = expected_orphans
        @evidence["expected_cycles"] = expected_cycles
        @evidence["expected_edge_tuples"] = expected_edges.map { |edge| [edge["from"], edge["to"], edge["kind"]] }
      end

      def check_support_and_unproven(expected_edges, _expected_by_id, expected_lists)
        id = "support_and_unproven_links"
        graph_edges = Array(@graph["edges"]).select { |edge| edge.is_a?(Hash) }
        graph_edges.each do |edge|
          expected = expected_edges.find do |row|
            row["from"] == edge["from"] && row["to"] == edge["to"] && row["kind"] == edge["kind"]
          end
          if expected.nil?
            fail!(id, "edge #{edge['from']} -> #{edge['to']} (#{edge['kind']}) has no explicit source reference field")
            next
          end
          fail!(id, "edge #{edge['edge_id']} support_status expected #{expected['support_status'].inspect}, got #{edge['support_status'].inspect}") unless edge["support_status"] == expected["support_status"]
        end
        expected_unproven = graph_edges.reject { |edge| edge["support_status"] == "verified_support" }.map { |edge| edge["edge_id"] }
        actual_unproven = Array(@graph["unproven_links"]).map { |row| row.is_a?(Hash) ? row["edge_id"] : row }
        fail!(id, "unproven_links mismatch") unless actual_unproven == expected_unproven
        expected_mismatch = graph_edges.select { |edge| edge["support_status"] == "mismatched_subject" }.length
        fail!(id, "mismatched_support count mismatch") unless Array(@graph["mismatched_support"]).length == expected_mismatch
        fail!(id, "missing_links mismatch") unless Array(@graph["missing_links"]).length == expected_lists.fetch(:missing_links).length
        fail!(id, "self_loops mismatch") unless Array(@graph["self_loops"]).length == expected_lists.fetch(:self_loops).length
        fail!(id, "duplicate_edges mismatch") unless Array(@graph["duplicate_edges"]).length == expected_lists.fetch(:duplicate_edges).length
        fail!(id, "type_mismatched_edges mismatch") unless Array(@graph["type_mismatched_edges"]).length == expected_lists.fetch(:type_mismatched_edges).length
        fail!(id, "ambiguous_references mismatch") unless Array(@graph["ambiguous_references"]).length == expected_lists.fetch(:ambiguous_references).length
        @evidence["expected_unproven_link_count"] = expected_unproven.length
      end

      def check_approvals(expected_nodes, _expected_lists)
        id = "approval_binding"
        expected_approved = expected_nodes.select { |node| node["approval_status"] == "verified_approved" }.map { |node| node["id"] }
        fail!(id, "approved_intent mismatch: expected #{expected_approved.inspect}, got #{Array(@graph['approved_intent']).inspect}") unless Array(@graph["approved_intent"]) == expected_approved
        expected_approved.each do |node_id|
          fail!(id, "approved_intent #{node_id} is not cryptographically verified by TrustedApproval") unless expected_nodes.any? { |node| node["id"] == node_id && node["approved"] == true }
        end
        {
          "unverified_approvals" => "unverified_approval",
          "revoked_approvals" => "revoked",
          "stale_approvals" => "stale_approval"
        }.each do |field, approval_status|
          expected = expected_nodes.select { |node| node["approval_status"] == approval_status }.map { |node| node["id"] }
          fail!(id, "#{field} mismatch: expected #{expected.inspect}, got #{Array(@graph[field]).inspect}") unless Array(@graph[field]) == expected
        end
        expected_unapproved = expected_nodes.select do |node|
          APPROVED_INTENT_KINDS.include?(node["kind"]) && node["approval_status"] != "verified_approved"
        end.map { |node| node["id"] }
        fail!(id, "unapproved_requirements mismatch") unless Array(@graph["unapproved_requirements"]) == expected_unapproved
      end

      def check_status(sections, expected_nodes, expected_edges, expected_lists)
        id = "status_recomputation"
        duplicates = expected_lists.fetch(:duplicate_nodes)
        graph_node_ids = Array(@graph["nodes"]).map { |node| node.is_a?(Hash) ? node["id"] : nil }
        expected_duplicate_ids = duplicates.uniq
        actual_duplicate_ids = Array(@graph["duplicate_nodes"]).map { |row| row.is_a?(Hash) ? row["id"] : row }.uniq
        fail!(id, "duplicate_nodes mismatch") unless actual_duplicate_ids == expected_duplicate_ids
        fail!(id, "duplicate nodes were silently collapsed") if expected_nodes.length != graph_node_ids.length

        stale = expected_nodes.select do |node|
          %w[missing drift unverified external invalid_path invalid_span stale_commit].include?(node["status"])
        end.map { |node| node["id"] } +
                expected_lists.fetch(:missing_links).map { |edge| "#{edge['from']} -> #{edge['to']}" }
        contradictions = Array(@provenance["contradictions"]).select { |row| row.is_a?(Hash) && row["status"] != "resolved" }
        inferred = expected_nodes.select { |node| node["intent_kind"] == "inferred" }
        unapproved = expected_nodes.select do |node|
          APPROVED_INTENT_KINDS.include?(node["kind"]) && node["approval_status"] != "verified_approved"
        end
        external = expected_nodes.select { |node| node["status"] == "external" }
        invalid = expected_lists.fetch(:cycles).any? ||
                  expected_lists.fetch(:missing_links).any? || contradictions.any? ||
                  duplicates.any? || expected_lists.fetch(:type_mismatched_edges).any? ||
                  expected_lists.fetch(:ambiguous_references).any? || expected_lists.fetch(:duplicate_edges).any? ||
                  expected_lists.fetch(:self_loops).any? || expected_lists.fetch(:mismatched_support).any? ||
                  expected_nodes.any? { |node| node["approval_status"] == "revoked" } ||
                  expected_nodes.any? { |node| %w[invalid_path invalid_span missing].include?(node["status"]) } ||
                  expected_lists.fetch(:commit_binding_errors).any? ||
                  expected_lists.fetch(:unsourced_edge_declarations).any? ||
                  unsupported_schema_version?
        expected_status = if invalid
          "invalid"
        elsif stale.any? || inferred.any? || unapproved.any? || external.any? ||
              expected_nodes.any? { |node| %w[unverified_approval stale_approval].include?(node["approval_status"]) } ||
              expected_lists.fetch(:orphan_rules).any? ||
              expected_lists.fetch(:different_commit_evidence).any? ||
              expected_lists.fetch(:commit_unbound_nodes).any? ||
              expected_nodes.any? { |node| node["status"] == "unverified" }
          "needs_review"
        else
          "valid"
        end
        fail!(id, "status recomputed as #{expected_status.inspect}, graph self-reports #{@graph['status'].inspect}") unless @graph["status"] == expected_status
        fails = %w[
          type_mismatched_edges ambiguous_references duplicate_edges self_loops
          missing_links mismatched_support
        ].any? do |field|
          Array(@graph[field]).length != expected_lists.fetch(field.to_sym).length
        end
        fail!(id, "structured issue counts disagree with independent recomputation") if fails
        @evidence["expected_status"] = expected_status
        @evidence["expected_node_count"] = expected_nodes.length
        @evidence["expected_edge_count"] = expected_edges.length
        @evidence["expected_schema_version"] = 3
        @evidence["unsupported_schema_version"] = unsupported_schema_version?
        @evidence["input_section_count"] = sections.length
      end

      def unsupported_schema_version?
        version = @provenance["schema_version"]
        !version.nil? && ![1, 2, 3].include?(version)
      end
    end
  end
end
