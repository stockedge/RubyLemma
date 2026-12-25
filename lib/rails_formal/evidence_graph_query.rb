# frozen_string_literal: true

require "digest"
require "json"
require "time"
require_relative "spec_views"

module RailsFormal
  # Issue #41 RF41.W3: human/Agent query and display for one business rule's
  # rationale and change impact over a versioned v3 ProvenanceGraph. It never
  # upgrades declared_only/unproven links or self-declared approvals and keeps
  # undeclared dependencies explicitly out of scope.
  module EvidenceGraphQuery
    SCHEMA_VERSION = 1
    KIND = "rails_formal_rule_evidence_query"
    RELATED_ISSUES = %w[#41 #84 #95 #198 #43].freeze
    VALID_STATUSES = %w[
      valid needs_review invalid unknown_rule ambiguous_rule invalid_reference invalid_graph
    ].freeze

    class InvalidInput < ArgumentError; end

    module_function

    def from_provenance(root:, provenance:, rule_id:, changed_paths: [], reviewer_keys: {},
                        trusted_reviewers: [], revoked_approval_ids: [], now: Time.now.utc,
                        expected_commit: nil)
      graph = RailsFormal::SpecViews::ProvenanceGraph.new(
        root: root, provenance: provenance, reviewer_keys: reviewer_keys,
        trusted_reviewers: trusted_reviewers, revoked_approval_ids: revoked_approval_ids,
        now: now, expected_commit: expected_commit
      ).to_h
      query(graph, rule_id: rule_id, changed_paths: changed_paths)
    end

    def query(graph, rule_id:, changed_paths: [])
      normalized_paths = normalize_changed_paths(changed_paths)
      unless graph.is_a?(Hash) && graph["kind"] == "rails_formal_provenance_graph" &&
             graph["schema_version"] == 3
        return empty_result(
          status: "invalid_graph", graph_status: "invalid", graph: nil,
          rule_resolution: {
            "input" => rule_id.to_s, "qualified_id" => nil, "status" => "invalid_graph",
            "expected_kind" => "business_rule", "candidates" => []
          },
          changed_paths: normalized_paths,
          limitations: ["Input is not a versioned v3 rails_formal_provenance_graph document."]
        )
      end

      nodes = Array(graph["nodes"]).select { |node| node.is_a?(Hash) && node["id"].is_a?(String) }
      edges = Array(graph["edges"]).select do |edge|
        edge.is_a?(Hash) && edge["from"].is_a?(String) && edge["to"].is_a?(String)
      end
      graph_status = VALID_STATUSES.include?(graph["status"].to_s) && %w[valid needs_review invalid].include?(graph["status"].to_s) ? graph["status"] : "invalid"
      resolution = resolve_rule(rule_id, nodes)

      if resolution.fetch("status") != "resolved"
        status = case resolution.fetch("status")
                 when "unknown" then "unknown_rule"
                 when "ambiguous" then "ambiguous_rule"
                 else "invalid_reference"
                 end
        return empty_result(
          status: status, graph_status: graph_status, graph: graph,
          rule_resolution: resolution, changed_paths: normalized_paths,
          limitations: [resolution_error_text(resolution)]
        )
      end

      rule_id_qualified = resolution.fetch("qualified_id")
      rule_node = nodes.find { |node| node["id"] == rule_id_qualified }
      nodes_by_id = nodes.group_by { |node| node["id"] }
      incoming = Hash.new { |hash, key| hash[key] = [] }
      outgoing = Hash.new { |hash, key| hash[key] = [] }
      edges.each do |edge|
        outgoing[edge["from"]] << edge["to"]
        incoming[edge["to"]] << edge["from"]
      end
      supporting = walk(rule_id_qualified, incoming).sort
      dependency = walk(rule_id_qualified, outgoing).sort
      trace_ids = undirected_walk(rule_id_qualified, edges).sort
      trace_ids = ([rule_id_qualified] + trace_ids).uniq.sort
      trace_nodes = trace_ids.flat_map { |id| nodes_by_id[id] || [] }
      relevant_edges = edges.select do |edge|
        trace_ids.include?(edge["from"]) && trace_ids.include?(edge["to"])
      end
      unproven = relevant_edges.reject { |edge| edge["support_status"] == "verified_support" }.map do |edge|
        {
          "edge_id" => edge["edge_id"],
          "from" => edge["from"],
          "to" => edge["to"],
          "kind" => edge["kind"],
          "support_status" => edge["support_status"],
          "support_reason" => edge["support_reason"]
        }
      end

      rationale = {
        "by_kind" => trace_nodes.group_by { |node| node.fetch("kind") }.sort.to_h do |kind, rows|
          [kind, rows.sort_by { |node| [node.fetch("id"), node["version"].to_s, node["hash"].to_s] }]
        end,
        "supporting_node_ids" => supporting,
        "dependency_node_ids" => dependency,
        "trace_node_ids" => trace_ids,
        "missing_trace_node_ids" => trace_ids.reject { |id| nodes_by_id.key?(id) },
        "edges" => relevant_edges,
        "assumptions" => Array(graph["assumptions"]).select { |row| row.is_a?(Hash) && trace_ids.include?(row["node"]) },
        "unresolved_contradictions" => Array(graph["unresolved_contradictions"]),
        "approved_information" => filter_ids(graph["approved_intent"], trace_ids),
        "inferred_hypotheses" => filter_ids(graph["inferred_hypotheses"], trace_ids),
        "unverified_approvals" => filter_ids(graph["unverified_approvals"], trace_ids),
        "revoked_approvals" => filter_ids(graph["revoked_approvals"], trace_ids),
        "stale_approvals" => filter_ids(graph["stale_approvals"], trace_ids),
        "unapproved_requirements" => filter_ids(graph["unapproved_requirements"], trace_ids),
        "external_nodes" => filter_ids(graph["external_nodes"], trace_ids),
        "unproven_links" => unproven,
        "drift" => filter_ids(graph["drift"], trace_ids),
        "source_span_drift" => filter_ids(graph["source_span_drift"], trace_ids),
        "source_span_issues" => Array(graph["source_span_issues"]).select do |row|
          row.is_a?(Hash) && trace_ids.include?(row["node"])
        end,
        "cycles" => Array(graph["cycles"]).select do |cycle|
          Array(cycle).any? { |id| trace_ids.include?(id) }
        end,
        "orphan_rules" => filter_ids(graph["orphan_rules"], trace_ids),
        "different_commit_evidence" => Array(graph["different_commit_evidence"]).select do |row|
          row.is_a?(Hash) && trace_ids.include?(row["id"])
        end,
        "commit_unbound_nodes" => filter_ids(graph["commit_unbound_nodes"], trace_ids),
        "commit_binding_errors" => Array(graph["commit_binding_errors"]),
        "mismatched_support" => Array(graph["mismatched_support"]).select do |row|
          row.is_a?(Hash) && (trace_ids.include?(row["from"]) || trace_ids.include?(row["to"]))
        end,
        "unsourced_edge_declarations" => Array(graph["unsourced_edge_declarations"]),
        "stale_links" => Array(graph["stale_links"]).select do |row|
          text = row.to_s
          trace_ids.any? { |id| text.include?(id) }
        end,
        "graph_limitations" => Array(graph["limitations"])
      }

      summary = {
        "graph_status" => graph_status,
        "graph_version" => graph["graph_version"],
        "graph_digest" => graph["graph_digest"],
        "node_count" => trace_nodes.length,
        "edge_count" => relevant_edges.length,
        "evidence_kinds" => trace_nodes.map { |node| node["kind"] }.uniq.sort,
        "support_status_counts" => sorted_counts(relevant_edges.map { |edge| edge["support_status"] }),
        "verification_status_counts" => sorted_counts(trace_nodes.map { |node| node["verification_status"] }),
        "approval_status_counts" => sorted_counts(trace_nodes.map { |node| node["approval_status"] }),
        "unproven_link_count" => unproven.length,
        "verified_support_edge_ids" => relevant_edges.select { |edge| edge["support_status"] == "verified_support" }.map { |edge| edge["edge_id"] },
        "declared_only_edge_ids" => relevant_edges.select { |edge| edge["support_status"] == "declared_only" }.map { |edge| edge["edge_id"] }
      }

      change_impact = compute_change_impact(
        graph: graph, nodes_by_id: nodes_by_id, nodes: nodes, edges: edges,
        trace_ids: trace_ids, relevant_edges: relevant_edges,
        rule_id: rule_id_qualified, changed_paths: normalized_paths
      )

      status = graph_status
      empty_result(
        status: status, graph_status: graph_status, graph: graph,
        rule_resolution: resolution, changed_paths: normalized_paths,
        rule: rule_node, rationale: rationale, summary: summary,
        change_impact: change_impact
      )
    end

    def list_text(values)
      items = Array(values).map(&:to_s).reject(&:empty?)
      items.empty? ? "none" : items.join(", ")
    end

    def render_markdown(result)
      rule = result["rule"]
      lines = []
      lines << "# Rule evidence trace: #{rule && rule['id'] || result.dig('rule_resolution', 'input')}"
      lines << ""
      lines << "- Query status: `#{result['status']}`"
      lines << "- Graph status: `#{result['graph_status']}`"
      lines << "- Graph version: `#{result['graph_version']}`"
      lines << "- Graph digest: `#{result['graph_digest']}`"
      lines << "- Rule resolution: `#{result.dig('rule_resolution', 'status')}`"
      if rule
        lines << "- Rule statement: #{rule['statement'] || rule['label']}"
        lines << "- Rule version/path: `#{rule['version']}` / `#{rule['path']}`"
        lines << "- Rule hash: `#{rule['hash']}`"
        lines << "- Rule commit/status: `#{rule['commit']}` / `#{rule['commit_status']}`"
        lines << "- Rule approval: `#{rule['approval_status']}` (approver: #{rule['approver'].inspect})"
        lines << "- Rule approval error: #{rule['approval_error']}" if rule["approval_error"]
      else
        lines << "- Rule resolution candidates: #{Array(result.dig('rule_resolution', 'candidates')).inspect}"
      end
      lines << "- Related issues: #{Array(result['related_issues']).join(' ')}"
      lines << ""

      rationale = result.fetch("rationale")
      lines << "## Approved information vs hypotheses"
      lines << "- Approved information: #{list_text(rationale['approved_information'])}"
      lines << "- Inferred hypotheses (not approved intent): #{list_text(rationale['inferred_hypotheses'])}"
      lines << "- Unverified approvals: #{list_text(rationale['unverified_approvals'])}"
      lines << "- Revoked approvals: #{list_text(rationale['revoked_approvals'])}"
      lines << "- Stale approvals: #{list_text(rationale['stale_approvals'])}"
      lines << "- Unapproved requirements: #{list_text(rationale['unapproved_requirements'])}"
      lines << ""

      lines << "## Supporting evidence"
      lines << "| Kind | Node | Status | Verification | Approval | Path | Hash |"
      lines << "| --- | --- | --- | --- | --- | --- | --- |"
      rationale.fetch("by_kind").each do |kind, rows|
        rows.each do |node|
          lines << "| #{kind} | `#{node['id']}` | #{node['status']} | #{node['verification_status']} | #{node['approval_status']} | `#{node['path']}` | `#{node['hash']}` |"
        end
      end
      lines << ""

      lines << "## Declared links"
      rationale.fetch("edges").each do |edge|
        lines << "- `#{edge['edge_id']}`: `#{edge['from']}` -> `#{edge['to']}` (#{edge['kind']}) link=#{edge['link_status']} support=#{edge['support_status']} reason=#{edge['support_reason']}"
      end
      lines << "- Unproven links: #{rationale.fetch('unproven_links').length}"
      lines << ""

      lines << "## Assumptions and dependencies"
      rationale.fetch("assumptions").each do |row|
        lines << "- `#{row['node']}`: #{row['assumption']}"
      end
      dependency_ids = rationale.fetch("by_kind").fetch("dependency", []).map { |node| node["id"] }
      lines << "- Dependency nodes: #{list_text(dependency_ids)}"
      lines << ""

      lines << "## Unresolved contradictions and gaps"
      lines << "- Unresolved contradictions: #{rationale.fetch('unresolved_contradictions').length}"
      rationale.fetch("unresolved_contradictions").each { |row| lines << "  - #{row.inspect}" }
      lines << "- Cycles: #{rationale.fetch('cycles').length}"
      lines << "- Drift nodes: #{list_text(rationale['drift'])}"
      lines << "- Source span drift: #{list_text(rationale['source_span_drift'])}"
      lines << "- Orphan rules: #{list_text(rationale['orphan_rules'])}"
      lines << "- Different commit evidence: #{list_text(rationale['different_commit_evidence'].map { |row| row.is_a?(Hash) ? row['id'] : row })}"
      lines << "- Commit unbound nodes: #{list_text(rationale['commit_unbound_nodes'])}"
      lines << "- External nodes (never verified): #{list_text(rationale['external_nodes'])}"
      lines << ""

      impact = result.fetch("change_impact")
      lines << "## Change impact"
      lines << "- Changed paths: #{list_text(impact['changed_paths'])}"
      lines << "- Impact status: `#{impact['status']}`"
      lines << "- Matched paths: #{impact['matched_paths'].map { |row| "#{row['path']} -> #{row['node_ids'].join(',')}" }.join('; ').then { |text| text.empty? ? 'none' : text }}"
      lines << "- Unmapped paths (outside declared graph): #{list_text(impact['unmapped_paths'])}"
      lines << "- Directly affected nodes: #{list_text(impact['directly_affected_nodes'])}"
      lines << "- Affected nodes: #{list_text(impact['affected_nodes'])}"
      lines << "- Affected rules: #{list_text(impact['affected_rules'])}"
      lines << "- Affects queried rule: #{impact['affects_queried_rule']}"
      lines << "- Checks to run:"
      impact.fetch("checks_to_run").each do |check|
        lines << "  - `#{check['id']}`: #{check['check']} (#{check['reason']})"
      end
      lines << "- Rule change scope nodes: #{list_text(impact['rule_change_scope_nodes'])}"
      lines << ""

      lines << "## Boundaries"
      Array(result["limitations"]).each { |item| lines << "- #{item}" }
      lines << "- Declared-only links are not verified support; status=valid does not prove all business semantics."
      lines.join("\n")
    end

    def normalize_changed_paths(paths)
      Array(paths).map do |raw|
        path = raw.to_s.tr("\\", "/").strip
        raise InvalidInput, "changed path must be a non-empty repository-relative path" if path.empty?
        raise InvalidInput, "changed path must be repository-relative: #{path}" if path.start_with?("/") || path.match?(/\A[A-Za-z]:/)
        raise InvalidInput, "changed path must be repository-relative and must not contain '..': #{path}" if path.split("/").include?("..")
        path = path.sub(%r{\A\./}, "")
        raise InvalidInput, "changed path must be normalized: #{raw}" if path.split("/").include?(".") || path.empty?
        path
      end.uniq.sort
    end

    def resolve_rule(rule_id, nodes)
      input = rule_id.to_s
      if input.strip.empty?
        return {
          "input" => input, "qualified_id" => nil, "status" => "unknown",
          "expected_kind" => "business_rule", "candidates" => []
        }
      end
      if input.include?(":")
        kind, local = input.split(":", 2)
        if kind != "business_rule"
          candidates = nodes.select { |node| node["kind"] == kind && node["local_id"] == local }.map { |node| node["id"] }.uniq.sort
          return {
            "input" => input, "qualified_id" => nil, "status" => "type_mismatch",
            "expected_kind" => "business_rule", "candidates" => candidates
          }
        end
        candidates = nodes.select { |node| node["id"] == input }
        qualified = input
      else
        candidates = nodes.select { |node| node["kind"] == "business_rule" && node["local_id"] == input }
        qualified = candidates.length == 1 ? candidates.first["id"] : "business_rule:#{input}"
      end
      candidate_ids = candidates.map { |node| node["id"] }.sort
      status = if candidates.empty?
                 "unknown"
               elsif candidates.length > 1
                 "ambiguous"
               else
                 "resolved"
               end
      {
        "input" => input,
        "qualified_id" => status == "resolved" ? qualified : nil,
        "status" => status,
        "expected_kind" => "business_rule",
        "candidates" => candidate_ids
      }
    end

    def walk(start, adjacency)
      visited = {}
      queue = Array(adjacency[start]).dup
      until queue.empty?
        node = queue.shift
        next if node == start || visited[node]

        visited[node] = true
        Array(adjacency[node]).each { |child| queue << child }
      end
      visited.keys
    end

    def undirected_walk(start, edges)
      adjacency = Hash.new { |hash, key| hash[key] = [] }
      edges.each do |edge|
        adjacency[edge["from"]] << edge["to"]
        adjacency[edge["to"]] << edge["from"]
      end
      walk(start, adjacency)
    end

    def filter_ids(value, allowed)
      Array(value).map(&:to_s).select { |id| allowed.include?(id) }.uniq.sort
    end

    def sorted_counts(values)
      values.map { |value| value.to_s }.tally.sort.to_h
    end

    def compute_change_impact(graph:, nodes_by_id:, nodes:, edges:, trace_ids:, relevant_edges:,
                              rule_id:, changed_paths:)
      empty = {
        "changed_paths" => changed_paths,
        "matched_paths" => [],
        "unmapped_paths" => [],
        "directly_affected_nodes" => [],
        "affected_nodes" => [],
        "affected_rules" => [],
        "affects_queried_rule" => false,
        "checks_to_run" => [],
        "affected_unproven_links" => [],
        "affected_drift" => [],
        "affected_source_spans" => [],
        "rule_change_scope_nodes" => trace_ids,
        "rule_change_scope_edge_ids" => relevant_edges.map { |edge| edge["edge_id"] },
        "status" => "not_assessed",
        "limitations" => impact_limitations
      }
      return empty if changed_paths.empty?

      path_to_nodes = Hash.new { |hash, key| hash[key] = [] }
      nodes.each do |node|
        path = node["path"].to_s.tr("\\", "/").sub(%r{\A\./}, "")
        next if path.empty?
        path_to_nodes[path] << node["id"]
      end
      matched = []
      unmapped = []
      changed_paths.each do |path|
        ids = path_to_nodes[path].uniq.sort
        if ids.empty?
          unmapped << path
        else
          matched << { "path" => path, "node_ids" => ids }
        end
      end
      direct = matched.flat_map { |row| row["node_ids"] }.uniq.sort
      adjacency = Hash.new { |hash, key| hash[key] = [] }
      edges.each do |edge|
        adjacency[edge["from"]] << edge["to"]
        adjacency[edge["to"]] << edge["from"]
      end
      affected = {}
      direct.each do |id|
        next if affected[id]

        affected[id] = true
        walk(id, adjacency).each { |other| affected[other] = true unless affected[other] }
      end
      affected_nodes = affected.keys.sort
      affected_rules = affected_nodes.select do |id|
        Array(nodes_by_id[id]).any? { |node| node["kind"] == "business_rule" }
      end
      affected_edges = edges.select do |edge|
        affected.key?(edge["from"]) || affected.key?(edge["to"])
      end
      checks = affected_nodes.filter_map do |id|
        kind = Array(nodes_by_id[id]).first&.fetch("kind", nil) || id.split(":", 2).first
        direct_hit = direct.include?(id)
        {
          "id" => "check:#{id}",
          "node_id" => id,
          "kind" => kind,
          "check" => check_for_kind(kind),
          "reason" => direct_hit ? "changed path directly matches node #{id} in the declared graph" :
                                   "node #{id} is connected to changed path(s) through declared edges"
        }
      end
      affected_drift = affected_nodes.select do |id|
        Array(nodes_by_id[id]).any? { |node| node["status"] == "drift" } ||
          Array(graph["drift"]).include?(id) || Array(graph["source_span_drift"]).include?(id)
      end
      affected_spans = affected_nodes.flat_map do |id|
        Array(nodes_by_id[id]).filter_map do |node|
          next unless node["source_span"].is_a?(Hash)

          {
            "node_id" => node["id"],
            "path" => node["path"],
            "source_span" => node["source_span"],
            "source_span_status" => node["source_span_status"],
            "source_span_sha256" => node["source_span_sha256"]
          }
        end
      end
      {
        "changed_paths" => changed_paths,
        "matched_paths" => matched,
        "unmapped_paths" => unmapped,
        "directly_affected_nodes" => direct,
        "affected_nodes" => affected_nodes,
        "affected_rules" => affected_rules,
        "affects_queried_rule" => affected.key?(rule_id),
        "checks_to_run" => checks,
        "affected_unproven_links" => affected_edges.reject { |edge| edge["support_status"] == "verified_support" }.map do |edge|
          {
            "edge_id" => edge["edge_id"],
            "from" => edge["from"],
            "to" => edge["to"],
            "kind" => edge["kind"],
            "support_status" => edge["support_status"]
          }
        end,
        "affected_drift" => affected_drift.sort,
        "affected_source_spans" => affected_spans,
        "rule_change_scope_nodes" => trace_ids,
        "rule_change_scope_edge_ids" => relevant_edges.map { |edge| edge["edge_id"] },
        "status" => unmapped.empty? ? "complete_for_declared_graph" : "partial_unmapped_changes",
        "limitations" => impact_limitations
      }
    end

    def check_for_kind(kind)
      case kind
      when "business_rule" then "re-review approved specification, rule statement, and intent approval"
      when "approved_spec", "spec" then "re-run proof/model checks and re-validate approval binding"
      when "requirement" then "re-review requirement approval and downstream specification"
      when "code" then "run linked tests/RSpec and re-verify source span binding"
      when "rspec", "test" then "run executable test/RSpec regression"
      when "lean", "proof" then "re-check theorem type, assumptions, and independent kernel evidence"
      when "quint" then "re-run Quint model check within the declared verification scope"
      when "contract" then "re-validate contract binding and linked specification"
      when "counterexample" then "replay the counterexample against the rule and specification"
      when "assumption" then "review assumption validity and approval scope"
      when "dependency" then "review dependency version and downstream impact"
      else "re-inspect the declared evidence node"
      end
    end

    def impact_limitations
      [
        "Impact is limited to paths and edges declared in this graph; undeclared dependencies and files are out of scope.",
        "Path matching is exact against declared node paths; directory/glob changes are not expanded.",
        "The query does not re-run tests or re-prove links; affected nodes are review targets, not confirmed failures."
      ]
    end

    def resolution_error_text(resolution)
      case resolution.fetch("status")
      when "unknown" then "No business_rule node matched #{resolution['input'].inspect}."
      when "ambiguous" then "Unqualified reference #{resolution['input'].inspect} matched multiple business_rule nodes: #{Array(resolution['candidates']).join(', ')}."
      when "type_mismatch" then "Reference #{resolution['input'].inspect} is not a business_rule kind-qualified reference."
      else "Rule could not be resolved."
      end
    end

    def empty_result(status:, graph_status:, graph:, rule_resolution:, changed_paths:,
                     rule: nil, rationale: nil, summary: nil, change_impact: nil,
                     limitations: [])
      rationale ||= {
        "by_kind" => {},
        "supporting_node_ids" => [],
        "dependency_node_ids" => [],
        "trace_node_ids" => [],
        "missing_trace_node_ids" => [],
        "edges" => [],
        "assumptions" => [],
        "unresolved_contradictions" => [],
        "approved_information" => [],
        "inferred_hypotheses" => [],
        "unverified_approvals" => [],
        "revoked_approvals" => [],
        "stale_approvals" => [],
        "unapproved_requirements" => [],
        "external_nodes" => [],
        "unproven_links" => [],
        "drift" => [],
        "source_span_drift" => [],
        "source_span_issues" => [],
        "cycles" => [],
        "orphan_rules" => [],
        "different_commit_evidence" => [],
        "commit_unbound_nodes" => [],
        "commit_binding_errors" => [],
        "mismatched_support" => [],
        "unsourced_edge_declarations" => [],
        "stale_links" => [],
        "graph_limitations" => Array(graph && graph["limitations"])
      }
      summary ||= {
        "graph_status" => graph_status,
        "graph_version" => graph && graph["graph_version"],
        "graph_digest" => graph && graph["graph_digest"],
        "node_count" => 0,
        "edge_count" => 0,
        "evidence_kinds" => [],
        "support_status_counts" => {},
        "verification_status_counts" => {},
        "approval_status_counts" => {},
        "unproven_link_count" => 0,
        "verified_support_edge_ids" => [],
        "declared_only_edge_ids" => []
      }
      change_impact ||= {
        "changed_paths" => changed_paths,
        "matched_paths" => [],
        "unmapped_paths" => [],
        "directly_affected_nodes" => [],
        "affected_nodes" => [],
        "affected_rules" => [],
        "affects_queried_rule" => false,
        "checks_to_run" => [],
        "affected_unproven_links" => [],
        "affected_drift" => [],
        "affected_source_spans" => [],
        "rule_change_scope_nodes" => [],
        "rule_change_scope_edge_ids" => [],
        "status" => "not_assessed",
        "limitations" => impact_limitations
      }
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "status" => status,
        "graph_status" => graph_status,
        "graph_version" => graph && graph["graph_version"],
        "graph_digest" => graph && graph["graph_digest"],
        "rule_resolution" => rule_resolution,
        "rule" => rule,
        "rationale" => rationale,
        "summary" => summary,
        "change_impact" => change_impact,
        "related_issues" => RELATED_ISSUES,
        "limitations" => [
          "This query reads the emitted provenance graph; it does not re-prove semantic support or whole-system business truth.",
          "declared_only links are not verified_support; approved_information contains only cryptographically verified approvals supplied to the graph generator.",
          "Change impact is limited to paths and edges declared in the graph; undeclared dependencies and files outside the scope are not detected.",
          "status=valid certifies graph/query consistency only, not that all declared links are semantically proved.",
          "Neutral fixtures/OSS only; no production or customer data is queried."
        ] + Array(limitations)
      }
    end

    alias display_markdown render_markdown
  end
end
