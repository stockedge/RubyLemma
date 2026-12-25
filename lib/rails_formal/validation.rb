# frozen_string_literal: true

require "digest"
require "json"
require "json-schema"
JSON::Validator.use_multi_json = false

module RailsFormal
  module Validation
    module_function

    SCHEMA_ROOT = File.expand_path("../../rails_formal/schemas", __dir__)

    def artifact_schema!(name, document)
      allowed = %w[evidence candidates run-manifest obligation counterexample impact-analysis golden-set
                   dependency-contract semantic-preservation read-only-inventory
                   workflow-manifest workflow-normative-input defect-registry
                   business-rule-catalog business-rule-inventory neutral-rails-demo
                   priority-defect-catalog extraction-candidates
                   pr-ci-input pr-ci-report pr-ci-anonymous-summary defect-regression
                   extraction-equivalence extraction-effectiveness evidence-connection counterexample-regression
                   mutation-evidence spec-views-evidence semantic-diff-evidence
                   defect-evaluation rule-evidence-query evidence-graph-evidence]
      raise ArgumentError, "unknown artifact schema #{name}" unless allowed.include?(name)

      schema = JSON.parse(File.read(File.join(SCHEMA_ROOT, "#{name}.schema.json")))
      errors = JSON::Validator.fully_validate(schema, document, version: :draft6)
      raise ArgumentError, "JSON Schema #{name} validation failed: #{errors.first(8).join('; ')}" unless errors.empty?

      document
    rescue JSON::Schema::SchemaError => error
      raise ArgumentError, "invalid checked-in JSON Schema #{name}: #{error.message}"
    end

    def dependency_graph!(nodes)
      raise ArgumentError, "dependency graph must be an array" unless nodes.is_a?(Array)
      by_id = nodes.to_h do |node|
        id = node.fetch("id")
        raise ArgumentError, "dependency node ID must be a nonempty string" unless id.is_a?(String) && !id.empty?
        raise ArgumentError, "unknown dependency node kind" unless %w[evidence assumption candidate model proof evaluation].include?(node.fetch("kind"))
        [id, node]
      end
      raise ArgumentError, "dependency node IDs must be unique" unless by_id.length == nodes.length
      nodes.each do |node|
        deps = node.fetch("depends_on", [])
        raise ArgumentError, "depends_on must be an array" unless deps.is_a?(Array)
        missing = deps - by_id.keys
        raise ArgumentError, "unknown dependency: #{missing.first}" unless missing.empty?
      end

      visiting = {}
      visited = {}
      visit = lambda do |id|
        raise ArgumentError, "cyclic proof dependency at #{id}" if visiting[id]
        return if visited[id]

        visiting[id] = true
        by_id.fetch(id).fetch("depends_on", []).each { |dependency| visit.call(dependency) }
        visiting.delete(id)
        visited[id] = true
      end
      by_id.each_key { |id| visit.call(id) }
      nodes
    end

    def read_only_inventory!(document)
      artifact_schema!("read-only-inventory", document)
      document
    end

    def workflow_manifest!(document)
      artifact_schema!("workflow-manifest", document)
      document
    end

    def workflow_normative_input!(document)
      artifact_schema!("workflow-normative-input", document)
      document
    end

    def neutral_rails_demo!(document)
      artifact_schema!("neutral-rails-demo", document)
      raise ArgumentError, "neutral demo must not claim proved specifications" unless document.fetch("proved_specifications").empty?
      raise ArgumentError, "neutral demo proof_status must be not_proved" unless document.fetch("proof_status") == "not_proved"
      if document.key?("rule_evidence")
        evidence = document.fetch("rule_evidence")
        raise ArgumentError, "neutral demo rule_evidence must be an object" unless evidence.is_a?(Hash)
        query = evidence.fetch("query")
        rule_evidence_query!(query)
        raise ArgumentError, "neutral demo rule_evidence status must match query status" unless evidence["status"] == query["status"]
        raise ArgumentError, "neutral demo passed cannot carry non-valid rule evidence" if document["status"] == "passed" && evidence["status"] != "valid"
        raise ArgumentError, "neutral demo passed cannot be marked affected by invalid rule evidence" if document["status"] == "passed" && evidence["affects_report_status"] == true
        artifacts = evidence.fetch("artifacts")
        %w[query_json markdown].each do |key|
          artifact = artifacts.fetch(key)
          path = artifact.fetch("path")
          raise ArgumentError, "neutral demo rule evidence artifact path must be relative" if path.start_with?("/", "\\") || path.include?("..")
          raise ArgumentError, "neutral demo rule evidence artifact digest is malformed" unless artifact.fetch("sha256").match?(/\A[0-9a-f]{64}\z/)
        end
      end
      document
    end

    def rule_evidence_query!(document)
      artifact_schema!("rule-evidence-query", document)
      required_issues = %w[#41 #84 #95 #198 #43]
      missing_issues = required_issues - Array(document.fetch("related_issues"))
      raise ArgumentError, "rule evidence query is missing issue links: #{missing_issues.join(', ')}" unless missing_issues.empty?

      resolution = document.fetch("rule_resolution")
      rule = document["rule"]
      status = document.fetch("status")
      graph_status = document.fetch("graph_status")
      if resolution.fetch("status") == "resolved"
        raise ArgumentError, "resolved rule query must carry a business_rule node" unless rule.is_a?(Hash) && rule["kind"] == "business_rule"
        raise ArgumentError, "resolved rule query qualification mismatch" unless resolution["qualified_id"] == rule["id"]
      else
        raise ArgumentError, "unresolved rule query must not carry a rule node" unless rule.nil?
      end

      if resolution["status"] == "resolved"
        raise ArgumentError, "resolved rule query status must equal graph status" unless status == graph_status
      else
        expected = {
          "unknown" => "unknown_rule", "ambiguous" => "ambiguous_rule",
          "type_mismatch" => "invalid_reference", "invalid_graph" => "invalid_graph"
        }.fetch(resolution["status"], nil)
        raise ArgumentError, "unresolved rule query status is inconsistent" unless status == expected
      end
      raise ArgumentError, "valid rule query requires valid graph status" if status == "valid" && graph_status != "valid"

      rationale = document.fetch("rationale")
      edges = rationale.fetch("edges")
      summary = document.fetch("summary")
      by_kind = rationale.fetch("by_kind")
      node_count = by_kind.values.sum { |rows| Array(rows).length }
      raise ArgumentError, "rule query summary node_count differs from by_kind nodes" unless summary["node_count"] == node_count
      raise ArgumentError, "rule query summary edge_count differs from edges" unless summary["edge_count"] == edges.length
      declared = edges.select { |edge| edge["support_status"] == "declared_only" }.map { |edge| edge["edge_id"] }.sort
      verified = edges.select { |edge| edge["support_status"] == "verified_support" }.map { |edge| edge["edge_id"] }.sort
      raise ArgumentError, "rule query declared_only edge ids differ from edges" unless Array(summary["declared_only_edge_ids"]).sort == declared
      raise ArgumentError, "rule query verified_support edge ids differ from edges" unless Array(summary["verified_support_edge_ids"]).sort == verified
      unproven_count = edges.count { |edge| edge["support_status"] != "verified_support" }
      raise ArgumentError, "rule query unproven_link_count differs from edges" unless summary["unproven_link_count"] == unproven_count
      support_counts = summary.fetch("support_status_counts")
      raise ArgumentError, "rule query support_status_counts do not sum to edges" unless support_counts.values.sum == edges.length
      if Array(rationale.fetch("inferred_hypotheses")).any? { |id| Array(rationale.fetch("approved_information")).include?(id) }
        raise ArgumentError, "rule query mixes inferred hypotheses into approved information"
      end
      approved_ids = Array(rationale.fetch("approved_information"))
      nodes = by_kind.values.flatten(1).select { |node| node.is_a?(Hash) }
      nodes.each do |node|
        next unless approved_ids.include?(node["id"])
        raise ArgumentError, "rule query approved_information contains unverified node #{node['id']}" unless node["approval_status"] == "verified_approved"
      end
      if status == "valid"
        raise ArgumentError, "rule query valid must resolve the rule" unless resolution["status"] == "resolved"
      end

      impact = document.fetch("change_impact")
      changed = Array(impact.fetch("changed_paths"))
      unmapped = Array(impact.fetch("unmapped_paths"))
      if resolution["status"] == "resolved"
        expected_impact_status = if changed.empty?
                                   "not_assessed"
                                 elsif unmapped.empty?
                                   "complete_for_declared_graph"
                                 else
                                   "partial_unmapped_changes"
                                 end
        raise ArgumentError, "rule query change_impact status differs from changed/unmapped paths" unless impact["status"] == expected_impact_status
        raise ArgumentError, "unmapped changed path must be a changed path" unless (unmapped - changed).empty?
      else
        raise ArgumentError, "unresolved rule query must not assess change impact" unless impact["status"] == "not_assessed"
        raise ArgumentError, "unresolved rule query must have no affected nodes" unless Array(impact["affected_nodes"]).empty? && Array(impact["checks_to_run"]).empty?
      end
      affected = Array(impact.fetch("affected_nodes"))
      checks = Array(impact.fetch("checks_to_run"))
      expected_check_ids = affected.map { |id| "check:#{id}" }.sort
      raise ArgumentError, "rule query checks_to_run ids do not match affected_nodes" unless checks.map { |row| row["id"] }.sort == expected_check_ids
      checks.each do |row|
        %w[id node_id kind check reason].each do |key|
          raise ArgumentError, "rule query check #{key} must be non-empty" unless row.fetch(key).is_a?(String) && !row.fetch(key).empty?
        end
      end
      Array(impact["matched_paths"]).each do |row|
        path = row.fetch("path")
        raise ArgumentError, "rule query matched path must be relative" if path.start_with?("/") || path.split("/").include?("..")
      end
      document
    end

    def evidence_graph_evidence!(document)
      artifact_schema!("evidence-graph-evidence", document)
      required_issues = %w[#41 #84 #95 #198 #43]
      missing_issues = required_issues - Array(document.fetch("related_issues"))
      raise ArgumentError, "evidence graph report is missing issue links: #{missing_issues.join(', ')}" unless missing_issues.empty?
      required_criteria = %w[RF41.W1 RF41.W2 RF41.W3 RF.41.C1]
      missing_criteria = required_criteria - Array(document.fetch("criteria"))
      raise ArgumentError, "evidence graph report is missing criteria: #{missing_criteria.join(', ')}" unless missing_criteria.empty?

      proof = document.fetch("proof")
      raise ArgumentError, "evidence graph report proof_status must be not_proved" unless proof["proof_status"] == "not_proved"
      raise ArgumentError, "evidence graph report must not claim theorems in W3" unless Array(proof["theorems"]).empty?
      raise ArgumentError, "evidence graph report assumptions/tcb/unmet must be non-empty" unless
        !Array(proof["assumptions"]).empty? && !Array(proof["tcb"]).empty? && !Array(proof["unmet"]).empty?

      document.fetch("bindings").fetch("independent_expectations").each do |entry|
        raise ArgumentError, "independent expectations must not be generated by implementation" unless entry.fetch("generated_by_implementation") == false
        raise ArgumentError, "independent expectation digest is malformed" unless entry.fetch("sha256").match?(/\A[0-9a-f]{64}\z/)
      end
      document.fetch("bindings").fetch("targets").each_value do |rows|
        rows.each do |row|
          raise ArgumentError, "evidence target #{row['path']} is missing" unless row.fetch("exists") == true
          raise ArgumentError, "evidence target digest is malformed" unless row.fetch("sha256").to_s.match?(/\A[0-9a-f]{64}\z/)
        end
      end

      inputs = document.fetch("inputs").fetch("artifacts")
      raise ArgumentError, "evidence graph report has no input artifacts" if inputs.empty?
      inputs.each do |entry|
        path = entry.fetch("path")
        raise ArgumentError, "input artifact path must be repository-relative" if path.start_with?("/", "\\") || path.match?(/\A[A-Za-z]:/) || path.split(/[\\\/]/).include?("..")
        raise ArgumentError, "input artifact digest is malformed" unless entry.fetch("sha256").match?(/\A[0-9a-f]{64}\z/)
      end
      artifacts = document.fetch("artifacts").fetch("output_artifacts")
      raise ArgumentError, "evidence graph report has no output artifacts" if artifacts.empty?
      artifacts.each do |entry|
        path = entry.fetch("path")
        raise ArgumentError, "output artifact path must be basename/relative" if path.start_with?("/", "\\") || path.match?(/\A[A-Za-z]:/) || path.split(/[\\\/]/).include?("..")
        raise ArgumentError, "output artifact digest is malformed" unless entry.fetch("sha256").match?(/\A[0-9a-f]{64}\z/)
      end

      check = document.fetch("independent_expectations_check")
      if check.fetch("status") == "passed"
        raise ArgumentError, "passed independent check still has mismatches" unless Array(check["mismatches"]).empty?
        raise ArgumentError, "passed independent check still has empty domains" unless Array(check["empty_domains"]).empty?
        raise ArgumentError, "passed independent check still has self-declared promotions" unless Array(check["self_declared_promotions"]).empty?
      end
      observations = document.fetch("observations")
      raise ArgumentError, "observations contain empty domains" unless Array(observations["empty_domains"]).empty?
      raise ArgumentError, "observations contain self-declared promotions" unless Array(observations["self_declared_promotions"]).empty?

      execution = document.fetch("execution")
      commands = execution.fetch("commands")
      raise ArgumentError, "evidence graph report has no executed commands" if commands.empty?
      commands.each do |command|
        expected_exit = command.fetch("expected_exit_code", 0)
        next if command["status"] == "not_run"

        raise ArgumentError, "command #{command['id']} exit code missing" unless command["exit_code"].is_a?(Integer)
        raise ArgumentError, "command #{command['id']} digest malformed" unless
          command["stdout_sha256"].to_s.match?(/\A[0-9a-f]{64}\z/) &&
          command["stderr_sha256"].to_s.match?(/\A[0-9a-f]{64}\z/)
        raise ArgumentError, "command #{command['id']} exit differs from expected" unless command["exit_code"] == expected_exit
        next unless command["status"] == "passed"

        if command["test_summary"]
          summary = command["test_summary"]
          raise ArgumentError, "command #{command['id']} has no test runs" unless summary["runs"].to_i.positive?
          raise ArgumentError, "command #{command['id']} reported failures/errors/skips" unless
            summary["failures"].to_i.zero? && summary["errors"].to_i.zero? && summary["skips"].to_i.zero?
        end
      end

      status = document.fetch("status")
      criteria = document.fetch("criterion_status")
      case status
      when "valid"
        raise ArgumentError, "valid report requires executed mode" unless execution["mode"] == "executed"
        raise ArgumentError, "valid report requires all commands executed and passed" unless execution["all_executed"] == true && execution["all_passed"] == true && execution["status"] == "passed"
        raise ArgumentError, "valid report requires passed independent check" unless check["status"] == "passed"
        raise ArgumentError, "valid report requires empty issues" unless Array(document["issues"]).empty?
        raise ArgumentError, "valid report requires true hash/edge/issue observations" unless
          observations["all_query_node_hashes_match_files"] == true &&
          observations["all_edges_declared_only_not_verified"] == true &&
          observations["markdown_has_issue_links"] == true
        raise ArgumentError, "valid report has non-positive observation counts" unless
          observations["node_count"].to_i.positive? && observations["edge_count"].to_i.positive? &&
          observations["affected_node_count"].to_i.positive? && observations["check_count"].to_i.positive?
        raise ArgumentError, "valid report requires W1/W2/W3 passed and C1 bound" unless
          criteria.dig("RF41.W1", "status") == "passed" && criteria.dig("RF41.W2", "status") == "passed" &&
          criteria.dig("RF41.W3", "status") == "passed" && criteria.dig("RF.41.C1", "status") == "bound"
      when "not_executed"
        raise ArgumentError, "not_executed report must have not_run execution" unless execution["mode"] == "not_run" && execution["all_executed"] == false && execution["all_passed"] == false
        raise ArgumentError, "not_executed report must have not_run RF41.W3 and incomplete C1" unless
          criteria.dig("RF41.W3", "status") == "not_run" && criteria.dig("RF.41.C1", "status") == "incomplete"
      end
      document
    end

    def pr_ci_input!(document)
      artifact_schema!("pr-ci-input", document)
      document
    end

    def pr_ci_anonymous_summary!(document)
      artifact_schema!("pr-ci-anonymous-summary", document)
      if document.fetch("merge_safe")
        unless document.fetch("all_required_gates_passed") &&
               !document.fetch("unverified_dependencies_present") &&
               document.fetch("classification") != "analysis_incomplete"
          raise ArgumentError, "anonymous PR CI summary cannot be merge_safe with unmet gates, unverified dependencies, or incomplete analysis"
        end
      end
      document
    end

    def pr_ci_report!(document)
      artifact_schema!("pr-ci-report", document)
      raise ArgumentError, "PR CI report must not claim proved specifications" unless document.fetch("proved_specifications").empty?
      raise ArgumentError, "PR CI report proof_status must be not_proved" unless document.fetch("proof_status") == "not_proved"
      if document.fetch("merge_safe")
        unless document.fetch("analysis_blockers").empty? &&
               document.fetch("unverified_dependencies").empty? &&
               document.dig("gates", "all_required_passed") == true &&
               %w[safe_change dependency_change].include?(document.fetch("classification"))
          raise ArgumentError, "PR CI report cannot be merge_safe with blockers, unverified dependencies, failed gates, or semantic differences"
        end
      end
      document
    end

    def evidence_connection!(document)
      artifact_schema!("evidence-connection", document)
      raise ArgumentError, "evidence connection proof_status must be not_proved" unless document.fetch("proof_status") == "not_proved"
      raise ArgumentError, "evidence connection must not claim proved theorems" unless document.dig("proof", "theorems").empty?
      related = document.fetch("related_issues")
      %w[#198 #84 #95].each do |issue|
        raise ArgumentError, "evidence connection must bind related issue #{issue}" unless related.include?(issue)
      end
      criteria = document.fetch("criteria")
      %w[RF13.W1 RF13.W2 RF13.W3 RF.13.C1].each do |criterion|
        raise ArgumentError, "evidence connection must bind criterion #{criterion}" unless criteria.include?(criterion)
      end
      denominators = document.fetch("denominators")
      %w[expected_file_denominator expected_chain_roles expected_edges expected_helper_references].each do |key|
        value = denominators.fetch(key)
        raise ArgumentError, "evidence connection #{key} must be a nonempty denominator" unless value.is_a?(Integer) && value.positive?
      end
      status = document.fetch("status")
      connection_status = document.fetch("connection_status")
      issues = document.fetch("issues")
      if status == "valid"
        raise ArgumentError, "valid evidence connection must not report issues" unless issues.empty?
        raise ArgumentError, "valid evidence connection must be verified" unless connection_status == "verified"
        %w[
          missing_expected_files missing_files added_files hash_mismatches unauthorized_exclusions
          unresolved_chain_roles unverified_edges unresolved_helpers missing_assertions
          misattributed_assertions fragment_mismatches
        ].each do |key|
          value = denominators.fetch(key)
          raise ArgumentError, "valid evidence connection requires #{key} == 0" unless value.is_a?(Integer) && value.zero?
        end
        if denominators.fetch("expected_chain_roles") != denominators.fetch("resolved_chain_roles")
          raise ArgumentError, "valid evidence connection must resolve every chain role"
        end
        if denominators.fetch("expected_edges") != denominators.fetch("verified_edges")
          raise ArgumentError, "valid evidence connection must verify every edge"
        end
        if denominators.fetch("expected_helper_references") != denominators.fetch("resolved_helpers")
          raise ArgumentError, "valid evidence connection must resolve every helper reference"
        end
        if denominators.fetch("independent_assertion_denominator").zero? ||
           denominators.fetch("extracted_assertions") != denominators.fetch("independent_assertion_denominator")
          raise ArgumentError, "valid evidence connection requires a complete nonempty assertion denominator"
        end
        raise ArgumentError, "valid evidence connection cannot include unresolved chain roles" unless
          document.dig("chain", "roles").all? { |role| role["status"] == "resolved" }
        raise ArgumentError, "valid evidence connection cannot include unverified edges" unless
          document.dig("chain", "edges").all? { |edge| edge["status"] == "verified" }
        raise ArgumentError, "valid evidence connection cannot include unresolved helpers" unless
          document.dig("helper_resolution", "references").all? { |entry| entry["status"] == "resolved" }
      else
        raise ArgumentError, "invalid evidence connection must report issues" if issues.empty?
        raise ArgumentError, "invalid evidence connection cannot be verified" if connection_status == "verified"
      end
      document
    end

    def business_rule_catalog!(document)
      artifact_schema!("business-rule-catalog", document)
      require_relative "business_rule_inventory" unless defined?(RailsFormal::BusinessRuleInventory)
      RailsFormal::BusinessRuleInventory.validate_catalog!(document)
      document
    end

    def business_rule_inventory!(document)
      artifact_schema!("business-rule-inventory", document)
      require_relative "business_rule_inventory" unless defined?(RailsFormal::BusinessRuleInventory)
      RailsFormal::BusinessRuleInventory.validate!(document)
      document
    end

    def extraction_candidates!(document)
      artifact_schema!("extraction-candidates", document)
      require_relative "extraction_candidates" unless defined?(RailsFormal::ExtractionCandidates)
      RailsFormal::ExtractionCandidates.validate!(document)
      document
    end

    def extraction_equivalence!(document)
      artifact_schema!("extraction-equivalence", document)
      status = document.fetch("status")
      governance = document.fetch("governance")
      raise ArgumentError, "extraction equivalence must forbid auto-apply" unless governance.fetch("auto_apply_forbidden") == true
      raise ArgumentError, "extraction equivalence cannot approve refactoring" unless governance.fetch("approved_for_refactor") == false
      raise ArgumentError, "extraction equivalence cannot claim source modification" unless governance.fetch("source_modified") == false
      raise ArgumentError, "extraction equivalence cannot close the issue" unless governance.fetch("issue_closed") == false
      raise ArgumentError, "intended changes cannot be claimed equivalent" unless governance.dig("intended_specification_changes", "claimed_equivalent") == false

      if status == "proved_under_contract"
        candidates = document.fetch("candidates", [])
        raise ArgumentError, "proved extraction equivalence needs nonempty verified candidates" unless candidates.is_a?(Array) && !candidates.empty?
        candidates.each do |candidate|
          unless candidate["status"] == "proved_under_contract_and_replayed"
            raise ArgumentError, "candidate #{candidate['function_name']} is not proved/replayed"
          end
          unless candidate["contract_status"] == "complete" && candidate["contract_oracle_status"] == "matched"
            raise ArgumentError, "candidate #{candidate['function_name']} contract/oracle is incomplete"
          end
          raise ArgumentError, "candidate #{candidate['function_name']} claims intended spec change equivalence" unless candidate["intended_specification_change"] == false
          raise ArgumentError, "candidate #{candidate['function_name']} lacks theorems" unless candidate["theorems"].is_a?(Array) && !candidate["theorems"].empty?
          raise ArgumentError, "candidate #{candidate['function_name']} lacks assumptions" unless candidate["assumptions"].is_a?(Array) && !candidate["assumptions"].empty?
          raise ArgumentError, "candidate #{candidate['function_name']} lacks unproved boundaries" unless candidate["unproved_boundaries"].is_a?(Array) && !candidate["unproved_boundaries"].empty?
        end

        proofs = document.fetch("proof_name_and_type")
        raise ArgumentError, "proved extraction equivalence needs nonempty proof bindings" unless proofs.is_a?(Array) && !proofs.empty?
        proofs.each do |proof|
          raise ArgumentError, "proof #{proof['theorem_name']} claims no unproved boundary" unless proof["unproved_boundaries"].is_a?(Array) && !proof["unproved_boundaries"].empty?
          raise ArgumentError, "proof #{proof['theorem_name']} depends on sorry" if Array(proof["axioms"]).include?("sorryAx")
          extra = Array(proof["axioms"]) - Array(document.dig("axioms", "allowed"))
          raise ArgumentError, "proof #{proof['theorem_name']} uses disallowed axioms #{extra.join(', ')}" unless extra.empty?
        end
        raise ArgumentError, "axiom audit did not pass" unless document.dig("axioms", "audit_status") == "passed"
        raise ArgumentError, "disallowed axioms recorded" unless Array(document.dig("axioms", "disallowed")).empty?
        raise ArgumentError, "axiom map missing checked theorem" unless proofs.all? { |proof| document.dig("axioms", "by_theorem", proof.fetch("theorem_name").split(".").last).is_a?(Array) }

        commands = document.fetch("commands")
        raise ArgumentError, "proved extraction equivalence has no commands" unless commands.is_a?(Array) && !commands.empty?
        commands.each do |command|
          next if command["id"] == "quint_negative_trace"

          if command["exit_status"] != 0 || command["timed_out"] || command["missing_executable"]
            raise ArgumentError, "command #{command['id']} did not succeed"
          end
        end
        negative_commands = commands.select { |command| command["id"] == "quint_negative_trace" }
        raise ArgumentError, "negative Quint command missing" unless negative_commands.any? { |command| command["exit_status"] != 0 }

        counts = document.fetch("test_counts")
        {
          "pbt_failures" => "positive CRuby failures",
          "rails_mismatches" => "Rails before/after mismatches",
          "quint_replay_mismatches" => "Quint replay mismatches"
        }.each do |key, label|
          raise ArgumentError, "#{label} not zero" unless counts.fetch(key) == 0
        end
        raise ArgumentError, "no CRuby PBT cases executed" unless counts.fetch("pbt_exhaustive_cases").positive? || counts.fetch("pbt_extended_cases").positive?
        raise ArgumentError, "insufficient PBT case count (#{counts['pbt_exhaustive_cases']}+#{counts['pbt_extended_cases']})" unless counts.fetch("pbt_exhaustive_cases") + counts.fetch("pbt_extended_cases") >= 100
        raise ArgumentError, "Rails negative scenario not observed" unless counts.fetch("rails_negative_mismatches").positive?
        raise ArgumentError, "no theorem count" unless counts.fetch("lean_theorems") == proofs.length
        raise ArgumentError, "no Quint trace replay steps" unless counts.fetch("quint_replayed_steps").positive?

        observations = document.fetch("native_observations")
        raise ArgumentError, "missing CRuby native observations" unless observations["cruby"].is_a?(Hash) && observations.dig("cruby", "totals", "candidate_failures") == 0
        raise ArgumentError, "missing Rails native observations" unless observations["rails"].is_a?(Hash) && observations.dig("rails", "before_after_mismatch_count") == 0
        raise ArgumentError, "missing Quint native observations" unless observations["quint"].is_a?(Hash) && observations.dig("quint", "negative_divergent_count").to_i.positive?
        raise ArgumentError, "missing Lean native observations" unless observations["lean"].is_a?(Hash) && observations.dig("lean", "axiom_audit") == "clean"

        bad_counterexamples = document.fetch("counterexamples").select do |entry|
          %w[semantic_preservation_failed cruby_pbt_mismatch rails_before_after_mismatch].include?(entry["kind"])
        end
        raise ArgumentError, "positive evidence contains a failure counterexample" unless bad_counterexamples.empty?
        raise ArgumentError, "counterexample falsely claims equivalence" if document.fetch("counterexamples").any? { |entry| entry["equivalent_claimed"] != false }

        raise ArgumentError, "input hashes missing" unless document.fetch("input_artifact_hashes").is_a?(Hash) && !document.fetch("input_artifact_hashes").empty?
        raise ArgumentError, "output hashes missing" unless document.fetch("output_artifact_hashes").is_a?(Hash) && !document.fetch("output_artifact_hashes").empty?
        raise ArgumentError, "assumptions must be explicit" unless document.fetch("assumptions").is_a?(Array) && !document.fetch("assumptions").empty?
        raise ArgumentError, "TCB must be explicit" unless document.fetch("TCB").is_a?(Array) && !document.fetch("TCB").empty?
        raise ArgumentError, "unproved boundaries must be explicit" unless document.fetch("unproved_boundaries").is_a?(Array) && !document.fetch("unproved_boundaries").empty?
      else
        if document.fetch("proof_name_and_type", []).any? || document.dig("axioms", "audit_status") == "passed"
          raise ArgumentError, "non-proved status must not claim completed proofs"
        end
        if document.fetch("candidates", []).any? { |candidate| candidate["status"] == "proved_under_contract_and_replayed" }
          raise ArgumentError, "non-proved status must not contain proved candidates"
        end
      end
      document
    end

    def semantic_diff_evidence!(document)
      artifact_schema!("semantic-diff-evidence", document)
      if document.fetch("status") == "valid"
        witnesses = document.dig("rails_witness", "status") == "performed" && document.dig("rails_witness", "verified") == true
        spans = document.dig("source_spans", "status") == "resolved"
        raise ArgumentError, "valid semantic diff evidence requires performed and verified Rails witness" unless witnesses
        raise ArgumentError, "valid semantic diff evidence requires resolved source spans" unless spans
        raise ArgumentError, "valid semantic diff evidence requires no blockers" unless Array(document["blockers"]).empty?
        required = %w[
          issue_id criterion_id task_id feature_id language profile commit
          commands tool_versions input_artifact_hashes output_artifact_hashes
          proof_name_and_type axioms assumptions TCB test_counts
          native_observations counterexamples status reason
        ]
        raise ArgumentError, "valid semantic diff evidence is missing #95 fields" unless (required - document.keys).empty?
      end
      document
    end

    def extraction_effectiveness!(document)
      artifact_schema!("extraction-effectiveness", document)
      status = document.fetch("status")
      governance = document.fetch("governance")
      raise ArgumentError, "effectiveness cannot apply a refactoring to source" unless governance.fetch("refactoring_applied_to_source") == false
      raise ArgumentError, "effectiveness must forbid auto-apply" unless governance.fetch("auto_apply_forbidden") == true
      raise ArgumentError, "effectiveness cannot approve refactoring" unless governance.fetch("approved_for_refactor") == false
      raise ArgumentError, "effectiveness cannot approve normative spec" unless governance.fetch("approved_normative_spec") == false
      raise ArgumentError, "effectiveness cannot claim LLM use" unless governance.fetch("llm_used") == false
      raise ArgumentError, "effectiveness cannot close the issue" unless governance.fetch("issue_closed") == false
      raise ArgumentError, "effectiveness must not treat LOC as understanding metric" unless governance.fetch("loc_not_understanding_metric") == true
      raise ArgumentError, "effectiveness requires human review and PR" unless governance.fetch("requires_human_review_and_pr") == true
      raise ArgumentError, "effectiveness normative spec must not be established" unless governance.dig("normative_specification", "status") == "not_established"
      raise ArgumentError, "effectiveness normative spec cannot use LLM" unless governance.dig("normative_specification", "llm_used") == false
      raise ArgumentError, "effectiveness normative spec cannot treat LLM summary as normative" unless governance.dig("normative_specification", "llm_summary_is_normative") == false

      comprehension = document.dig("metrics", "comprehension")
      raise ArgumentError, "effectiveness comprehension metrics are missing" unless comprehension.is_a?(Hash)
      human_claimed = comprehension.fetch("human_results_claimed")
      raise ArgumentError, "effectiveness governance human claim differs from comprehension" unless governance.fetch("human_results_claimed") == human_claimed
      binding = document.fetch("semantic_preservation_binding")
      binding_proved = binding.fetch("status") == "proved_under_contract"
      raise ArgumentError, "effectiveness governance semantic claim differs from binding" unless governance.fetch("semantic_preservation_verified") == binding_proved

      proofs = document.fetch("proof_name_and_type")
      axioms = document.fetch("axioms")
      if binding_proved
        raise ArgumentError, "proved binding needs nonempty proof statements" unless proofs.is_a?(Array) && !proofs.empty?
        raise ArgumentError, "proved binding needs passed axiom audit" unless axioms.fetch("audit_status") == "passed"
        raise ArgumentError, "proved binding has disallowed axioms" unless Array(axioms["disallowed"]).empty?
        raise ArgumentError, "proved binding proof count mismatch" unless binding.fetch("proof_count") == proofs.length
        allowed = Array(axioms.fetch("allowed"))
        proofs.each do |proof|
          extra = Array(proof["axioms"]) - allowed
          raise ArgumentError, "proof #{proof['theorem_name']} uses disallowed axioms #{extra.join(', ')}" unless extra.empty?
          raise ArgumentError, "proof #{proof['theorem_name']} depends on sorry" if Array(proof["axioms"]).include?("sorryAx")
          raise ArgumentError, "proof #{proof['theorem_name']} lacks unproved boundaries" unless Array(proof["unproved_boundaries"]).any?
        end
      else
        raise ArgumentError, "non-proved binding must not carry proof statements" unless proofs.empty?
        raise ArgumentError, "non-proved binding cannot claim passed axioms" unless axioms.fetch("audit_status") != "passed"
        raise ArgumentError, "non-proved binding must not match candidates" unless binding.fetch("matched_candidates").zero?
      end

      if human_claimed
        raise ArgumentError, "human claim requires measured comprehension" unless comprehension.fetch("measured") == true
        raise ArgumentError, "human claim requires descriptive_ready comprehension" unless comprehension.fetch("status") == "descriptive_ready"
        raise ArgumentError, "human claim requires comprehension metrics" unless comprehension.fetch("metrics").is_a?(Hash)
        raise ArgumentError, "human claim requires comprehension comparison" unless comprehension.fetch("comparison").is_a?(Hash)
        raise ArgumentError, "human claim must remain descriptive only" unless Array(comprehension.fetch("claims_allowed")).include?("descriptive comparison only")
        raise ArgumentError, "governance claims must match comprehension" unless governance.fetch("claims_allowed") == comprehension.fetch("claims_allowed")
      else
        raise ArgumentError, "without human claim comprehension must not be measured" unless comprehension.fetch("measured") == false
        raise ArgumentError, "without human claim comprehension metrics must be null" unless comprehension["metrics"].nil?
        raise ArgumentError, "without human claim comprehension comparison must be null" unless comprehension["comparison"].nil?
        raise ArgumentError, "without human claim only no-comprehension claim is allowed" unless Array(comprehension.fetch("claims_allowed")) == ["no comprehension claim"]
        raise ArgumentError, "governance claims must match comprehension" unless governance.fetch("claims_allowed") == comprehension.fetch("claims_allowed")
      end

      time_metrics = comprehension.fetch("metrics")
      study_supplied = comprehension.fetch("study_supplied")
      if study_supplied && time_metrics
        groups = time_metrics.keys
        groups.each do |group|
          metric = time_metrics.fetch(group)
          %w[comprehension_accuracy change_impact_prediction_accuracy median_comprehension_seconds incident_diagnosis_accuracy median_incident_diagnosis_seconds].each do |key|
            raise ArgumentError, "comprehension metric #{group}.#{key} is missing" unless metric.key?(key) && !metric[key].nil?
          end
        end
      end

      duplication = document.dig("metrics", "rule_duplication")
      before_dup = duplication.fetch("before")
      after_dup = duplication.fetch("after")
      delta_dup = duplication.fetch("delta")
      %w[duplicate_group_count duplicated_site_count scattered_rule_count rule_count site_count test_site_count unconfirmed_site_count dynamic_call_count].each do |key|
        raise ArgumentError, "duplication #{key} before/after mismatch" unless before_dup.fetch(key).is_a?(Integer) && before_dup.fetch(key) >= 0 && after_dup.fetch(key).is_a?(Integer) && after_dup.fetch(key) >= 0
      end
      raise ArgumentError, "duplicate group reduction mismatch" unless delta_dup.fetch("duplicate_group_reduction") == before_dup.fetch("duplicate_group_count") - after_dup.fetch("duplicate_group_count")
      raise ArgumentError, "duplicated site reduction mismatch" unless delta_dup.fetch("duplicated_site_reduction") == before_dup.fetch("duplicated_site_count") - after_dup.fetch("duplicated_site_count")
      raise ArgumentError, "scattered rule reduction mismatch" unless delta_dup.fetch("scattered_rule_reduction") == before_dup.fetch("scattered_rule_count") - after_dup.fetch("scattered_rule_count")
      expected_rate = before_dup.fetch("duplicate_group_count").positive? ? ((before_dup.fetch("duplicate_group_count") - after_dup.fetch("duplicate_group_count")).to_f / before_dup.fetch("duplicate_group_count")).round(4) : 0.0
      raise ArgumentError, "duplicate reduction rate mismatch" unless delta_dup.fetch("duplicate_group_reduction_rate") == expected_rate
      [before_dup, after_dup].each do |side|
        rule_sum = side.fetch("rules").values.sum { |row| row.fetch("duplicate_group_count") }
        raise ArgumentError, "rule duplicate group sum mismatch" unless rule_sum == side.fetch("duplicate_group_count")
        scattered = side.fetch("rules").values.count { |row| row.fetch("scattered") }
        raise ArgumentError, "scattered rule count mismatch" unless scattered == side.fetch("scattered_rule_count")
      end
      centralized = duplication.fetch("centralized_definitions")
      raise ArgumentError, "centralized definition count mismatch" unless centralized.fetch("per_rule").values.sum == centralized.fetch("function_count")
      raise ArgumentError, "refactoring changed file count mismatch" unless duplication.dig("refactoring_scope", "changed_file_count") == Array(duplication.dig("refactoring_scope", "changed_files")).length

      trace = document.dig("metrics", "source_to_spec_traceability")
      [trace.fetch("before"), trace.fetch("after")].each do |side|
        denominator = side.fetch("occurrence_count")
        %w[with_rule_id_and_source_span with_independent_typed_contract with_kernel_checked_proof with_approved_normative_spec].each do |key|
          level = side.fetch(key)
          count = level.fetch("count")
          rate = level.fetch("rate")
          raise ArgumentError, "traceability #{key} count exceeds denominator" if count > denominator
          expected = denominator.positive? ? (count.to_f / denominator).round(4) : 0.0
          raise ArgumentError, "traceability #{key} rate mismatch" unless rate == expected
        end
        raise ArgumentError, "traceable_to_spec_rate mismatch" unless side.fetch("traceable_to_spec_rate") == side.dig("with_independent_typed_contract", "rate")
        raise ArgumentError, "proved_traceability_rate mismatch" unless side.fetch("proved_traceability_rate") == side.dig("with_kernel_checked_proof", "rate")
      end
      raise ArgumentError, "traceability denominator changed between before/after" unless trace.dig("before", "occurrence_count") == trace.dig("after", "occurrence_count")
      raise ArgumentError, "traceability traceable delta mismatch" unless trace.dig("delta", "traceable_to_spec_rate") == (trace.dig("after", "traceable_to_spec_rate") - trace.dig("before", "traceable_to_spec_rate")).round(4)
      raise ArgumentError, "traceability proved delta mismatch" unless trace.dig("delta", "proved_traceability_rate") == (trace.dig("after", "proved_traceability_rate") - trace.dig("before", "proved_traceability_rate")).round(4)

      raise ArgumentError, "LOC must be marked auxiliary" unless document.dig("metrics", "loc_auxiliary", "not_understanding_metric") == true
      raise ArgumentError, "counterexample falsely claims equivalence" if document.fetch("counterexamples").any? { |entry| entry["equivalent_claimed"] != false }

      %w[issue_43 issue_185].each do |key|
        connection = document.dig("connections", key)
        artifact = connection.fetch("artifact")
        expected = Digest::SHA256.hexdigest(JSON.generate(canonical_effectiveness_value(artifact.fetch("payload"))))
        raise ArgumentError, "#{key} artifact digest is stale" unless artifact.fetch("sha256") == expected
      end

      commands = document.fetch("commands")
      raise ArgumentError, "effectiveness needs commands" unless commands.is_a?(Array) && !commands.empty?
      raise ArgumentError, "effectiveness needs input hashes" unless document.fetch("input_artifact_hashes").is_a?(Hash) && !document.fetch("input_artifact_hashes").empty?
      raise ArgumentError, "effectiveness needs output hashes" unless document.fetch("output_artifact_hashes").is_a?(Hash) && !document.fetch("output_artifact_hashes").empty?

      case status
      when "measured"
        raise ArgumentError, "measured evaluation requires human results" unless human_claimed
        raise ArgumentError, "measured evaluation requires proved semantic preservation" unless binding_proved
        raise ArgumentError, "measured evaluation cannot have blockers" unless Array(document["blockers"]).empty?
        raise ArgumentError, "measured evaluation cannot have gaps" unless Array(document["gaps"]).empty?
        raise ArgumentError, "measured evaluation requires zero duplicated groups after refactor" unless after_dup.fetch("duplicate_group_count").zero?
        raise ArgumentError, "measured evaluation requires positive duplication reduction" unless delta_dup.fetch("duplicate_group_reduction").positive?
        raise ArgumentError, "measured evaluation requires candidates" unless document.dig("test_counts", "candidates").to_i.positive?
      when "unverified"
        raise ArgumentError, "unverified evaluation cannot claim human results" if human_claimed
        raise ArgumentError, "unverified evaluation requires proved semantic preservation" unless binding_proved
        raise ArgumentError, "unverified evaluation cannot have blockers" unless Array(document["blockers"]).empty?
        raise ArgumentError, "unverified evaluation must record human evaluation gap" unless Array(document["gaps"]).include?("human_comprehension_evaluation_not_executed")
        raise ArgumentError, "unverified evaluation cannot have other gaps" unless Array(document["gaps"]) == ["human_comprehension_evaluation_not_executed"]
        raise ArgumentError, "unverified evaluation requires zero duplicated groups after refactor" unless after_dup.fetch("duplicate_group_count").zero?
        raise ArgumentError, "unverified evaluation requires positive duplication reduction" unless delta_dup.fetch("duplicate_group_reduction").positive?
      when "incomplete"
        raise ArgumentError, "incomplete evaluation cannot have blockers" unless Array(document["blockers"]).empty?
        raise ArgumentError, "incomplete evaluation must record gaps" if Array(document["gaps"]).empty?
        raise ArgumentError, "incomplete evaluation cannot claim measured status" if human_claimed && !comprehension.fetch("measured")
      when "rejected"
        raise ArgumentError, "rejected evaluation must record blockers" if Array(document["blockers"]).empty?
      end
      document
    end

    def canonical_effectiveness_value(value)
      case value
      when Hash
        value.keys.map(&:to_s).sort.to_h do |key|
          [key, canonical_effectiveness_value(value.key?(key) ? value[key] : value[key.to_sym])]
        end
      when Array
        value.map { |item| canonical_effectiveness_value(item) }
      else
        value
      end
    end

    def evidence!(document)
      raise ArgumentError, "unsupported evidence schema version" unless document["schema_version"] == 1
      raise ArgumentError, "extractor version is missing" unless document["extractor_version"].is_a?(String)
      raise ArgumentError, "repository commit is missing" unless document.dig("repository", "commit").is_a?(String)

      source_paths = []
      document.fetch("sources").each do |source|
        path = source.fetch("path")
        raise ArgumentError, "source path must be repository relative" if path.start_with?("/") || path.split("/").include?("..")
        digest = source.fetch("sha256")
        raise ArgumentError, "source digest must be SHA-256 or null for a missing file" unless
          digest.nil? || digest.match?(/\A[0-9a-f]{64}\z/)
        source_paths << path
      end
      raise ArgumentError, "source paths must be unique" unless source_paths.uniq == source_paths

      document.fetch("coverage").each do |entry|
        raise ArgumentError, "unknown coverage status" unless %w[supported partial unsupported failed_closed not_scanned].include?(entry.fetch("status"))
        constructs = entry.fetch("unsupported_constructs", [])
        raise ArgumentError, "unsupported_constructs must be an array" unless constructs.is_a?(Array)
        if entry.key?("uninterpreted_construct_count") && entry.fetch("uninterpreted_construct_count") != constructs.length
          raise ArgumentError, "coverage construct count does not match diagnostics"
        end
        if entry.key?("construct_inventory") && entry.fetch("construct_inventory").values.sum != constructs.length
          raise ArgumentError, "coverage inventory does not match diagnostics"
        end
      end

      ids = []
      document.fetch("evidence").each do |item|
        raise ArgumentError, "unknown evidence class #{item['class'].inspect}" unless EVIDENCE_CLASSES.include?(item["class"])
        raise ArgumentError, "evidence id is malformed" unless item["id"].to_s.match?(/\A[0-9a-f]{24}\z/)
        source = item.fetch("source")
        raise ArgumentError, "source path must be repository relative" if source.fetch("path").start_with?("/")
        raise ArgumentError, "source line must be positive" unless source.fetch("line").is_a?(Integer) && source.fetch("line") > 0
        raise ArgumentError, "source column must be nonnegative" if source.key?("column") && (!source.fetch("column").is_a?(Integer) || source.fetch("column").negative?)
        raise ArgumentError, "source AST path must be an array" if source.key?("ast_path") && !source.fetch("ast_path").is_a?(Array)
        raise ArgumentError, "source digest must be SHA-256" unless source.fetch("sha256").match?(/\A[0-9a-f]{64}\z/)
        raise ArgumentError, "evidence provenance is incomplete" unless item.dig("extractor", "name") && item.dig("extractor", "version")
        ids << item.fetch("id")
      end
      raise ArgumentError, "evidence IDs must be unique" unless ids.uniq == ids
      document
    end

    def candidates!(document)
      raise ArgumentError, "unsupported candidate schema version" unless document["schema_version"] == 1
      document.fetch("candidates").each do |candidate|
        raise ArgumentError, "candidate ID is malformed" unless candidate.fetch("id").match?(/\A[0-9a-f]{24}\z/)
        evidence_ids = candidate.fetch("evidence_ids")
        raise ArgumentError, "candidate evidence IDs must be a nonempty array" unless evidence_ids.is_a?(Array) && !evidence_ids.empty?
        raise ArgumentError, "candidate evidence IDs must be unique" unless evidence_ids.uniq == evidence_ids
        if candidate.fetch("class") == "hypothesis"
          raise ArgumentError, "hypothesis predicate must be nonempty" unless candidate.fetch("predicate").is_a?(String) && !candidate.fetch("predicate").strip.empty?
          counterexamples = candidate.fetch("expected_counterexamples")
          raise ArgumentError, "hypothesis needs expected counterexamples" unless
            counterexamples.is_a?(Array) && !counterexamples.empty? && counterexamples.all? { |value| value.is_a?(String) && !value.strip.empty? }
          if candidate["provider"]
            raise ArgumentError, "unknown LLM provider" unless %w[openai_responses vertex_ai_gemini].include?(candidate["provider"])
            raise ArgumentError, "provider_model is missing" unless candidate["provider_model"].is_a?(String) && !candidate["provider_model"].strip.empty?
            raise ArgumentError, "provider_resolved_model is missing" unless candidate["provider_resolved_model"].is_a?(String) && !candidate["provider_resolved_model"].strip.empty?
            raise ArgumentError, "candidate scope model does not match provider_model" unless candidate.dig("scope", "model") == candidate["provider_model"]
          end
          if candidate.dig("verification", "status") == "passed"
            formalization = candidate["formalization"]
            raise ArgumentError, "verified hypothesis must record its explicit formalization" unless formalization.is_a?(Hash)
            raise ArgumentError, "verified hypothesis formalization must be explicit and nonempty" unless
              formalization["source"] == "explicit verify-hypothesis CLI argument" &&
                formalization["expression"].is_a?(String) && !formalization["expression"].strip.empty? &&
                formalization["model"].is_a?(String) && !formalization["model"].strip.empty? &&
                formalization["natural_language_equivalence"] == "not_checked" &&
                candidate.dig("verification", "proves_natural_language_predicate") == false
          end
        end
        raise ArgumentError, "unknown review state" unless %w[unreviewed accepted rejected].include?(candidate.dig("review", "status"))
        raise ArgumentError, "unknown verification state" unless %w[not_run passed failed unknown unsupported vacuous timeout].include?(candidate.dig("verification", "status"))
        raise ArgumentError, "accepted candidate lacks passed verification" if candidate.dig("review", "status") == "accepted" && candidate.dig("verification", "status") != "passed"
      end
      document
    end

    def candidates_provenance!(document, evidence_raw:, evidence_document:)
      candidates!(document)
      evidence!(evidence_document)
      expected_digest = Digest::SHA256.hexdigest(evidence_raw)
      unless document.fetch("generated_from") == expected_digest
        raise ArgumentError, "candidates generated_from digest does not match evidence file"
      end

      known_ids = evidence_document.fetch("evidence").map { |item| item.fetch("id") }
      document.fetch("candidates").each do |candidate|
        unknown = candidate.fetch("evidence_ids") - known_ids
        raise ArgumentError, "candidate #{candidate.fetch('id')} references unknown evidence IDs: #{unknown.join(', ')}" unless unknown.empty?
      end
      document
    end

    def run_manifest!(document)
      raise ArgumentError, "unsupported run manifest schema version" unless document["schema_version"] == 1
      raise ArgumentError, "unknown run manifest status" unless %w[passed failed unknown].include?(document.fetch("status"))
      raise ArgumentError, "run manifest exit_status must be an integer" unless document.fetch("exit_status").is_a?(Integer)
      raise ArgumentError, "run manifest duration must be nonnegative" unless document.fetch("duration_seconds").is_a?(Integer) && document.fetch("duration_seconds") >= 0
      budget = document.fetch("resource_budget")
      raise ArgumentError, "run manifest wall budget must be positive" unless budget.fetch("wall_seconds").is_a?(Integer) && budget.fetch("wall_seconds").positive?
      raise ArgumentError, "unknown resource budget status" unless %w[within_budget exceeded].include?(budget.fetch("status"))
      %w[started_at finished_at].each { |key| raise ArgumentError, "run manifest #{key} is invalid" unless document.fetch(key).is_a?(String) && !document.fetch(key).empty? }
      raise ArgumentError, "run manifest tools must be an object of version strings" unless document.fetch("tools").is_a?(Hash) && document.fetch("tools").values.all? { |value| value.is_a?(String) }
      cache = document.fetch("cache")
      %w[hit miss].each do |key|
        raise ArgumentError, "run manifest cache #{key} must be nonnegative" unless cache.fetch(key).is_a?(Integer) && cache.fetch(key) >= 0
      end
      document.fetch("candidate_results").each do |candidate|
        raise ArgumentError, "run manifest candidate id is malformed" unless candidate.fetch("id").match?(/\A[0-9a-f]{24}\z/)
        verification = candidate.fetch("verification")
        raise ArgumentError, "candidate verification must be an object or null" unless verification.nil? || verification.is_a?(Hash)
      end
      validate_artifact_hashes!(document.fetch("artifacts"))
      document
    end

    def obligation!(document)
      raise ArgumentError, "unsupported obligation schema version" unless document["schema_version"] == 1
      raise ArgumentError, "unknown obligation kind" unless document["kind"] == "quint_property_obligation"
      model = document.fetch("model")
      raise ArgumentError, "obligation model digest is malformed" unless model.fetch("sha256").match?(/\A[0-9a-f]{64}\z/)
      raise ArgumentError, "obligation model path is empty" unless model.fetch("path").is_a?(String) && !model.fetch("path").empty?
      %w[property inductive_candidate observation].each do |key|
        raise ArgumentError, "obligation #{key} must be nonempty" unless document.fetch(key).is_a?(String) && !document.fetch(key).strip.empty?
      end
      %w[precondition enabled_action].each do |key|
        value = document.fetch(key)
        raise ArgumentError, "obligation #{key} must be a string or null" unless value.nil? || value.is_a?(String)
      end
      dependency_graph!(document.fetch("dependency_graph"))
      results = document.fetch("results")
      raise ArgumentError, "obligation results must be nonempty" unless results.is_a?(Array) && !results.empty?
      results.each do |result|
        raise ArgumentError, "unknown obligation result status" unless %w[passed failed unknown unsupported vacuous timeout].include?(result.fetch("status"))
        %w[stdout_sha256 stderr_sha256].each do |key|
          raise ArgumentError, "obligation #{key} is malformed" unless result.fetch(key).match?(/\A[0-9a-f]{64}\z/)
        end
        raise ArgumentError, "obligation command must be an array of strings" unless result.fetch("command").is_a?(Array) && result.fetch("command").all? { |arg| arg.is_a?(String) }
      end
      raise ArgumentError, "unknown obligation status" unless %w[passed failed].include?(document.fetch("status"))
      expected_status = results.all? { |result| result.fetch("status") == "passed" } ? "passed" : "failed"
      raise ArgumentError, "obligation summary status differs from individual results" unless document.fetch("status") == expected_status
      document
    end

    def counterexample!(document)
      raise ArgumentError, "unsupported counterexample schema version" unless document["schema_version"] == 1
      raise ArgumentError, "counterexample id is malformed" unless document.fetch("id").match?(/\A[0-9a-f]{24}\z/)
      states = document.dig("trace", "states")
      raise ArgumentError, "counterexample trace has no states" unless states.is_a?(Array) && !states.empty?
      trace_digest = document.fetch("trace_sha256")
      raise ArgumentError, "counterexample trace digest is malformed" unless trace_digest.match?(/\A[0-9a-f]{64}\z/)
      expected_trace_digest = Digest::SHA256.hexdigest(JSON.generate(document.fetch("trace")))
      raise ArgumentError, "counterexample trace digest is stale" unless trace_digest == expected_trace_digest
      raise ArgumentError, "counterexample model digest is malformed" unless document.dig("model", "sha256").to_s.match?(/\A[0-9a-f]{64}\z/)
      raise ArgumentError, "counterexample minimization status is unknown" unless %w[not_attempted prefix_minimized bounded_reduced action_minimized not_reduced unknown failed].include?(document.dig("minimization", "status"))
      raise ArgumentError, "counterexample replay status is unknown" unless %w[not_run reproduced not_reproduced unknown].include?(document.dig("replay", "status"))
      raise ArgumentError, "counterexample regression status is unknown" unless %w[not_promoted promoted].include?(document.dig("regression", "status"))
      document
    end

    def defect_registry!(document)
      artifact_schema!("defect-registry", document)
      raise ArgumentError, "unsupported defect registry schema version" unless document["schema_version"] == 1
      raise ArgumentError, "defect registry kind is invalid" unless document["kind"] == "rails_formal_defect_registry"

      document
    end

    def priority_defect_catalog!(document)
      artifact_schema!("priority-defect-catalog", document)
      raise ArgumentError, "unsupported priority defect catalog schema version" unless document["schema_version"] == 1
      unless document["kind"] == "rails_formal_priority_defect_catalog"
        raise ArgumentError, "priority defect catalog kind is invalid"
      end

      document
    end

    def defect_regression!(document)
      artifact_schema!("defect-regression", document)
      raise ArgumentError, "unsupported defect regression schema version" unless document["schema_version"] == 1
      unless document["kind"] == "rails_formal_defect_regression_catalog"
        raise ArgumentError, "defect regression catalog kind is invalid"
      end

      document
    end

    def counterexample_regression!(document)
      artifact_schema!("counterexample-regression", document)
      raise ArgumentError, "unsupported counterexample regression schema version" unless document["schema_version"] == 1
      unless document["kind"] == "rails_formal_counterexample_regression_catalog"
        raise ArgumentError, "counterexample regression catalog kind is invalid"
      end

      document
    end

    def mutation_evidence!(document)
      artifact_schema!("mutation-evidence", document)
      raise ArgumentError, "unsupported mutation evidence schema version" unless document["schema_version"] == 1
      raise ArgumentError, "unknown mutation evidence status" unless %w[valid incomplete rejected].include?(document["status"])
      if document["status"] == "valid"
        raise ArgumentError, "valid mutation evidence must have no blockers" unless Array(document["blockers"]).empty?
        raise ArgumentError, "valid mutation evidence must have no gaps" unless Array(document["gaps"]).empty?
        raise ArgumentError, "valid mutation evidence must accept detections" unless document["accepted_detection"] == true
        raise ArgumentError, "valid mutation evidence needs executed mutation observations" unless
          document.dig("test_counts", "mutation_executions").to_i.positive? && document.dig("test_counts", "detected").to_i.positive?
        raise ArgumentError, "valid mutation evidence needs minimal witness counterexamples" if Array(document["counterexamples"]).empty?
      elsif document["status"] == "rejected"
        raise ArgumentError, "rejected mutation evidence must record blockers" if Array(document["blockers"]).empty?
      else
        raise ArgumentError, "incomplete mutation evidence must record gaps" if Array(document["gaps"]).empty?
      end
      %w[
        issue_id criterion_id task_id feature_id language profile commit commands
        tool_versions input_artifact_hashes output_artifact_hashes proof_name_and_type
        axioms assumptions TCB test_counts native_observations counterexamples status reason
      ].each do |field|
        raise ArgumentError, "mutation evidence is missing #{field}" unless document.key?(field)
      end
      document
    end

    def defect_evaluation!(document)
      artifact_schema!("defect-evaluation", document)
      raise ArgumentError, "unsupported defect evaluation schema version" unless document["schema_version"] == 1
      raise ArgumentError, "defect evaluation kind is invalid" unless document["kind"] == "rails_formal_defect_evaluation"
      raise ArgumentError, "defect evaluation issue_id must be 199" unless document["issue_id"] == 199
      raise ArgumentError, "defect evaluation task_id must be W-RF02.4" unless document["task_id"] == "W-RF02.4"
      status = document.fetch("status")
      raise ArgumentError, "unknown defect evaluation status" unless %w[validated valid incomplete rejected].include?(status)
      %w[
        issue_id criterion_id task_id feature_id language profile commit commands
        tool_versions input_artifact_hashes output_artifact_hashes proof_name_and_type
        axioms assumptions TCB test_counts native_observations counterexamples status reason
      ].each do |field|
        raise ArgumentError, "defect evaluation is missing #{field}" unless document.key?(field)
      end
      %w[issue_47 issue_185].each do |issue_key|
        connection = document.dig("connections", issue_key)
        raise ArgumentError, "defect evaluation is missing #{issue_key} connection" unless connection.is_a?(Hash)
        artifact = connection["artifact"]
        next unless artifact.is_a?(Hash)
        expected = Digest::SHA256.hexdigest(JSON.generate(canonical_defect_evaluation_value(artifact["payload"])))
        raise ArgumentError, "#{issue_key} artifact digest is stale" unless artifact["sha256"] == expected
      end
      execution_status = document.dig("execution", "status")
      case status
      when "validated"
        raise ArgumentError, "validated defect evaluation must not claim execution" unless execution_status == "not_run"
        raise ArgumentError, "validated defect evaluation must have no blockers" unless Array(document["blockers"]).empty?
        raise ArgumentError, "validated defect evaluation must have no gaps" unless Array(document["gaps"]).empty?
      when "valid"
        raise ArgumentError, "valid defect evaluation must be executed" unless execution_status == "executed"
        raise ArgumentError, "valid defect evaluation must have no blockers" unless Array(document["blockers"]).empty?
        raise ArgumentError, "valid defect evaluation must have no gaps" unless Array(document["gaps"]).empty?
        raise ArgumentError, "valid defect evaluation must be accepted" unless document["accepted_evaluation"] == true
        raise ArgumentError, "valid defect evaluation needs measured metrics" unless document.dig("metrics", "status") == "measured"
        counts = document.fetch("test_counts")
        raise ArgumentError, "valid defect evaluation needs detected defects" unless counts["detected"].to_i.positive?
        raise ArgumentError, "valid defect evaluation cannot accept unknowns" unless counts["unknown"].to_i.zero?
        raise ArgumentError, "valid defect evaluation cannot accept false positives" unless counts["false_positives"].to_i.zero?
        raise ArgumentError, "valid defect evaluation cannot accept baseline anomalies" unless counts["baseline_anomalies"].to_i.zero?
        raise ArgumentError, "valid defect evaluation cannot accept timeouts" unless counts["timeouts"].to_i.zero?
        raise ArgumentError, "valid defect evaluation cannot accept tool failures" unless counts["tool_failures"].to_i.zero?
        raise ArgumentError, "valid defect evaluation needs fixed cohort denominator" unless document.dig("metrics", "cohorts", "fixed_defects", "denominator").to_i.positive?
        raise ArgumentError, "valid defect evaluation needs holdout cohort denominator" unless document.dig("metrics", "cohorts", "unknown_holdout", "denominator").to_i.positive?
        raise ArgumentError, "valid defect evaluation needs recurrence prevention" unless document.dig("metrics", "cohorts", "fixed_defects", "recurrence_prevention_rate") == 1.0
        raise ArgumentError, "valid defect evaluation needs counterexamples" if Array(document["counterexamples"]).empty?
        defects = Array(document["defects"])
        fixed_ids = defects.select { |row| row["cohort"] == "fixed_defects" }.map { |row| row["defect_id"] }
        holdout_ids = defects.select { |row| row["cohort"] == "unknown_holdout" }.map { |row| row["defect_id"] }
        raise ArgumentError, "defect evaluation cohorts must be nonempty" if fixed_ids.empty? || holdout_ids.empty?
        raise ArgumentError, "fixed and holdout cohorts overlap" unless (fixed_ids & holdout_ids).empty?
        %w[issue_47 issue_185].each do |issue_key|
          connection = document.dig("connections", issue_key)
          raise ArgumentError, "#{issue_key} connection is not connected" unless connection["status"] == "connected"
          raise ArgumentError, "#{issue_key} connection is missing artifact" unless connection.dig("artifact", "sha256").to_s.match?(/\A[0-9a-f]{64}\z/)
        end
      when "incomplete"
        raise ArgumentError, "incomplete defect evaluation must be executed" unless execution_status == "executed"
        raise ArgumentError, "incomplete defect evaluation must record gaps" if Array(document["gaps"]).empty?
        raise ArgumentError, "incomplete defect evaluation cannot be accepted" unless document["accepted_evaluation"] == false
      when "rejected"
        raise ArgumentError, "rejected defect evaluation must be executed" unless execution_status == "executed"
        raise ArgumentError, "rejected defect evaluation must record blockers" if Array(document["blockers"]).empty?
        raise ArgumentError, "rejected defect evaluation cannot be accepted" unless document["accepted_evaluation"] == false
      end
      document
    end

    def canonical_defect_evaluation_value(value)
      case value
      when Hash
        value.keys.map(&:to_s).sort.to_h do |key|
          [key, canonical_defect_evaluation_value(value.key?(key) ? value[key] : value[key.to_sym])]
        end
      when Array
        value.map { |item| canonical_defect_evaluation_value(item) }
      else
        value
      end
    end

    def impact_analysis!(document)
      raise ArgumentError, "unsupported impact schema version" unless document["schema_version"] == 1
      raise ArgumentError, "unknown impact analysis kind" unless document["kind"] == "rails_formal_impact_analysis"
      paths = %w[changed_files mapped_files ignored_files unmapped_files].to_h do |key|
        values = document.fetch(key)
        valid = values.is_a?(Array) && values.uniq == values &&
          values.all? { |path| path.is_a?(String) && !path.start_with?("/") && !path.split("/").include?("..") }
        raise ArgumentError, "impact #{key} must contain unique repository-relative paths" unless valid
        [key, values]
      end
      partitions = %w[mapped_files ignored_files unmapped_files].map { |key| paths.fetch(key) }
      partitioned = partitions.flatten.sort == paths.fetch("changed_files").sort &&
        partitions.combination(2).all? { |left, right| (left & right).empty? }
      raise ArgumentError, "impact mapped, ignored, and unmapped paths do not partition changed paths" unless partitioned
      expected_status = paths.fetch("unmapped_files").empty? ? "complete_for_declared_graph" : "partial_unmapped_changes"
      raise ArgumentError, "impact status differs from path coverage" unless document.fetch("status") == expected_status
      raise ArgumentError, "impact graph digest is malformed" unless document.fetch("graph_sha256").match?(/\A[0-9a-f]{64}\z/)
      document.fetch("checks_to_run").each do |check|
        %w[id check reason].each { |key| raise ArgumentError, "impact check #{key} is missing" unless check.fetch(key).is_a?(String) && !check.fetch(key).empty? }
      end
      document
    end

    def spec_views_evidence!(document)
      artifact_schema!("spec-views-evidence", document)
      raise ArgumentError, "spec views evidence issue_id must be 39" unless document["issue_id"] == 39
      raise ArgumentError, "spec views evidence task_id must be RF39.W3" unless document["task_id"] == "RF39.W3"
      raise ArgumentError, "spec views evidence feature_id must be RF.39.C1" unless document["feature_id"] == "RF.39.C1"
      %w[#84 #95 #198 #43].each do |issue|
        raise ArgumentError, "spec views evidence is missing related issue #{issue}" unless document.fetch("related_issues").include?(issue)
      end
      %w[RF39.W1 RF39.W2 RF39.W3 RF.39.C1].each do |criterion|
        raise ArgumentError, "spec views evidence is missing criterion #{criterion}" unless document.fetch("criteria").include?(criterion)
      end
      status = document.fetch("status")
      raise ArgumentError, "unknown spec views evidence status" unless %w[valid invalid not_executed].include?(status)

      document.fetch("bindings").fetch("targets").each do |task, rows|
        rows.each do |row|
          path = row.fetch("path")
          relative_path!(path, "spec views evidence target path")
          if row.fetch("exists")
            raise ArgumentError, "spec views evidence target #{path} has no SHA-256" unless row["sha256"].to_s.match?(/\A[0-9a-f]{64}\z/)
          elsif status == "valid"
            raise ArgumentError, "spec views evidence valid status cannot have missing target #{path}"
          end
        end
        raise ArgumentError, "spec views evidence target #{task} is empty" if rows.empty?
      end
      document.fetch("bindings").fetch("independent_expectations").each do |entry|
        raise ArgumentError, "spec views evidence expectation must not be generated by implementation" unless entry["generated_by_implementation"] == false
        raise ArgumentError, "spec views evidence expectation digest is malformed" unless entry.fetch("sha256").match?(/\A[0-9a-f]{64}\z/)
        relative_path!(entry.fetch("path"), "spec views evidence expectation path")
      end
      document.fetch("inputs").fetch("artifacts").each do |entry|
        relative_path!(entry.fetch("path"), "spec views evidence input artifact path")
        raise ArgumentError, "spec views evidence input digest is malformed" unless entry.fetch("sha256").match?(/\A[0-9a-f]{64}\z/)
      end
      document.fetch("artifacts").fetch("output_artifacts").each do |entry|
        relative_path!(entry.fetch("path"), "spec views evidence output artifact path")
        raise ArgumentError, "spec views evidence output digest is malformed" unless entry.fetch("sha256").match?(/\A[0-9a-f]{64}\z/)
      end

      canonical = document.fetch("canonical_json")
      expectations = document.fetch("independent_expectations_check")
      observations = document.fetch("observations")
      execution = document.fetch("execution")
      proof = document.fetch("proof")
      raise ArgumentError, "spec views evidence proof_status must be not_proved" unless proof["proof_status"] == "not_proved"

      commands = execution.fetch("commands")
      raise ArgumentError, "spec views evidence execution has no commands" if commands.empty?
      commands.each do |command|
        if command["status"] == "passed"
          raise ArgumentError, "spec views evidence passed command #{command['id']} has non-zero exit" unless command["exit_code"] == 0
          raise ArgumentError, "spec views evidence passed command #{command['id']} timed out" if command["timed_out"] == true
          raise ArgumentError, "spec views evidence passed command #{command['id']} lacks stdout digest" unless command["stdout_sha256"].to_s.match?(/\A[0-9a-f]{64}\z/)
          raise ArgumentError, "spec views evidence passed command #{command['id']} lacks stderr digest" unless command["stderr_sha256"].to_s.match?(/\A[0-9a-f]{64}\z/)
          if command["test_summary"].is_a?(Hash)
            summary = command["test_summary"]
            raise ArgumentError, "spec views evidence passed command #{command['id']} reports zero runs" unless summary["runs"].to_i.positive?
            raise ArgumentError, "spec views evidence passed command #{command['id']} reports failures/errors/skips" unless
              summary["failures"].to_i.zero? && summary["errors"].to_i.zero? && summary["skips"].to_i.zero?
          end
        elsif execution["all_passed"] == true && command["status"] != "passed"
          raise ArgumentError, "spec views evidence claims all_passed with non-passed command #{command['id']}"
        end
      end
      if execution["all_executed"] == true && commands.any? { |command| command["status"] == "not_run" }
        raise ArgumentError, "spec views evidence claims all_executed with not_run command"
      end

      if status == "valid"
        raise ArgumentError, "spec views evidence valid requires executed commands" unless execution["mode"] == "executed" && execution["all_executed"] == true && execution["all_passed"] == true
        raise ArgumentError, "spec views evidence valid requires passed execution" unless execution["status"] == "passed"
        raise ArgumentError, "spec views evidence valid requires canonical JSON pass" unless canonical["status"] == "passed" && canonical["deterministic_rerender"] == true
        raise ArgumentError, "spec views evidence valid requires independent expectations pass" unless expectations["status"] == "passed" && expectations.fetch("mismatches").empty? && expectations.fetch("empty_domains").empty?
        raise ArgumentError, "spec views evidence valid requires source-linked observations" unless observations["all_answers_have_source"] == true
        raise ArgumentError, "spec views evidence valid forbids empty domains" unless observations.fetch("empty_domains").empty? && observations["permission_question_count"].to_i.positive? && observations["transition_question_count"].to_i.positive?
        raise ArgumentError, "spec views evidence valid forbids self-declared promotion" unless observations.fetch("self_declared_promotions").empty?
        raise ArgumentError, "spec views evidence valid must have no issues" unless document.fetch("issues").empty?
        raise ArgumentError, "spec views evidence valid must bind RF39.W3 as passed" unless document.dig("criterion_status", "RF39.W3", "status") == "passed"
        raise ArgumentError, "spec views evidence valid must bind RF.39.C1" unless document.dig("criterion_status", "RF.39.C1", "status") == "bound"
      elsif document.dig("criterion_status", "RF39.W3", "status") == "passed"
        raise ArgumentError, "non-valid spec views evidence cannot report RF39.W3 passed"
      end
      if document["status"] == "not_executed"
        raise ArgumentError, "not_executed spec views evidence must not claim all_executed" if execution["all_executed"] == true
        raise ArgumentError, "not_executed spec views evidence must not claim RF.39.C1 bound" if document.dig("criterion_status", "RF.39.C1", "status") == "bound"
      end
      document
    end

    def relative_path!(path, label)
      valid = path.is_a?(String) && !path.empty? && !path.start_with?("/", "\\") &&
        !path.match?(/\A[A-Za-z]:/) && !path.split(/[\\\/]/).include?("..")
      raise ArgumentError, "#{label} must be repository relative: #{path.inspect}" unless valid
    end

    def validate_artifact_hashes!(artifacts)
      raise ArgumentError, "run manifest artifacts must be an array" unless artifacts.is_a?(Array)
      artifacts.each do |artifact|
        raise ArgumentError, "run manifest artifact path is empty" unless artifact.fetch("path").is_a?(String) && !artifact.fetch("path").empty?
        raise ArgumentError, "run manifest artifact digest is malformed" unless artifact.fetch("sha256").match?(/\A[0-9a-f]{64}\z/)
        raise ArgumentError, "run manifest artifact size is invalid" unless artifact.fetch("bytes").is_a?(Integer) && artifact.fetch("bytes") >= 0
      end
    end
  end
end
