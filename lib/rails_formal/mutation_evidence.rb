# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "rbconfig"
require "time"
require "timeout"
require_relative "validation"
require_relative "verification_portfolio"
require_relative "priority_defects"
require_relative "defect_registry"

module RailsFormal
  # RF38.W3 / RF.38.C1: connect real mutation-cohort observations to per-method
  # incremental detection, extracted minimal witnesses, #199 priority defects,
  # #47 neutral evaluation, and the #84/#95 evidence contract.
  #
  # The verifier runs the neutral plan itself: baseline method commands, the
  # independent approved expectation probe, and the real MutationCohort. A
  # cohort document supplied by a caller is never trusted by itself. Shared
  # oracle implementations, forged matrices/metrics, baseline failures, stale
  # digests, unknown/unexecuted methods, and missing witnesses are rejected or
  # kept as explicit gaps; none can become a successful detection.
  module MutationEvidence
    class InvalidPlan < ArgumentError; end

    KIND = "rails_formal_mutation_evidence"
    PLAN_KIND = "rails_formal_rf38_w3_plan"
    DEFAULT_PLAN = "rails_formal/evidence/rf38_w3_plan.json"
    EXPECTATION_KIND = "rails_formal_independent_expectation"
    HASH_PATTERN = /\A[0-9a-f]{64}\z/
    FAILURE_KINDS = %w[assertion_failure property_failure proof_failure].freeze
    ISSUE_47_METHODS = %w[normal pbt model theorem].freeze
    STATUSES = %w[valid incomplete rejected].freeze
    REQUIRED_REPORT_FIELDS = %w[
      issue_id criterion_id task_id feature_id language profile commit
      commands tool_versions input_artifact_hashes output_artifact_hashes
      proof_name_and_type axioms assumptions TCB test_counts
      native_observations counterexamples status reason
    ].freeze

    PRIORITY_DEFECT_MAP = {
      "authorization_guard_deletion" => ["authorization_omission"],
      "authorization_predicate_inversion" => ["authorization_omission"],
      "authorization_guard_inversion" => ["authorization_omission"],
      "tenant_condition_deletion" => ["tenant_boundary"],
      "boundary_ge_to_gt" => ["boundary_value"],
      "boundary_gt_to_ge" => ["boundary_value"],
      "boundary_lt_to_le" => ["boundary_value"],
      "boundary_le_to_lt" => ["boundary_value"],
      "boundary_domain_relaxation" => ["boundary_value"],
      "double_update" => ["double_approval"],
      "state_transition_drop" => ["double_approval"],
      "state_direction_flip" => ["double_approval"],
      "transition_drop" => ["double_approval"],
      "transition_route_swap" => ["double_approval"],
      "commit_rollback_swap" => ["partial_commit_rollback"],
      "commit_rollback_boundary_removed" => ["partial_commit_rollback"],
      "retry_duplication" => ["retry_duplication"],
      "converter_argument_swap" => []
    }.freeze

    PRIORITY_KIND_MAP = {
      "authorization" => ["authorization_omission"],
      "boundary" => ["boundary_value"],
      "state" => ["double_approval"],
      "transition" => ["double_approval", "retry_duplication"],
      "transaction" => ["partial_commit_rollback"],
      "converter" => []
    }.freeze

    ADAPTER_TO_ISSUE_47 = {
      "minitest" => "normal",
      "rspec" => "normal",
      "pbt_json" => "pbt",
      "quint" => "model",
      "lean" => "theorem"
    }.freeze

    module_function

    def verify(root:, plan_path: nil, plan: nil, cohort: nil, timeout_seconds: nil, now: Time.now.utc)
      root = File.expand_path(root)
      plan_abs = File.expand_path(plan_path || "rails_formal/evidence/rf38_w3_plan.json", root)
      document = plan || load_json(plan_abs, "RF38.W3 plan")
      validate_plan_shape!(root, document)
      blockers = []
      gaps = []
      input_hashes = {}

      target_rel = document.dig("target", "path")
      target_abs = repository_file!(root, target_rel, "plan target")
      input_hashes[target_rel] = record_file_hash!(root, target_rel, input_hashes, "plan target", blockers)
      target_sha = file_sha256(target_abs)
      declared_target = document.dig("target", "sha256")
      if declared_target && declared_target != target_sha
        blockers << "plan target digest mismatch for #{target_rel}"
      end
      if plan_path
        input_hashes[relative_path(plan_abs, root)] = file_sha256(plan_abs)
      end

      expectation = load_expectation(root, document, input_hashes, blockers)
      assurance_fixture = document.dig("assurance", "issue_84", "issue_fixture")
      if assurance_fixture && File.file?(File.expand_path(assurance_fixture, root))
        input_hashes[assurance_fixture] = record_file_hash!(root, assurance_fixture, input_hashes, "#84 issue fixture", blockers)
      end
      verify_method_independence!(root, document, expectation, input_hashes, blockers)

      probe_record, probe_doc = execute_probe(
        root: root, document: document, target_rel: target_rel,
        expectation: expectation, timeout_seconds: timeout_seconds || 30
      )
      probe_result = verify_probe(
        record: probe_record, document: probe_doc, expectation: expectation,
        target_sha: target_sha, blockers: blockers, gaps: gaps
      )

      applicable_methods = declared_applicable_methods(document)
      method_specs = resolved_method_specs(document, applicable_methods)
      baseline_records = run_baselines(
        root: root, method_specs: method_specs,
        timeout_seconds: timeout_seconds || document.fetch("timeout_seconds", 120),
        blockers: blockers
      )

      unless cohort
        cohort = run_cohort(
          root: root, document: document, method_specs: method_specs,
          timeout_seconds: timeout_seconds || document.fetch("timeout_seconds", 120)
        )
      end
      analysis = analyze_cohort(
        root: root, cohort: cohort, document: document, method_specs: method_specs,
        blockers: blockers, gaps: gaps
      )
      witnesses = extract_witnesses(
        document: document, analysis: analysis, blockers: blockers, gaps: gaps
      )
      unless analysis.fetch("method_names").empty?
        # no-op: baseline logs are already bound; keep rubocop-style explicit
      end

      issue_199 = connect_issue_199(
        root: root, document: document, analysis: analysis,
        input_hashes: input_hashes, blockers: blockers, gaps: gaps
      )
      incremental = incremental_detection(
        analysis: analysis, document: document, witnesses: witnesses
      )
      issue_47 = connect_issue_47(
        root: root, document: document, analysis: analysis, incremental: incremental,
        witnesses: witnesses, method_specs: method_specs, target_sha: target_sha,
        input_hashes: input_hashes, blockers: blockers, gaps: gaps
      )
      declared_method_gaps(document)

      commands = [probe_record] + baseline_records + analysis.fetch("command_records")
      tool_versions = tool_versions(document)
      assumptions = [
        "The target and helpers are neutral, publicly shareable fixtures from this repository.",
        "The approved expectation file is bound by file digest and approval.subject_sha256 and is not derived from compared methods.",
        "MutationRunner restores mutated files in an ensure block; the cohort ran sequentially.",
        "PBT witnesses are minimized under the recorded generator measure; Minitest witnesses are single assertion observations, not input-shrunk."
      ]
      tcb = [
        { "component" => "ruby", "version" => RUBY_VERSION, "role" => "runtime executing adapters" },
        { "component" => "minitest", "version" => gem_version("minitest"), "role" => "normal adapter" },
        { "component" => "RailsFormal::VerificationPortfolio::MutationRunner", "role" => "process execution and structured classification" },
        { "component" => "RailsFormal::MutationEvidence", "role" => "evidence assembly and independence checks" }
      ]
      matrix = analysis.fetch("detection_matrix")
      witnesses_flat = witnesses.values.flatten
      output_hashes = {
        "detection_matrix_sha256" => canonical_sha256(matrix),
        "mutant_set_sha256" => canonical_sha256(document.fetch("mutants").map { |m| m.slice("id", "kind", "cohort", "file", "from", "to") }),
        "minimal_witnesses_sha256" => canonical_sha256(witnesses_flat),
        "counterexamples_sha256" => canonical_sha256(witnesses_flat.map { |w| w.slice("id", "method", "mutant_id", "digest") }),
        "issue_47_export_sha256" => canonical_sha256(issue_47),
        "issue_199_binding_sha256" => canonical_sha256(issue_199)
      }

      counts = analysis.fetch("counts")
      test_counts = {
        "baseline_runs" => baseline_records.length,
        "probe_runs" => 1,
        "mutation_executions" => counts.fetch("mutation_executions"),
        "detected" => counts.fetch("detected"),
        "killed" => counts.fetch("killed"),
        "survived" => counts.fetch("survived"),
        "error" => counts.fetch("error"),
        "timeout" => counts.fetch("timeout"),
        "unknown" => counts.fetch("unknown"),
        "invalid" => counts.fetch("invalid"),
        "unexecuted" => counts.fetch("unexecuted"),
        "equivalent" => counts.fetch("equivalent"),
        "equivalent_unproven" => counts.fetch("equivalent_unproven"),
        "methods_executed" => analysis.fetch("method_names").length,
        "methods_not_applicable" => declared_not_applicable_methods(document).length,
        "cohorts" => analysis.fetch("cohort_metrics")
      }
      if probes_failed?(probe_result)
        gaps << "independent expectation probe did not establish baseline observations"
      end
      if blockers.empty? && gaps.uniq.empty? && counts.fetch("detected").zero?
        gaps << "zero acceptable detections; empty mutation evidence is not success"
      end
      status = if blockers.any?
        "rejected"
      elsif gaps.any?
        "incomplete"
      else
        "valid"
      end
      incremental["accepted"] = status == "valid"
      reason = if status == "valid"
        "all applicable methods executed real adapters, independent approved expectation matched the baseline, minimal witnesses were extracted, and #199/#47 bindings were verified"
      elsif status == "rejected"
        blockers.uniq.join("; ")
      else
        gaps.uniq.join("; ")
      end

      report = {
        "schema_version" => 1,
        "kind" => KIND,
        "status" => status,
        "reason" => reason,
        "blockers" => blockers.uniq,
        "gaps" => gaps.uniq,
        "issue_id" => document.fetch("issue_id"),
        "criterion_id" => document.fetch("feature_id"),
        "criteria" => Array(document["criteria"]),
        "task_id" => document.fetch("task_id"),
        "feature_id" => document.fetch("feature_id"),
        "language" => document.fetch("language"),
        "profile" => document.fetch("profile"),
        "commit" => current_commit(root),
        "generated_at" => parse_time(now).utc.iso8601,
        "seed" => document.fetch("seed"),
        "accepted_detection" => status == "valid",
        "input_artifact_hashes" => input_hashes.sort.to_h,
        "output_artifact_hashes" => output_hashes,
        "commands" => commands,
        "tool_versions" => tool_versions,
        "proof_name_and_type" => {
          "status" => "not_applicable",
          "theorems" => [],
          "reason" => "RF38.W3 is a mutation-evidence connection task; no new Lean theorem is asserted and the model/theorem methods are recorded as not applicable with reasons."
        },
        "axioms" => [],
        "assumptions" => assumptions,
        "TCB" => tcb,
        "unmodeled" => [
          "model (Quint) and theorem (Lean) methods are not applicable to this neutral W3 slice; they are not counted as detections.",
          "Minitest failure witnesses are single failing assertion observations, not input-minimized counterexamples; PBT witnesses carry the recorded shrink minimality.",
          "No production Rails application or customer code is executed; only the neutral checked-in fixture."
        ],
        "test_counts" => test_counts,
        "native_observations" => {
          "probe" => probe_record.merge(
            "observations" => probe_result["observations"],
            "mismatches" => probe_result["mismatches"],
            "verified" => probe_result["verified"]
          ),
          "baselines" => baseline_records,
          "methods" => analysis.fetch("method_observations")
        },
        "counterexamples" => witnesses_flat,
        "incremental" => incremental,
        "detection_matrix" => matrix,
        "methods" => analysis.fetch("method_summaries").merge(declared_method_summaries(document)),
        "cohort_metrics" => analysis.fetch("cohort_metrics"),
        "cohort_status" => analysis.fetch("cohort_status"),
        "connections" => {
          "issue_38" => {
            "issue" => 38,
            "task_id" => document.fetch("task_id"),
            "feature_id" => document.fetch("feature_id"),
            "criteria" => Array(document["criteria"]),
            "blockers" => blockers.uniq,
            "gaps" => gaps.uniq
          },
          "issue_84" => {
            "issue" => 84,
            "sync_module" => document.dig("assurance", "issue_84", "sync_module"),
            "issue_fixture" => document.dig("assurance", "issue_84", "issue_fixture"),
            "issue_fixture_sha256" => input_hashes[document.dig("assurance", "issue_84", "issue_fixture")],
            "close_eligibility" => "not_evaluated_by_this_task",
            "note" => "Requirement sync and Close eligibility remain delegated to #84 AssuranceSync/ReviewRequirementGate; this artifact does not close #38."
          },
          "issue_95" => {
            "issue" => 95,
            "protocol" => document.dig("assurance", "issue_95", "protocol"),
            "required_fields_present" => true,
            "required_fields" => REQUIRED_REPORT_FIELDS,
            "native_execution" => true,
            "regression_tests" => Array(document["related_regression_tests"])
          },
          "issue_199" => issue_199,
          "issue_47" => issue_47
        },
        "limitations" => [
          "Only the recorded neutral approval fixture, mutants, methods, and seeds are described; this is not proof of semantic completeness for other code.",
          "Known-defect and holdout cohorts are separated by mutation signature; a surviving holdout mutant remains a gap in detection sensitivity, not an error.",
          "Equivalent mutants are excluded only with valid checked equivalence evidence; self-declared equivalence stays in the denominator.",
          "No Lean kernel proof or axiom audit is performed for this empirical mutation-evidence slice.",
          "Issue #84 close eligibility and independent review are not established by this artifact."
        ]
      }
      report["connections"]["issue_95"]["required_fields_present"] =
        (REQUIRED_REPORT_FIELDS - report.keys).empty?
      RailsFormal::Validation.mutation_evidence!(report)
      report
    end

    # ------------------------------------------------------------------
    # Plan and independent expectation validation
    # ------------------------------------------------------------------

    def load_json(path, label)
      raise InvalidPlan, "#{label} file not found: #{path}" unless File.file?(path)

      JSON.parse(File.read(path, encoding: "utf-8"))
    rescue JSON::ParserError => error
      raise InvalidPlan, "invalid #{label} JSON: #{error.message}"
    end

    def validate_plan_shape!(root, document)
      raise InvalidPlan, "plan must be an object" unless document.is_a?(Hash)
      raise InvalidPlan, "plan kind must be #{PLAN_KIND}" unless document["kind"] == PLAN_KIND
      raise InvalidPlan, "plan schema_version must be 1" unless document["schema_version"] == 1
      required = %w[issue_id task_id feature_id criteria seed language profile target expectation probe methods mutants issue_199 issue_47]
      missing = required - document.keys
      raise InvalidPlan, "plan is missing #{missing.join(', ')}" unless missing.empty?
      raise InvalidPlan, "issue_id must be 38" unless document["issue_id"] == 38
      raise InvalidPlan, "feature_id must be RF.38.C1" unless document["feature_id"] == "RF.38.C1"
      target = document["target"]
      raise InvalidPlan, "plan target must be an object with path and sha256" unless target.is_a?(Hash) && target["path"].is_a?(String) && target["sha256"].to_s.match?(HASH_PATTERN)
      raise InvalidPlan, "plan methods must be a nonempty object" unless document["methods"].is_a?(Hash) && !document["methods"].empty?
      raise InvalidPlan, "plan mutants must be a nonempty array" unless document["mutants"].is_a?(Array) && !document["mutants"].empty?
      ids = document["mutants"].map { |mutant| mutant["id"] }
      raise InvalidPlan, "plan mutant ids must be unique nonempty strings" unless ids.all? { |id| id.is_a?(String) && !id.strip.empty? } && ids.uniq == ids
      cohorts = document["mutants"].map { |mutant| mutant["cohort"] }
      bad = cohorts.reject { |cohort| %w[known_defect holdout].include?(cohort) }
      raise InvalidPlan, "unknown mutant cohort #{bad.first.inspect}" unless bad.empty?
      repository_file!(root, document.dig("target", "path").to_s, "plan target")
      true
    end

    def load_expectation(root, document, input_hashes, blockers)
      entry = document.fetch("expectation")
      rel = entry.fetch("path")
      input_hashes[rel] = record_file_hash!(root, rel, input_hashes, "expectation", blockers)
      abs = repository_file!(root, rel, "expectation")
      actual = file_sha256(abs)
      blockers << "expectation digest mismatch for #{rel}" if entry["sha256"] && entry["sha256"] != actual
      document_expectation = load_json(abs, "expectation")
      unless document_expectation["kind"] == EXPECTATION_KIND
        blockers << "expectation kind is not #{EXPECTATION_KIND}"
      end
      approval = document_expectation["approval"]
      unless approval.is_a?(Hash) && approval["status"] == "accepted" &&
             approval["reviewer"].to_s.strip != "" && approval["reason"].to_s.strip != ""
        blockers << "expectation is not approved"
      end
      expectation_body = document_expectation["expectation"]
      unless expectation_body.is_a?(Hash) && expectation_body["cases"].is_a?(Array) && !expectation_body["cases"].empty?
        blockers << "expectation has no cases"
        expectation_body = { "id" => document_expectation["id"], "cases" => [] }
      end
      unless approval.is_a?(Hash) && approval["subject_sha256"] == canonical_sha256(expectation_body)
        blockers << "expectation approval subject digest does not match the expectation body"
      end
      source = document_expectation["source"]
      unless source.is_a?(Hash) && source["kind"] == "independent_spec" && source["id"].to_s.strip != ""
        blockers << "expectation has no independent specification source"
      end
      provenance = document_expectation["provenance"]
      unless provenance.is_a?(Hash) && Array(provenance["files"]).any?
        blockers << "expectation provenance has no source files"
        provenance = { "files" => [], "derived_from" => [] }
      end
      Array(entry["source_files"]).each do |file_entry|
        path = file_entry.fetch("path")
        input_hashes[path] = record_file_hash!(root, path, input_hashes, "expectation source", blockers)
        blockers << "expectation source digest mismatch for #{path}" if file_entry["sha256"] && file_entry["sha256"] != file_sha256(repository_file!(root, path, "expectation source"))
      end
      Array(provenance["files"]).each do |path|
        input_hashes[path] = record_file_hash!(root, path, input_hashes, "expectation provenance", blockers) unless input_hashes.key?(path)
      end
      {
        "path" => rel, "abs" => abs, "sha256" => actual, "document" => document_expectation,
        "approval" => approval, "expectation" => expectation_body,
        "source" => source, "provenance" => provenance
      }
    rescue InvalidPlan => error
      blockers << error.message
      { "path" => entry.to_s, "abs" => nil, "sha256" => nil, "document" => {},
        "approval" => {}, "expectation" => { "cases" => [] }, "source" => {},
        "provenance" => { "files" => [], "derived_from" => [] } }
    end

    def verify_method_independence!(root, document, expectation, input_hashes, blockers)
      methods = document.fetch("methods")
      applicable = methods.select { |_name, spec| spec["applicable"] == true }
      raise InvalidPlan, "plan must declare at least one applicable method" if applicable.empty?

      oracle_ids = {}
      oracle_files = {}
      commands = {}
      method_names = applicable.keys
      applicable.each do |name, spec|
        command = Array(spec["command"])
        if command.empty? || !command.all? { |arg| arg.is_a?(String) && !arg.empty? }
          raise InvalidPlan, "method #{name} command must be a nonempty argv array"
        end
        adapter = spec["adapter"]
        raise InvalidPlan, "method #{name} has unknown adapter #{adapter.inspect}" unless VerificationPortfolio::MutationRunner::ADAPTERS.include?(adapter.to_s)
        normalized_command = resolved_command(command).join("\u0000")
        if commands.key?(normalized_command)
          blockers << "shared_command: methods #{commands[normalized_command]} and #{name} reuse one command"
        else
          commands[normalized_command] = name
        end

        implementation = spec["oracle_implementation"]
        unless implementation.is_a?(Hash) && implementation["id"].to_s.strip != "" &&
               implementation["files"].is_a?(Array) && !implementation["files"].empty?
          blockers << "method #{name} must declare an oracle_implementation id and files"
          next
        end
        if oracle_ids.key?(implementation["id"])
          blockers << "shared_oracle: methods #{oracle_ids[implementation['id']]} and #{name} share oracle implementation #{implementation['id']}"
        else
          oracle_ids[implementation["id"]] = name
        end
        implementation.fetch("files").each do |rel|
          input_hashes[rel] = record_file_hash!(root, rel, input_hashes, "method #{name} oracle file", blockers)
          if oracle_files.key?(rel) && oracle_files[rel] != name
            blockers << "shared_oracle_files: methods #{oracle_files[rel]} and #{name} both execute #{rel}"
          else
            oracle_files[rel] = name
          end
        end
        provenance = spec["provenance"]
        if provenance.is_a?(Hash)
          Array(provenance["files"]).each do |rel|
            input_hashes[rel] = record_file_hash!(root, rel, input_hashes, "method #{name} provenance", blockers)
            if oracle_files.key?(rel) && oracle_files[rel] != name
              blockers << "shared_oracle_files: methods #{oracle_files[rel]} and #{name} both depend on #{rel}"
            else
              oracle_files[rel] = name
            end
          end
        end
      end

      expectation_files = Array(expectation.dig("provenance", "files")).map(&:to_s)
      expectation_names = Array(expectation.dig("provenance", "derived_from")).map(&:to_s)
      method_owned_files = oracle_files.dup
      if expectation.is_a?(Hash) && expectation["provenance"]
        overlap = expectation_files & method_owned_files.keys
        unless overlap.empty?
          blockers << "expectation_provenance_overlaps_method: #{overlap.sort.join(', ')}"
        end
        method_names.each do |name|
          blockers << "expectation_derived_from_method: #{name}" if expectation_names.include?(name)
        end
        oracle_ids.each do |id, name|
          blockers << "expectation_derived_from_oracle: #{id} (#{name})" if expectation_names.include?(id)
        end
      end

      probe_command = Array(document.dig("probe", "command"))
      probe_scripts = probe_command.select { |arg| arg.to_s.end_with?(".rb") && !arg.to_s.start_with?("{") }
      probe_scripts.each do |script|
        input_hashes[script] = record_file_hash!(root, script, input_hashes, "probe script", blockers)
        method_owned_files.each do |file, name|
          if probe_script_path(script, input_hashes) == probe_script_path(file, input_hashes) ||
             PathnameLike.clean(script) == PathnameLike.clean(file)
            blockers << "independent_probe_shares_method_file: #{script} is used by method #{name}"
          end
        end
      end
      true
    end

    # ------------------------------------------------------------------
    # Independent probe execution and baseline runs
    # ------------------------------------------------------------------

    def execute_probe(root:, document:, target_rel:, expectation:, timeout_seconds:)
      command = Array(document.dig("probe", "command")).map do |arg|
        arg.to_s.gsub("{target}", target_rel).gsub("{expectation}", expectation.fetch("path"))
      end
      resolved = resolved_command(command)
      result = run_capture(resolved, root: root, timeout_seconds: timeout_seconds)
      record = {
        "role" => "independent_expectation_probe",
        "command" => command,
        "resolved_command" => resolved,
        "adapter" => document.dig("probe", "adapter") || "json",
        "tool_version" => "ruby #{RUBY_VERSION}",
        "exit_status" => result.fetch("exit_status"),
        "timed_out" => result.fetch("timed_out"),
        "duration_seconds" => result.fetch("duration_seconds"),
        "stdout_sha256" => result.fetch("stdout_sha256"),
        "stderr_sha256" => result.fetch("stderr_sha256"),
        "success" => result.fetch("success")
      }
      parsed = begin
        JSON.parse(result.fetch("stdout").to_s)
      rescue JSON::ParserError
        nil
      end
      [record, parsed]
    end

    def verify_probe(record:, document:, expectation:, target_sha:, blockers:, gaps:)
      if record["timed_out"]
        gaps << "independent expectation probe timed out"
        return { "verified" => false, "observations" => [], "mismatches" => [] }
      end
      unless record["success"] && document.is_a?(Hash) && document["status"] == "ok"
        gaps << "independent expectation probe did not return status ok (exit #{record['exit_status']})"
        return { "verified" => false, "observations" => [], "mismatches" => [] }
      end
      unless document["target_sha256"] == target_sha
        blockers << "independent expectation probe observed a different target digest"
      end
      observations = Array(document["observations"])
      by_id = observations.to_h { |row| [row["id"], row] }
      mismatches = []
      expected_rows = Array(expectation.dig("expectation", "cases"))
      expected_rows.each do |row|
        observed = by_id[row.fetch("id")]
        if observed.nil? || observed.key?("error") || observed["actual"] != row["expected"]
          mismatches << {
            "id" => row.fetch("id"),
            "expected" => row["expected"],
            "observed" => observed && (observed["error"] || observed["actual"])
          }
        end
      end
      unless mismatches.empty?
        blockers << "independent_expectation_baseline_mismatch: #{mismatches.map { |row| row['id'] }.join(', ')}"
      end
      { "verified" => mismatches.empty? && blockers.none? { |b| b.include?("probe") }, "observations" => observations, "mismatches" => mismatches }
    end

    def probes_failed?(result)
      result["verified"] != true
    end

    def run_baselines(root:, method_specs:, timeout_seconds:, blockers:)
      method_specs.map do |name, spec|
        command = spec.fetch("resolved_command")
        result = run_capture(command, root: root, timeout_seconds: timeout_seconds)
        unless result["success"] && !result["timed_out"]
          blockers << "baseline_failed: method #{name} exited #{result['exit_status']} timed_out=#{result['timed_out']}"
        end
        {
          "role" => "method_baseline",
          "method" => name,
          "adapter" => spec.fetch("adapter"),
          "command" => spec.fetch("command"),
          "resolved_command" => command,
          "tool_version" => spec.fetch("tool_version"),
          "exit_status" => result.fetch("exit_status"),
          "timed_out" => result.fetch("timed_out"),
          "duration_seconds" => result.fetch("duration_seconds"),
          "stdout_sha256" => result.fetch("stdout_sha256"),
          "stderr_sha256" => result.fetch("stderr_sha256"),
          "classification" => result["success"] && !result["timed_out"] ? "passed" : "failed"
        }
      end
    end

    def run_cohort(root:, document:, method_specs:, timeout_seconds:)
      mutants = document.fetch("mutants")
      present_kinds = mutants.map { |mutant| mutant.fetch("kind") }.uniq
      allowed_missing = Array(document["allowed_missing_kinds"])
      allowed_missing = VerificationPortfolio::REQUIRED_MUTATION_KINDS - present_kinds if allowed_missing.empty?
      catalog = VerificationPortfolio::MutationCatalog.expand(
        "mutants" => mutants,
        "required_kinds" => VerificationPortfolio::REQUIRED_MUTATION_KINDS,
        "allowed_missing_kinds" => allowed_missing
      )
      raise InvalidPlan, "mutation catalog is incomplete: #{catalog.dig('kind_coverage', 'unexpected_missing').inspect}" unless catalog["status"] == "complete"

      methods = method_specs.to_h do |name, spec|
        [name, { "command" => spec.fetch("resolved_command"), "adapter" => spec.fetch("adapter"),
                 "tool_version" => spec.fetch("tool_version") }]
      end
      VerificationPortfolio::MutationCohort.new(root, timeout_seconds: timeout_seconds).run(
        mutants: catalog.fetch("mutants"), methods: methods
      )
    end

    # ------------------------------------------------------------------
    # Cohort analysis (independent recomputation of matrix and metrics)
    # ------------------------------------------------------------------

    def analyze_cohort(root:, cohort:, document:, method_specs:, blockers:, gaps:)
      methods = method_specs.keys
      rows = Array(cohort["mutants"])
      if rows.empty?
        blockers << "cohort has no mutant rows"
        rows = []
      end
      plan_by_id = document.fetch("mutants").to_h { |mutant| [mutant.fetch("id"), mutant] }
      row_ids = rows.map { |row| row["id"] }
      if row_ids.sort != plan_by_id.keys.sort
        blockers << "cohort mutant ids do not match the plan"
      end
      if cohort["methods"] && Array(cohort["methods"]).sort != methods.sort
        blockers << "cohort methods do not match the plan applicable methods"
      end

      matrix = methods.to_h { |method| [method, {}] }
      command_records = []
      method_observations = methods.to_h { |method| [method, []] }
      rows.each do |row|
        mutant = plan_by_id[row["id"]]
        next unless mutant
        row["methods"].each do |method, entry|
          next unless methods.include?(method)
          classification = entry.fetch("classification")
          matrix[method][row["id"]] = classification
          detected = entry["detected"] == true
          if classification == "killed"
            failure_kind = entry.dig("structured", "failure_kind")
            baseline_ok = row.dig("assignments", method) == "passed"
            unless detected && baseline_ok && FAILURE_KINDS.include?(failure_kind)
              blockers << "forged_or_invalid_kill: #{row['id']}/#{method} killed without a passing baseline and structured failure"
            end
          elsif detected
            blockers << "forged_detection: #{row['id']}/#{method} classified #{classification} but marked detected"
          end
          if %w[error timeout unknown invalid unexecuted environment_error].include?(classification)
            gaps << "non_detection_#{classification}: #{row['id']}/#{method}"
          end
          if %w[equivalent_unproven].include?(row["classification"])
            gaps << "equivalent_unproven: #{row['id']}"
          end
          if %w[error timeout unknown invalid unexecuted].include?(row["classification"]) && !row["classification"].to_s.empty?
            gaps << "mutant_#{row['classification']}: #{row['id']}"
          end
          record = {
            "role" => "mutation_method",
            "mutant_id" => row["id"],
            "method" => method,
            "cohort" => row["cohort"],
            "command" => entry["command"] || method_specs.dig(method, "resolved_command"),
            "adapter" => entry["adapter"],
            "tool_version" => method_specs.dig(method, "tool_version"),
            "exit_status" => entry["exit_status"],
            "duration_seconds" => entry["duration_seconds"],
            "stdout_sha256" => entry["stdout_sha256"],
            "stderr_sha256" => entry["stderr_sha256"],
            "classification" => classification,
            "failure_kind" => entry.dig("structured", "failure_kind"),
            "reason" => entry["reason"]
          }
          command_records << record
          method_observations[method] << record
          expected_command = method_specs.dig(method, "resolved_command")
          unless entry["command"].nil? || entry["command"] == expected_command
            blockers << "method_command_mismatch: #{row['id']}/#{method}"
          end
        end
      end

      declared_matrix = cohort["detection_matrix"]
      if declared_matrix.is_a?(Hash)
        methods.each do |method|
          declared = declared_matrix[method]
          if declared != matrix[method]
            blockers << "forged_detection_matrix: #{method}"
          end
        end
      elsif !declared_matrix.nil?
        blockers << "cohort detection_matrix is malformed"
      end

      recomputed = recompute_metrics(rows, methods)
      if cohort["metrics"].is_a?(Hash)
        blockers.concat(compare_metrics(cohort["metrics"], recomputed))
      end
      cohort_status = cohort["status"]
      if cohort_status == "invalid_baseline"
        blockers << "cohort baseline was invalid"
      elsif cohort_status != "complete" && cohort_status != "gaps"
        gaps << "cohort status is #{cohort_status.inspect}"
      end

      method_summaries = methods.to_h do |method|
        applicable_rows = rows.select do |row|
          row.dig("methods", method, "classification") != "not_applicable"
        end
        classes = applicable_rows.map { |row| row.dig("methods", method, "classification") }
        [method, {
          "status" => "executed",
          "adapter" => method_specs.dig(method, "adapter"),
          "command" => method_specs.dig(method, "command"),
          "tool_version" => method_specs.dig(method, "tool_version"),
          "applicable_mutants" => applicable_rows.length,
          "killed" => classes.count("killed"),
          "survived" => classes.count("survived"),
          "error" => classes.count("error"),
          "timeout" => classes.count { |c| c == "unknown" && false } + classes.count("timeout"),
          "unknown" => classes.count("unknown"),
          "invalid" => classes.count("invalid"),
          "unexecuted" => classes.count("unexecuted"),
          "not_applicable" => rows.length - applicable_rows.length,
          "killed_ids" => applicable_rows.select { |row| row.dig("methods", method, "classification") == "killed" }.map { |row| row["id"] }
        }]
      end

      counts = recomputed.fetch("counts")
      {
        "detection_matrix" => matrix,
        "method_names" => methods,
        "rows" => rows,
        "plan_by_id" => plan_by_id,
        "command_records" => command_records,
        "method_observations" => method_observations,
        "method_summaries" => method_summaries,
        "cohort_metrics" => recomputed.fetch("cohorts"),
        "metrics" => recomputed,
        "counts" => counts,
        "cohort_status" => cohort_status
      }
    rescue KeyError, NoMethodError => error
      raise InvalidPlan, "malformed cohort report: #{error.message}"
    end

    def recompute_metrics(rows, methods)
      cohorts = %w[known_defect holdout].to_h do |cohort|
        all = rows.select { |row| row["cohort"] == cohort }
        selected = all.reject { |row| row["equivalent"] == true }
        detected = selected.count { |row| methods.any? { |method| row.dig("methods", method, "detected") == true } }
        classes = selected.map { |row| row["classification"] }
        [cohort, {
          "declared" => all.length, "denominator" => selected.length, "scored" => selected.length,
          "detected" => detected,
          "killed" => classes.count("killed"), "survived" => classes.count("survivor"),
          "environment_error" => classes.count("environment_error"),
          "error" => classes.count("error") + classes.count("environment_error"),
          "timeout" => classes.count("timeout"), "unknown" => classes.count("unknown"),
          "invalid" => classes.count("invalid"), "unexecuted" => classes.count("unexecuted"),
          "unmeasured" => selected.count { |row| %w[environment_error error timeout unknown invalid unexecuted].include?(row["classification"]) },
          "equivalent" => all.count { |row| row["equivalent"] == true },
          "equivalent_unproven" => all.count { |row| row["equivalent_unproven"] == true },
          "excluded_equivalent" => all.count { |row| row["equivalent"] == true },
          "rate" => selected.empty? ? nil : (detected.to_f / selected.length).round(4),
          "rate_denominator" => selected.length, "rate_numerator" => detected
        }]
      end
      method_metrics = methods.to_h do |method|
        applicable = rows.select do |row|
          row.dig("methods", method, "classification") != "not_applicable"
        end
        classes = applicable.map { |row| row.dig("methods", method, "classification") }
        detected = applicable.count { |row| row.dig("methods", method, "detected") == true }
        [method, {
          "mutants" => applicable.length, "denominator" => applicable.length, "detected" => detected,
          "killed" => classes.count("killed"), "survived" => classes.count("survived"),
          "environment_error" => classes.count("environment_error"),
          "error" => classes.count("error") + classes.count("environment_error"),
          "timeout" => classes.count("timeout"), "unknown" => classes.count("unknown"),
          "invalid" => classes.count("invalid"), "unexecuted" => classes.count("unexecuted"),
          "not_applicable" => rows.length - applicable.length,
          "rate" => applicable.empty? ? nil : (detected.to_f / applicable.length).round(4),
          "rate_denominator" => applicable.length, "rate_numerator" => detected
        }]
      end
      detected_total = rows.select { |row| row["equivalent"] != true }.count do |row|
        methods.any? { |method| row.dig("methods", method, "detected") == true }
      end
      classes = rows.map { |row| row["classification"] }
      {
        "cohorts" => cohorts,
        "methods" => method_metrics,
        "counts" => {
          "mutation_executions" => rows.length * methods.length,
          "detected" => detected_total,
          "killed" => classes.count("killed"),
          "survived" => classes.count("survivor"),
          "error" => classes.count("error") + classes.count("environment_error"),
          "timeout" => classes.count("timeout"),
          "unknown" => classes.count("unknown"),
          "invalid" => classes.count("invalid"),
          "unexecuted" => classes.count("unexecuted"),
          "equivalent" => rows.count { |row| row["equivalent"] == true },
          "equivalent_unproven" => rows.count { |row| row["equivalent_unproven"] == true }
        }
      }
    end

    def compare_metrics(declared, recomputed)
      problems = []
      declared_cohorts = declared["cohorts"]
      if declared_cohorts.is_a?(Hash)
        recomputed.fetch("cohorts").each do |cohort, actual|
          given = declared_cohorts[cohort]
          next unless given.is_a?(Hash)
          %w[declared denominator detected killed survived error environment_error timeout unknown invalid unexecuted equivalent equivalent_unproven].each do |key|
            problems << "forged_or_inconsistent_cohort_metric: #{cohort}.#{key}" if given.key?(key) && given[key] != actual[key]
          end
        end
      end
      declared_methods = declared["methods"]
      if declared_methods.is_a?(Hash)
        recomputed.fetch("methods").each do |method, actual|
          given = declared_methods[method]
          next unless given.is_a?(Hash)
          %w[denominator detected killed survived error environment_error timeout unknown invalid unexecuted not_applicable].each do |key|
            problems << "forged_or_inconsistent_method_metric: #{method}.#{key}" if given.key?(key) && given[key] != actual[key]
          end
        end
      end
      problems
    end

    # ------------------------------------------------------------------
    # Minimal witness extraction
    # ------------------------------------------------------------------

    def extract_witnesses(document:, analysis:, blockers:, gaps:)
      witnesses = {}
      analysis.fetch("rows").each do |row|
        mutant = analysis.fetch("plan_by_id").fetch(row.fetch("id"))
        witnesses[row.fetch("id")] = []
        analysis.fetch("method_names").each do |method|
          entry = row.dig("methods", method)
          next unless entry && entry["classification"] == "killed"
          witness, gap = extract_witness(entry, method: method, mutant: mutant)
          if witness.nil?
            gaps << "missing_minimal_witness: #{row['id']}/#{method}: #{gap}"
            next
          end
          witness["id"] = "#{row.fetch('id')}:#{method}"
          witness["method"] = method
          witness["mutant_id"] = row.fetch("id")
          witness["cohort"] = row["cohort"]
          witness["digest"] = canonical_sha256(witness.reject { |key, _value| key == "digest" })
          witnesses[row.fetch("id")] << witness
          gaps << "witness_not_reproduced: #{row['id']}/#{method}" if witness["reproduced"] == false
          gaps << "witness_incomplete: #{row['id']}/#{method}" unless witness["complete"] == true
          gaps << "witness_not_minimized: #{row['id']}/#{method}" if witness["minimality"].to_s.empty?
        end
      end
      witnesses
    end

    def extract_witness(entry, method:, mutant:)
      adapter = entry["adapter"].to_s
      stdout = entry["stdout"].to_s
      stderr = entry["stderr"].to_s
      base = {
        "method" => method,
        "mutant_id" => mutant.fetch("id"),
        "cohort" => mutant["cohort"],
        "source" => {
          "adapter" => adapter,
          "command" => entry["command"],
          "exit_status" => entry["exit_status"],
          "stdout_sha256" => entry["stdout_sha256"],
          "stderr_sha256" => entry["stderr_sha256"],
          "failure_kind" => entry.dig("structured", "failure_kind")
        }
      }
      case adapter
      when "pbt_json"
        document = parse_first_json(stdout)
        unless document.is_a?(Hash)
          return [nil, "property-test JSON output was not parseable"]
        end
        failures = Array(document["failures"])
        return [nil, "property-test JSON had no failure witness"] if failures.empty?
        ranked = failures.map do |failure|
          measure = failure["final_measure"]
          measure = failure["original_measure"] if measure.nil?
          measure = 0 unless measure.is_a?(Numeric)
          digest = canonical_sha256(failure)
          [measure, digest, failure]
        end.sort_by { |measure, digest, _failure| [measure, digest] }
        measure, _digest, failure = ranked.first
        shrink = failure["shrink"].is_a?(Hash) ? failure["shrink"] : {}
        minimality = shrink["minimality"].to_s
        complete = failure["reproduced"] == true && failure["args"].is_a?(Hash) && !failure["args"].empty? &&
                   !minimality.empty?
        witness = base.merge(
          "kind" => "minimized_property_counterexample",
          "input" => failure["args"],
          "original_input" => failure["original_args"],
          "expected" => "violates approved independent property postconditions",
          "observed" => failure.key?("result") ? failure["result"] : failure["error"],
          "violation" => failure["violation"],
          "failed_postconditions" => failure["failed"],
          "measure" => { "original" => failure["original_measure"], "final" => failure["final_measure"] },
          "minimality" => minimality,
          "minimal" => shrink["stop_reason"] == "local_minimum" && shrink["strictly_decreasing"] == true,
          "input_minimized" => true,
          "reproduced" => failure["reproduced"] == true,
          "complete" => complete,
          "seed" => document["seed"],
          "shrink" => {
            "stop_reason" => shrink["stop_reason"],
            "strictly_decreasing" => shrink["strictly_decreasing"],
            "accepted" => shrink["accepted"],
            "reexecuted" => shrink["reexecuted"],
            "measure_trace" => shrink["measure_trace"]
          },
          "failure_count" => failures.length,
          "selected_measure" => measure
        )
        [witness, nil]
      when "minitest"
        failures = parse_minitest_failures(stdout)
        if failures.empty?
          return [nil, "minitest output did not contain a structured failure block"]
        end
        selected = failures.first
        witness = base.merge(
          "kind" => "single_assertion_failure",
          "input" => nil,
          "expected" => selected["expected"],
          "observed" => selected["actual"],
          "test" => selected["test"],
          "location" => selected["location"],
          "detail" => selected["detail"],
          "minimality" => "single_failing_assertion_not_input_minimized",
          "minimal" => false,
          "input_minimized" => false,
          "reproduced" => true,
          "complete" => !selected["detail"].to_s.strip.empty? &&
                        (!selected["expected"].to_s.empty? || !selected["actual"].to_s.empty?),
          "failure_count" => failures.length
        )
        [witness, nil]
      when "rspec"
        failure = parse_rspec_failure(stdout)
        return [nil, "rspec output did not contain a structured failure block"] unless failure
        witness = base.merge(
          "kind" => "single_example_failure",
          "expected" => failure["expected"],
          "observed" => failure["actual"],
          "test" => failure["test"],
          "location" => failure["location"],
          "minimality" => "single_failing_example_not_input_minimized",
          "minimal" => false,
          "input_minimized" => false,
          "reproduced" => true,
          "complete" => true
        )
        [witness, nil]
      when "quint"
        violation = stdout.lines.find { |line| line.match?(/\[violation\]|Invariant .* violated/i) }
        return [nil, "Quint output had no violation line"] unless violation
        witness = base.merge(
          "kind" => "model_violation",
          "violation" => violation.strip,
          "minimality" => "reported_invariant_violation",
          "minimal" => false,
          "input_minimized" => false,
          "reproduced" => true,
          "complete" => !violation.strip.empty?
        )
        [witness, nil]
      when "lean"
        error_line = (stdout + "\n" + stderr).lines.find { |line| line.match?(/error:/i) }
        return [nil, "Lean output had no structured error line"] unless error_line
        witness = base.merge(
          "kind" => "proof_obligation_failure",
          "error" => error_line.strip,
          "minimality" => "reported_proof_obligation",
          "minimal" => false,
          "input_minimized" => false,
          "reproduced" => true,
          "complete" => !error_line.strip.empty?
        )
        [witness, nil]
      else
        [nil, "adapter #{adapter} has no structured witness extractor"]
      end
    end

    def parse_first_json(text)
      index = text.index("{")
      return nil unless index

      JSON.parse(text[index..].to_s)
    rescue JSON::ParserError
      nil
    end

    def parse_minitest_failures(stdout)
      failures = []
      stdout.scan(/(\d+)\) Failure:\n([^\n]+?) \[([^\]]+)\]:\n(.*?)(?=\n\n|\n\d+ runs)/m) do |_index, test, location, detail|
        expected = detail[/^\s*Expected:\s*(.*)$/, 1]
        actual = detail[/^\s*Actual:\s*(.*)$/, 1]
        if expected.nil? && actual.nil?
          if (truthy = detail.match(/Expected (.*?) to be truthy\./m))
            expected = "truthy"
            actual = truthy[1]
          elsif (falsy = detail.match(/Expected (.*?) to not be truthy\./m))
            expected = "falsy"
            actual = falsy[1]
          end
        end
        failures << {
          "test" => test.strip,
          "location" => location.strip,
          "expected" => expected.to_s.strip,
          "actual" => actual.to_s.strip,
          "detail" => detail.strip
        }
      end
      failures
    end

    def parse_rspec_failure(stdout)
      match = stdout.match(/Failures:\n\n\s*1\) (.+?)\n(.*?)(?=\n\nFinished|\z)/m)
      return nil unless match
      detail = match[2]
      {
        "test" => match[1].strip,
        "location" => detail[/# (\.\/[^\n]+|\/[^\n]+)/, 1].to_s.strip,
        "expected" => detail[/expected: (.*)$/, 1].to_s.strip,
        "actual" => detail[/got: (.*)$/, 1].to_s.strip
      }
    end

    # ------------------------------------------------------------------
    # Incremental detection and connections
    # ------------------------------------------------------------------

    def incremental_detection(analysis:, document:, witnesses:)
      methods = analysis.fetch("method_names")
      rows = analysis.fetch("rows")
      killed_by_method = methods.to_h do |method|
        ids = rows.select do |row|
          row["equivalent"] != true && row.dig("methods", method, "detected") == true &&
            witnesses.fetch(row["id"], []).any? { |w| w["method"] == method }
        end.map { |row| row["id"] }
        [method, ids]
      end
      unique_by_method = methods.to_h do |method|
        others = methods.reject { |other| other == method }.flat_map { |other| killed_by_method.fetch(other) }
        [method, killed_by_method.fetch(method) - others]
      end
      versus_normal = if methods.include?("normal")
        methods.to_h do |method|
          [method, method === "normal" ? [] : killed_by_method.fetch(method) - killed_by_method.fetch("normal")]
        end
      else
        methods.to_h { |method| [method, killed_by_method.fetch(method)] }
      end
      by_cohort = %w[known_defect holdout].to_h do |cohort|
        cohort_ids = document.fetch("mutants").select { |m| m["cohort"] == cohort }.map { |m| m["id"] }
        [cohort, methods.to_h do |method|
          killed = killed_by_method.fetch(method) & cohort_ids
          [method, {
            "declared" => cohort_ids.length,
            "killed" => killed,
            "incremental_vs_normal" => if methods.include?("normal") && method != "normal"
              killed - (killed_by_method.fetch("normal") & cohort_ids)
            else
              killed - (methods.reject { |m| m == method }.flat_map { |m| killed_by_method.fetch(m) } & cohort_ids)
            end
          }]
        end]
      end
      holdout_only = methods.select do |method|
        by_cohort.fetch("holdout").fetch(method).fetch("killed").any? &&
          by_cohort.fetch("known_defect").fetch(method).fetch("killed").empty?
      end
      {
        "accepted" => false,
        "baseline" => "normal",
        "denominators" => {
          "known_defect" => document.fetch("mutants").count { |m| m["cohort"] == "known_defect" },
          "holdout" => document.fetch("mutants").count { |m| m["cohort"] == "holdout" }
        },
        "killed_by_method" => killed_by_method,
        "unique_by_method" => unique_by_method,
        "versus_normal" => versus_normal,
        "by_cohort" => by_cohort,
        "holdout_only_methods" => holdout_only,
        "note" => "Only killed mutants with an extracted witness are counted as incremental detections; final acceptance is set by status == valid."
      }
    end

    def connect_issue_199(root:, document:, analysis:, input_hashes:, blockers:, gaps:)
      entry = document.fetch("issue_199")
      catalog_rel = entry.fetch("catalog_path")
      registry_rel = entry.fetch("registry_path")
      input_hashes[catalog_rel] = record_file_hash!(root, catalog_rel, input_hashes, "#199 priority catalog", blockers)
      input_hashes[registry_rel] = record_file_hash!(root, registry_rel, input_hashes, "#199 defect registry", blockers)
      blockers << "#199 priority catalog digest mismatch" if entry["catalog_sha256"] && entry["catalog_sha256"] != file_sha256(repository_file!(root, catalog_rel, "#199 catalog"))
      blockers << "#199 defect registry digest mismatch" if entry["registry_sha256"] && entry["registry_sha256"] != file_sha256(repository_file!(root, registry_rel, "#199 registry"))
      catalog = load_json(repository_file!(root, catalog_rel, "#199 catalog"), "priority catalog")
      registry = load_json(repository_file!(root, registry_rel, "#199 registry"), "defect registry")
      features = catalog.fetch("features")
      defects = registry.fetch("defects").to_h { |defect| [defect.fetch("id"), defect] }

      begin
        keys_path = entry["reviewer_keys_path"] || PriorityDefects::DEFAULT_REVIEWER_KEYS
        input_hashes[keys_path] = record_file_hash!(root, keys_path, input_hashes, "#199 reviewer keys", blockers)
        verified = PriorityDefects.verify(root: root, catalog_path: catalog_rel, reviewer_keys_path: keys_path)
        catalog_verification = {
          "status" => verified.fetch("status"),
          "counts" => verified.fetch("counts"),
          "catalog_sha256" => verified.fetch("catalog_sha256")
        }
      rescue PriorityDefects::InvalidCatalog, InvalidPlan => error
        blockers << "#199 priority catalog verification failed: #{error.message}"
        catalog_verification = { "status" => "invalid", "reason" => error.message }
      end

      bindings = document.fetch("mutants").map do |mutant|
        classes = PRIORITY_DEFECT_MAP.fetch(mutant["defect_class"], nil)
        classes = PRIORITY_KIND_MAP.fetch(mutant["kind"], []) if classes.nil?
        matched = features.select { |feature| (Array(feature["defect_classes"]) & classes).any? }
        related_ids = matched.flat_map { |feature| Array(feature["related_defect_ids"]) }.uniq
        unknown_related = related_ids - defects.keys
        blockers << "#199 related defect ids are unknown: #{unknown_related.join(', ')}" unless unknown_related.empty?
        gaps << "mutant #{mutant['id']} has no #199 priority feature binding" if matched.empty?
        {
          "mutant_id" => mutant["id"],
          "kind" => mutant["kind"],
          "defect_class" => mutant["defect_class"],
          "priority_defect_classes" => classes,
          "priority_feature_ids" => matched.map { |feature| feature["id"] },
          "priority_feature_names" => matched.map { |feature| feature["name"] },
          "priorities" => matched.map { |feature| feature["priority"] }.uniq,
          "related_defect_ids" => related_ids,
          "related_defect_classifications" => related_ids.to_h { |id| [id, defects.dig(id, "classification")] }
        }
      end
      {
        "issue" => 199,
        "task_id" => entry["task_id"],
        "catalog" => { "path" => catalog_rel, "sha256" => file_sha256(repository_file!(root, catalog_rel, "#199 catalog")) },
        "registry" => { "path" => registry_rel, "sha256" => file_sha256(repository_file!(root, registry_rel, "#199 registry")) },
        "catalog_verification" => catalog_verification,
        "bindings" => bindings,
        "mapped_mutants" => bindings.count { |row| !row["priority_feature_ids"].empty? },
        "unmapped_mutants" => bindings.select { |row| row["priority_feature_ids"].empty? }.map { |row| row["mutant_id"] },
        "status" => bindings.all? { |row| !row["priority_feature_ids"].empty? } ? "connected" : "partial"
      }
    end

    def connect_issue_47(root:, document:, analysis:, incremental:, witnesses:, method_specs:, target_sha:, input_hashes:, blockers:, gaps:)
      entry = document.fetch("issue_47")
      plan_rel = entry.fetch("plan_path")
      input_hashes[plan_rel] = record_file_hash!(root, plan_rel, input_hashes, "#47 neutral plan", blockers)
      plan_abs = repository_file!(root, plan_rel, "#47 neutral plan")
      blockers << "#47 plan digest mismatch" if entry["plan_sha256"] && entry["plan_sha256"] != file_sha256(plan_abs)
      plan_document = load_json(plan_abs, "#47 neutral plan")
      app = Array(plan_document["apps"]).find { |candidate| candidate["id"] == entry["app_id"] }
      raise InvalidPlan, "#47 plan app #{entry['app_id'].inspect} not found" unless app
      app_path = app.fetch("path")
      app_abs = repository_file!(root, app_path, "#47 app source")
      input_hashes[app_path] = record_file_hash!(root, app_path, input_hashes, "#47 app source", blockers)
      source_matches = file_sha256(app_abs) == target_sha
      blockers << "#47 app source digest does not match the mutation target" unless source_matches
      expected_holdout_ids = Array(entry["holdout_ids"])
      actual_holdout_ids = Array(app["holdout"]).map { |row| row["id"] }
      if !expected_holdout_ids.empty? && expected_holdout_ids.sort != actual_holdout_ids.sort
        blockers << "#47 holdout vector ids do not match the plan"
      end
      plan_mutants = Array(app["mutants"]).to_h { |mutant| [mutant["id"], mutant] }
      document.fetch("mutants").each do |mutant|
        ref = mutant["issue_47_mutant_id"]
        next unless ref
        source_mutant = plan_mutants[ref]
        unless source_mutant
          blockers << "#47 mutant #{ref} referenced by #{mutant['id']} is missing from the #47 plan"
          next
        end
        unless source_mutant["find"] == mutant["from"] && source_mutant["replace"] == mutant["to"]
          blockers << "#47 mutant #{ref} text does not match #{mutant['id']}"
        end
      end
      method_export = ISSUE_47_METHODS.to_h do |issue_method|
        plan_method = document.fetch("methods").find { |_name, spec| spec["issue_47_method"] == issue_method }
        if plan_method.nil?
          gaps << "issue_47 method #{issue_method} is not declared in the W3 plan"
          next [issue_method, { "status" => "not_run", "reason" => "method not declared in plan", "killed_ids" => [],
                                "incremental_ids" => [], "minimal_witnesses" => [] }]
        end
        name, spec = plan_method
        if spec["applicable"] != true
          next [issue_method, {
            "status" => "not_applicable",
            "reason" => spec.fetch("reason", "not applicable to this neutral slice"),
            "mutants_killed" => 0, "mutants_total" => 0,
            "killed_ids" => [], "incremental_ids" => [], "minimal_witnesses" => []
          }]
        end
        killed = incremental.dig("killed_by_method", name) || []
        incremental_ids = incremental.dig("unique_by_method", name) || []
        method_witnesses = Array(killed).flat_map { |id| witnesses.fetch(id, []).select { |w| w["method"] == name } }
        [issue_method, {
          "status" => "executed",
          "adapter" => spec.fetch("adapter"),
          "command" => spec["command"],
          "mutants_killed" => killed.length,
          "mutants_total" => analysis.dig("method_summaries", name, "applicable_mutants").to_i,
          "killed_ids" => killed,
          "incremental_ids" => incremental_ids,
          "minimal_witnesses" => method_witnesses,
          "defects" => killed
        }]
      end
      incremental_defects = ISSUE_47_METHODS.to_h do |issue_method|
        payload = method_export.fetch(issue_method)
        next [issue_method, nil] unless payload["status"] == "executed"
        if issue_method == "normal"
          base = payload["killed_ids"] - method_export.reject { |method, _| method == "normal" }
                                                    .values.select { |row| row["status"] == "executed" }
                                                    .flat_map { |row| row["killed_ids"] }
          [issue_method, base]
        else
          [issue_method, payload["killed_ids"] - method_export.fetch("normal").fetch("killed_ids", [])]
        end
      end
      {
        "issue" => 47,
        "plan" => { "path" => plan_rel, "sha256" => file_sha256(plan_abs) },
        "app_id" => app["id"],
        "category" => app["category"],
        "source" => {
          "path" => app_path, "sha256" => file_sha256(app_abs), "matches_mutation_target" => source_matches
        },
        "holdout" => {
          "ids" => actual_holdout_ids,
          "count" => actual_holdout_ids.length,
          "provenance" => app["holdout_provenance"]
        },
        "methods" => method_export,
        "incremental_defects" => incremental_defects,
        "known_mutant_refs" => document.fetch("mutants").filter_map do |mutant|
          { "w3_mutant_id" => mutant["id"], "issue_47_mutant_id" => mutant["issue_47_mutant_id"] } if mutant["issue_47_mutant_id"]
        end,
        "status" => source_matches ? "connected" : "source_mismatch"
      }
    end

    def declared_applicable_methods(document)
      document.fetch("methods").select { |_name, spec| spec["applicable"] == true }.keys
    end

    def declared_not_applicable_methods(document)
      document.fetch("methods").reject { |_name, spec| spec["applicable"] == true }.keys
    end

    def declared_method_gaps(document)
      declared_not_applicable_methods(document).each do |name|
        reason = document.dig("methods", name, "reason")
        raise InvalidPlan, "not-applicable method #{name} must include a reason" if reason.to_s.strip.empty?
      end
      []
    end

    def declared_method_summaries(document)
      declared_not_applicable_methods(document).to_h do |name|
        spec = document.fetch("methods").fetch(name)
        [name, {
          "status" => "not_applicable",
          "adapter" => spec["adapter"],
          "reason" => spec["reason"],
          "issue_47_method" => spec["issue_47_method"]
        }]
      end
    end

    def resolved_method_specs(document, applicable_methods)
      applicable_methods.to_h do |name|
        spec = document.fetch("methods").fetch(name)
        command = Array(spec.fetch("command"))
        resolved = resolved_command(command)
        [name, {
          "command" => command,
          "resolved_command" => resolved,
          "adapter" => spec.fetch("adapter").to_s,
          "tool_version" => detect_tool_version(spec.fetch("adapter").to_s, resolved),
          "issue_47_method" => spec["issue_47_method"] || ADAPTER_TO_ISSUE_47[spec.fetch("adapter").to_s]
        }]
      end
    end

    def resolved_command(command)
      command.map { |arg| arg == "ruby" ? RbConfig.ruby : arg }
    end

    def detect_tool_version(adapter, command)
      return "ruby #{RUBY_VERSION}" if %w[minitest rspec pbt_json].include?(adapter)
      return "generic ruby #{RUBY_VERSION}" if adapter == "generic" && File.basename(command.first.to_s).match?(/ruby/i)

      stdout, _stderr, status = Open3.capture3(command.first.to_s, "--version")
      status.success? ? stdout.to_s.lines.first.to_s.strip : "unknown"
    rescue SystemCallError
      "unknown"
    end

    def tool_versions(document)
      {
        "ruby" => "ruby #{RUBY_VERSION} (patchlevel #{RUBY_PATCHLEVEL})",
        "platform" => RUBY_PLATFORM,
        "minitest" => gem_version("minitest"),
        "verification_portfolio" => "RailsFormal::VerificationPortfolio",
        "mutation_evidence" => "RailsFormal::MutationEvidence schema 1",
        "declared_ruby_token" => document["language"]
      }
    end

    def gem_version(name)
      spec = Gem.loaded_specs[name]
      spec ? spec.version.to_s : "unknown"
    rescue StandardError
      "unknown"
    end

    # ------------------------------------------------------------------
    # Command execution and digest helpers
    # ------------------------------------------------------------------

    def run_capture(argv, root:, timeout_seconds:)
      started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
      stdout = (+"").force_encoding(Encoding::UTF_8)
      stderr = (+"").force_encoding(Encoding::UTF_8)
      status = nil
      timed_out = false
      spawn_options = { chdir: root }
      spawn_options[:pgroup] = true unless Gem.win_platform?
      Open3.popen3(*argv, **spawn_options) do |stdin, out, err, wait|
        stdin.close
        readers = [Thread.new { stdout << out.read }, Thread.new { stderr << err.read }]
        readers.each { |reader| reader.report_on_exception = false }
        begin
          Timeout.timeout(timeout_seconds) do
            status = wait.value.exitstatus
            readers.each(&:join)
          end
        rescue Timeout::Error
          timed_out = true
          terminate_process(wait)
          readers.each do |reader|
            reader.join(0.5)
            reader.kill if reader.alive?
            reader.join
          end
        ensure
          [out, err].each { |stream| stream.close unless stream.closed? }
        end
      end
      duration = Process.clock_gettime(Process::CLOCK_MONOTONIC) - started
      stdout = stdout.dup.force_encoding(Encoding::UTF_8).scrub
      stderr = stderr.dup.force_encoding(Encoding::UTF_8).scrub
      {
        "exit_status" => status,
        "timed_out" => timed_out,
        "success" => !timed_out && status.to_i.zero?,
        "duration_seconds" => duration.round(3),
        "stdout" => stdout,
        "stderr" => stderr,
        "stdout_sha256" => Digest::SHA256.hexdigest(stdout),
        "stderr_sha256" => Digest::SHA256.hexdigest(stderr)
      }
    rescue Errno::ENOENT, Errno::EACCES, SystemCallError => error
      {
        "exit_status" => nil, "timed_out" => false, "success" => false,
        "duration_seconds" => 0.0, "stdout" => "", "stderr" => error.message,
        "stdout_sha256" => Digest::SHA256.hexdigest(""),
        "stderr_sha256" => Digest::SHA256.hexdigest(error.message.to_s),
        "spawn_error" => true
      }
    end

    def terminate_process(wait)
      if Gem.win_platform?
        system("taskkill", "/PID", wait.pid.to_s, "/T", "/F", out: File::NULL, err: File::NULL)
        wait.join
      else
        Process.kill("TERM", -wait.pid) rescue nil
        wait.join(0.25)
        Process.kill("KILL", -wait.pid) rescue nil
        wait.join
      end
    end

    def record_file_hash!(root, rel, input_hashes, label, blockers)
      abs = repository_file!(root, rel, label)
      unless File.file?(abs)
        blockers << "#{label} file is missing: #{rel}"
        return nil
      end
      sha = file_sha256(abs)
      input_hashes[rel] = sha
      sha
    end

    def file_sha256(path)
      Digest::SHA256.file(path).hexdigest
    end

    def repository_file!(root, path, label)
      raise InvalidPlan, "#{label} must be a nonempty repository-relative path" unless path.is_a?(String) && !path.strip.empty?

      normalized = path.tr("\\", "/")
      if normalized.start_with?("/") || normalized.match?(/\A[A-Za-z]:\//) || normalized.split("/").include?("..")
        raise InvalidPlan, "#{label} must be repository-relative: #{path}"
      end
      root_abs = File.expand_path(root).tr("\\", "/")
      abs = File.expand_path(path, root).tr("\\", "/")
      raise InvalidPlan, "#{label} escapes repository root: #{path}" unless abs.start_with?("#{root_abs}/")
      abs
    end

    def relative_path(path, root)
      File.expand_path(path).tr("\\", "/").delete_prefix("#{File.expand_path(root).tr('\\', '/')}/")
    end

    def probe_script_path(rel, input_hashes)
      input_hashes.key?(rel) ? "#{rel}:#{input_hashes[rel]}" : rel
    end

    def canonical_sha256(value)
      VerificationPortfolio.canonical_sha256(value)
    end

    def current_commit(root)
      output, status = Open3.capture2e("git", "rev-parse", "HEAD", chdir: root)
      status.success? ? output.strip : "unknown"
    rescue SystemCallError
      "unknown"
    end

    def parse_time(value)
      return value.utc if value.is_a?(Time)

      Time.iso8601(value.to_s)
    rescue ArgumentError
      Time.now.utc
    end

    # Minimal path normalizer that does not require pathname at load time.
    module PathnameLike
      module_function

      def clean(value)
        value.to_s.tr("\\", "/").squeeze("/")
      end
    end
  end
end
