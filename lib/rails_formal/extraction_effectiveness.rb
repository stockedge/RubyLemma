# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "time"
require "timeout"
require "tmpdir"

require_relative "architecture"
require_relative "business_rule_inventory"
require_relative "extraction_candidates"
require_relative "extraction_equivalence"
require_relative "spec_views"
require_relative "validation"

module RailsFormal
  # W-RF03.4 / Issue #200: before/after effectiveness measurement for the
  # neutral Rails extraction refactoring.
  #
  # This module measures objective structural facts (rule duplication,
  # source-to-spec traceability, changed files, canonical definitions) and
  # binds optional human-study evidence through the #43 comprehension gate and
  # W-RF03.3 semantic-preservation evidence. It never applies a refactoring to
  # the scanned checkout, never calls an LLM, and never infers comprehension
  # from LOC or proof counts.
  module ExtractionEffectiveness
    VERSION = "1.0.0"
    SCHEMA_VERSION = 1
    KIND = "rails_formal_extraction_effectiveness"
    ENGINE_ROOT = File.expand_path("../..", __dir__)
    INVENTORY_TOOL = File.join(ENGINE_ROOT, "tools", "business_rule_inventory.rb")
    CANDIDATES_TOOL = File.join(ENGINE_ROOT, "tools", "extraction_candidates.rb")
    DOMAIN_MODULE_RELATIVE = "app/domain/extraction_domain_rules.rb"
    REQUIRED_RULE_KINDS = %w[authorization calculation approval].freeze
    STATUSES = %w[measured unverified incomplete rejected].freeze
    HUMAN_GAP = "human_comprehension_evaluation_not_executed"

    class InvalidInput < ArgumentError; end

    module_function

    def sha256_file(path)
      Digest::SHA256.file(path).hexdigest
    end

    def sha256_text(path)
      Digest::SHA256.hexdigest(File.binread(path).gsub("\r\n", "\n"))
    end

    def canonical_value(value)
      case value
      when Hash
        value.keys.map(&:to_s).sort.to_h do |key|
          [key, canonical_value(value.key?(key) ? value[key] : value[key.to_sym])]
        end
      when Array
        value.map { |item| canonical_value(item) }
      else
        value
      end
    end

    def canonical_sha256(value)
      Digest::SHA256.hexdigest(JSON.generate(canonical_value(value)))
    end

    def relative_or_basename(path, root)
      expanded = File.expand_path(path)
      base = File.expand_path(root)
      prefix = base.end_with?(File::SEPARATOR) ? base : "#{base}#{File::SEPARATOR}"
      if expanded.start_with?(prefix)
        expanded.delete_prefix(prefix).tr("\\", "/")
      else
        File.basename(expanded)
      end
    end

    def inside_directory?(candidate, base)
      c = File.expand_path(candidate).tr("\\", "/").sub(%r{/\z}, "")
      b = File.expand_path(base).tr("\\", "/").sub(%r{/\z}, "")
      if Gem.win_platform?
        c = c.downcase
        b = b.downcase
      end
      c == b || c.start_with?("#{b}/")
    end

    def sanitize_argument(value, redactions = [])
      text = value.to_s
      redactions.each do |from, to|
        next if from.to_s.empty?

        expanded = File.expand_path(from.to_s)
        [from.to_s, expanded, expanded.tr("\\", "/")].uniq.sort_by { |item| -item.length }.each do |needle|
          text = text.gsub(needle, to)
        end
      end
      [ENGINE_ROOT, Dir.pwd].uniq.each do |root|
        next if root.to_s.empty?

        [root.to_s, root.to_s.tr("\\", "/")].uniq.sort_by { |item| -item.length }.each do |needle|
          text = text.gsub(needle, "<repo>")
        end
      end
      %w[TEMP TMP].each do |name|
        value_env = ENV[name].to_s
        text = text.gsub(value_env, "<temp>") unless value_env.empty?
      end
      text.gsub(%r{[A-Za-z]:[\\/][^\s"']+}, "<abs-path>")
    end

    def capture_command(argv, chdir:, timeout:, redactions: [])
      started = Time.now.utc
      clock = Process.clock_gettime(Process::CLOCK_MONOTONIC)
      sanitized = argv.map { |arg| sanitize_argument(arg, redactions) }
      begin
        stdout, stderr, status = Timeout.timeout(timeout) { Open3.capture3(*argv, chdir: chdir) }
        {
          "id" => nil,
          "command" => sanitized,
          "exit_status" => status.exitstatus,
          "timed_out" => false,
          "missing_executable" => false,
          "started_at" => started.iso8601,
          "duration_seconds" => (Process.clock_gettime(Process::CLOCK_MONOTONIC) - clock).round(3),
          "stdout" => stdout.dup.force_encoding(Encoding::UTF_8).scrub,
          "stderr" => stderr.dup.force_encoding(Encoding::UTF_8).scrub
        }
      rescue Timeout::Error
        {
          "id" => nil,
          "command" => sanitized,
          "exit_status" => 124,
          "timed_out" => true,
          "missing_executable" => false,
          "started_at" => started.iso8601,
          "duration_seconds" => (Process.clock_gettime(Process::CLOCK_MONOTONIC) - clock).round(3),
          "stdout" => "",
          "stderr" => "timeout after #{timeout}s"
        }
      rescue Errno::ENOENT => error
        {
          "id" => nil,
          "command" => sanitized,
          "exit_status" => 127,
          "timed_out" => false,
          "missing_executable" => true,
          "started_at" => started.iso8601,
          "duration_seconds" => (Process.clock_gettime(Process::CLOCK_MONOTONIC) - clock).round(3),
          "stdout" => "",
          "stderr" => "#{error.class}: #{error.message}"
        }
      end
    end

    def command_record(entry, id)
      {
        "id" => id,
        "command" => entry.fetch("command"),
        "exit_status" => entry.fetch("exit_status"),
        "timed_out" => entry.fetch("timed_out"),
        "missing_executable" => entry.fetch("missing_executable", false),
        "started_at" => entry.fetch("started_at"),
        "duration_seconds" => entry.fetch("duration_seconds"),
        "stdout_sha256" => Digest::SHA256.hexdigest(entry.fetch("stdout")),
        "stderr_sha256" => Digest::SHA256.hexdigest(entry.fetch("stderr"))
      }
    end

    def git_head(root)
      out, _err, status = Open3.capture3("git", "-C", root, "rev-parse", "HEAD")
      status.success? ? out.strip : nil
    rescue Errno::ENOENT
      nil
    end

    def git_dirty(root)
      out, _err, status = Open3.capture3("git", "-C", root, "status", "--porcelain=v1", "--", ".")
      status.success? ? !out.strip.empty? : nil
    rescue Errno::ENOENT
      nil
    end

    def list_relative_files(root)
      base = File.expand_path(root)
      Dir.glob(File.join(base, "**", "*"), File::FNM_DOTMATCH).filter_map do |path|
        next unless File.file?(path)

        relative_or_basename(path, base)
      end.sort
    end

    def tree_sha256(root)
      base = File.expand_path(root)
      entries = list_relative_files(base).map do |relative|
        [relative, sha256_file(File.join(base, relative))]
      end
      Digest::SHA256.hexdigest(JSON.generate(entries))
    end

    def default_metrics
      zero_dup = {
        "duplicate_group_count" => 0,
        "duplicated_site_count" => 0,
        "scattered_rule_count" => 0,
        "rule_count" => 0,
        "site_count" => 0,
        "test_site_count" => 0,
        "unconfirmed_site_count" => 0,
        "dynamic_call_count" => 0,
        "rules" => {}
      }
      zero_trace = {
        "occurrence_count" => 0,
        "with_rule_id_and_source_span" => { "count" => 0, "rate" => 0.0 },
        "with_independent_typed_contract" => { "count" => 0, "rate" => 0.0 },
        "with_kernel_checked_proof" => { "count" => 0, "rate" => 0.0 },
        "with_approved_normative_spec" => { "count" => 0, "rate" => 0.0 },
        "traceable_to_spec_rate" => 0.0,
        "proved_traceability_rate" => 0.0
      }
      {
        "status" => "not_run",
        "rule_duplication" => {
          "before" => zero_dup,
          "after" => zero_dup,
          "delta" => {
            "duplicate_group_reduction" => 0,
            "duplicated_site_reduction" => 0,
            "scattered_rule_reduction" => 0,
            "duplicate_group_reduction_rate" => 0.0
          },
          "centralized_definitions" => {
            "path" => DOMAIN_MODULE_RELATIVE,
            "sha256" => nil,
            "function_count" => 0,
            "per_rule" => {}
          },
          "refactoring_scope" => { "changed_file_count" => 0, "changed_files" => [] }
        },
        "source_to_spec_traceability" => {
          "definition" => "Denominator is the number of consolidated source occurrences from W-RF03.2 candidates; levels are reported separately and never collapsed into an approved-normative-spec claim.",
          "before" => zero_trace,
          "after" => zero_trace,
          "delta" => {
            "traceable_to_spec_rate" => 0.0,
            "proved_traceability_rate" => 0.0
          }
        },
        "comprehension" => {
          "status" => "not_run",
          "measured" => false,
          "human_results_claimed" => false,
          "claims_allowed" => ["no comprehension claim"],
          "gate_status" => nil,
          "provenance_kind" => nil,
          "study_supplied" => false,
          "study_sha256" => nil,
          "problems" => ["study_not_supplied"],
          "raw_gate_metrics" => nil,
          "metrics" => nil,
          "comparison" => nil,
          "denominators" => { "groups" => [], "tasks" => 0, "answers" => {}, "impact_predictions" => {}, "comprehension_duration_samples" => {}, "incident_answers" => {}, "incident_diagnosis_duration_samples" => {} },
          "negative_effects" => [],
          "limitations" => ["No independent human comprehension evaluation was executed; no comprehension claim is made."]
        },
        "loc_auxiliary" => {
          "before" => 0,
          "after" => 0,
          "delta" => 0,
          "not_understanding_metric" => true,
          "note" => "Line counts are auxiliary only and are never used as understanding-debt or comprehension evidence."
        }
      }
    end

    def default_evidence_shape
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "tool" => {
          "name" => KIND,
          "version" => VERSION,
          "ruby_version" => RUBY_VERSION,
          "prism_version" => Prism::VERSION,
          "llm_used" => false,
          "input_root_basename" => nil,
          "duration_seconds" => 0.0
        },
        "mapping" => {
          "issue_id" => "#200",
          "criterion_id" => "RF03.C3",
          "task_id" => "W-RF03.4",
          "feature_id" => "RF03.W4",
          "language" => "ruby",
          "profile" => "rails_formal_extraction_effectiveness_v1"
        },
        "mode" => "isolated_before_after_measurement",
        "status" => "incomplete",
        "reason" => "",
        "blockers" => [],
        "gaps" => [],
        "commit" => {
          "repository_commit" => git_head(ENGINE_ROOT),
          "repository_dirty" => git_dirty(ENGINE_ROOT),
          "source_root_git_commit" => nil,
          "source_root_relative" => nil
        },
        "tool_versions" => {
          "ruby" => RUBY_VERSION,
          "prism" => Prism::VERSION
        },
        "commands" => [],
        "input_artifact_hashes" => {},
        "output_artifact_hashes" => {},
        "proof_name_and_type" => [],
        "axioms" => { "allowed" => [], "by_theorem" => {}, "disallowed" => [], "audit_status" => "not_run" },
        "assumptions" => [],
        "TCB" => [],
        "unproved_boundaries" => [],
        "limitations" => [],
        "semantic_preservation_binding" => {
          "status" => "not_supplied",
          "source" => "w_rf03_3_equivalence_evidence",
          "evidence_sha256" => nil,
          "candidate_count" => 0,
          "matched_candidates" => 0,
          "proof_count" => 0,
          "reason" => "W-RF03.3 equivalence evidence was not supplied."
        },
        "metrics" => default_metrics,
        "test_counts" => {},
        "native_observations" => {},
        "counterexamples" => [],
        "findings" => [],
        "governance" => {
          "refactoring_applied_to_source" => false,
          "auto_apply_forbidden" => true,
          "approved_for_refactor" => false,
          "approved_normative_spec" => false,
          "llm_used" => false,
          "issue_closed" => false,
          "loc_not_understanding_metric" => true,
          "human_results_claimed" => false,
          "semantic_preservation_verified" => false,
          "claims_allowed" => ["no comprehension claim"],
          "normative_specification" => {
            "status" => "not_established",
            "llm_used" => false,
            "llm_summary_is_normative" => false,
            "descriptive_only" => true,
            "reason" => "Descriptive measurements and independent contracts are not a human-approved normative specification."
          },
          "requires_human_review_and_pr" => true
        },
        "connections" => {},
        "started_at" => nil,
        "finished_at" => nil
      }
    end

    def run_inventory(root:, rules_path:, repository:, output_path:, timeout:, redactions:)
      argv = [
        RbConfig.ruby, INVENTORY_TOOL, "scan",
        "--root", root,
        "--rules", rules_path,
        "--repository", repository,
        "--output", output_path,
        "--timeout", timeout.to_s
      ]
      capture_command(argv, chdir: ENGINE_ROOT, timeout: timeout + 5, redactions: redactions)
    end

    def rule_duplication_summary(inventory)
      rules = inventory.fetch("rules")
      duplicates = Array(inventory.dig("analysis", "duplicates"))
      all_sites = {}
      per_rule = rules.to_h do |rule|
        rule_duplicates = duplicates.select { |entry| entry["rule_id"] == rule["id"] }
        sites = {}
        rule_duplicates.each do |entry|
          Array(entry["sites"]).each do |site|
            source = site.fetch("source")
            key = [source["path"], source["line"], source["column"], source["end_line"], source["end_column"]]
            sites[key] = true
            all_sites[key] = true
          end
        end
        [rule["id"], {
          "kind" => rule["kind"],
          "site_count" => rule["site_count"],
          "file_count" => Array(rule["files"]).length,
          "duplicate_group_count" => rule_duplicates.length,
          "duplicated_site_count" => sites.length,
          "scattered" => rule["scattered"] == true,
          "duplicate_expressions" => rule_duplicates.map { |entry| entry["normalized_expression"] }.compact.uniq.sort
        }]
      end
      site_denominator = inventory.dig("scan", "denominators", "sites") || {}
      {
        "duplicate_group_count" => duplicates.length,
        "duplicated_site_count" => all_sites.length,
        "scattered_rule_count" => per_rule.values.count { |row| row["scattered"] },
        "rule_count" => rules.length,
        "site_count" => site_denominator.fetch("total", 0),
        "test_site_count" => site_denominator.dig("by_category", "test").to_i,
        "unconfirmed_site_count" => site_denominator.dig("by_status", "unconfirmed").to_i,
        "dynamic_call_count" => Array(inventory.dig("analysis", "dynamic_calls")).length,
        "rules" => per_rule
      }
    end

    def inventory_loc(inventory)
      Array(inventory.dig("scan", "categories")).sum do |_category, payload|
        Array(payload["files"]).sum { |file| file["line_count"].to_i }
      end
    end

    def candidate_site_rows(candidates)
      rows = []
      candidates.each do |candidate|
        candidate.fetch("sites").each do |site|
          source = site.fetch("source")
          rows << {
            "candidate_id" => candidate.fetch("id"),
            "function_name" => candidate.dig("proposed_function", "name"),
            "rule_id" => candidate.fetch("rule_id"),
            "path" => source.fetch("path"),
            "line" => source.fetch("line"),
            "column" => source.fetch("column"),
            "end_line" => source.fetch("end_line"),
            "end_column" => source.fetch("end_column"),
            "sha256" => source.fetch("sha256"),
            "source_expression" => candidate.dig("proposed_function", "source_expression")
          }
        end
      end
      rows
    end

    def traceability_level(count, denominator)
      rate = denominator.positive? ? (count.to_f / denominator).round(4) : 0.0
      { "count" => count, "rate" => rate }
    end

    def traceability_summary(site_rows, candidates_by_name, proof_verified:)
      denominator = site_rows.length
      rule_bound = site_rows.count do |row|
        !row["rule_id"].to_s.empty? && !row["path"].to_s.empty? &&
          row["line"].to_i >= 1 && row["sha256"].to_s.match?(/\A[0-9a-f]{64}\z/)
      end
      contracted = site_rows.count do |row|
        candidate = candidates_by_name[row["function_name"]]
        candidate && candidate.dig("contract", "status") == "complete" &&
          candidate.dig("contract", "oracle", "status") == "matched"
      end
      proved = proof_verified ? denominator : 0
      normative = 0
      {
        "occurrence_count" => denominator,
        "with_rule_id_and_source_span" => traceability_level(rule_bound, denominator),
        "with_independent_typed_contract" => traceability_level(contracted, denominator),
        "with_kernel_checked_proof" => traceability_level(proved, denominator),
        "with_approved_normative_spec" => traceability_level(normative, denominator),
        "traceable_to_spec_rate" => traceability_level(contracted, denominator)["rate"],
        "proved_traceability_rate" => traceability_level(proved, denominator)["rate"]
      }
    end

    def comprehension_denominators(study)
      return { "groups" => [], "tasks" => 0, "answers" => {}, "impact_predictions" => {}, "comprehension_duration_samples" => {}, "incident_answers" => {}, "incident_diagnosis_duration_samples" => {} } unless study.is_a?(Hash)

      tasks = Array(study["tasks"])
      groups = (study["groups"].is_a?(Hash) ? study["groups"].keys : [])
      groups.to_h do |group|
        [group, nil]
      end
      {
        "groups" => groups,
        "tasks" => tasks.length,
        "answers" => groups.to_h { |group| [group, tasks.sum { |task| Array(task.dig("answers", group)).length }] },
        "impact_predictions" => groups.to_h { |group| [group, tasks.sum { |task| Array(task.dig("impact_predictions", group)).length }] },
        "comprehension_duration_samples" => groups.to_h { |group| [group, tasks.sum { |task| Array(task.dig("durations_seconds", group)).length }] },
        "incident_answers" => groups.to_h { |group| [group, tasks.sum { |task| Array(task.dig("incident_answers", group)).length }] },
        "incident_diagnosis_duration_samples" => groups.to_h { |group| [group, tasks.sum { |task| Array(task.dig("incident_diagnosis_seconds", group)).length }] }
      }
    end

    def evaluate_comprehension(study_path:, study_root:, input_hashes:, redactions:)
      return [default_metrics.fetch("comprehension"), nil] if study_path.nil?

      path = File.expand_path(study_path)
      raise InvalidInput, "study file not found: #{File.basename(path)}" unless File.file?(path)

      study_sha = sha256_file(path)
      input_hashes["study"] = {
        "path" => relative_or_basename(path, ENGINE_ROOT),
        "sha256" => study_sha
      }
      study = JSON.parse(File.read(path, encoding: "utf-8"))
      gate = SpecViews::ComprehensionGate.new(study).evaluate
      root_for_evidence = study_root ? File.expand_path(study_root) : ENGINE_ROOT
      architecture = Architecture.comprehension_evidence(study, gate_report: gate, root: root_for_evidence)
      measured = architecture["status"] == "descriptive_ready" && architecture["human_results_claimed"] == true
      summary = {
        "status" => architecture.fetch("status"),
        "measured" => measured,
        "human_results_claimed" => architecture.fetch("human_results_claimed"),
        "claims_allowed" => Array(architecture.fetch("claims_allowed")),
        "gate_status" => architecture.fetch("gate_status"),
        "provenance_kind" => architecture["provenance_kind"],
        "study_supplied" => true,
        "study_path" => relative_or_basename(path, ENGINE_ROOT),
        "study_sha256" => study_sha,
        "problems" => Array(architecture.fetch("problems")),
        "raw_gate_metrics" => gate["metrics"],
        "metrics" => measured ? architecture["metrics"] : nil,
        "comparison" => measured ? architecture["comparison"] : nil,
        "denominators" => comprehension_denominators(study),
        "negative_effects" => Array(architecture.fetch("negative_effects")),
        "limitations" => Array(architecture.fetch("limitations"))
      }
      [summary, gate]
    end

    def compare_candidates!(generated, evidence_document, source_file_hashes)
      expected = generated.to_h do |candidate|
        [
          candidate.dig("proposed_function", "name"),
          {
            "rule_id" => candidate["rule_id"],
            "source_expression" => candidate.dig("proposed_function", "source_expression"),
            "refactored_call_expression" => ExtractionEquivalence.refactored_call_expression(candidate),
            "sites" => candidate.fetch("sites").map do |site|
              source = site.fetch("source")
              [source["path"], source["line"], source["column"], source["end_line"], source["end_column"], source["sha256"]]
            end.sort
          }
        ]
      end
      evidence_candidates = Array(evidence_document["candidates"])
      actual = evidence_candidates.to_h do |candidate|
        [
          candidate["function_name"],
          {
            "rule_id" => candidate["rule_id"],
            "source_expression" => candidate["source_expression"],
            "refactored_call_expression" => candidate["refactored_call_expression"],
            "sites" => Array(candidate["sites"]).map do |site|
              [site["path"], site["line"], site["column"], site["end_line"], site["end_column"], site["sha256"]]
            end.sort
          }
        ]
      end
      return { "ok" => false, "matched" => 0, "reason" => "candidate function/site set differs from W-RF03.2 candidates" } unless expected.keys.sort == actual.keys.sort && expected == actual && evidence_candidates.all? { |row| row["status"] == "proved_under_contract_and_replayed" }

      evidence_source_hashes = evidence_document.dig("input_artifact_hashes", "source_files")
      return { "ok" => false, "matched" => 0, "reason" => "W-RF03.3 evidence has no source_files digests" } unless evidence_source_hashes.is_a?(Hash)

      candidate_files = generated.flat_map { |candidate| candidate.fetch("files") }.uniq
      stale = candidate_files.find { |path| source_file_hashes[path].nil? || evidence_source_hashes[path] != source_file_hashes[path] }
      return { "ok" => false, "matched" => 0, "reason" => "W-RF03.3 source digest is stale for #{stale}" } if stale

      { "ok" => true, "matched" => expected.length, "reason" => "all W-RF03.2 candidate functions, sites, and source digests match W-RF03.3 evidence" }
    end

    def bind_semantic_preservation(equivalence_path:, generated_candidates:, source_file_hashes:, input_hashes:, binding:, proof_fields:, counterexamples:, blockers:, gaps:, findings:)
      if equivalence_path.nil?
        gaps << "semantic_preservation_evidence_not_supplied"
        return
      end
      path = File.expand_path(equivalence_path)
      raise InvalidInput, "equivalence evidence not found: #{File.basename(path)}" unless File.file?(path)

      digest = sha256_file(path)
      input_hashes["equivalence"] = {
        "path" => relative_or_basename(path, ENGINE_ROOT),
        "sha256" => digest
      }
      evidence = JSON.parse(File.read(path, encoding: "utf-8"))
      begin
        Validation.extraction_equivalence!(evidence)
      rescue ArgumentError, KeyError => error
        binding["status"] = "invalid"
        binding["evidence_sha256"] = digest
        binding["reason"] = "W-RF03.3 evidence failed validation: #{error.message}"
        blockers << "semantic_preservation_evidence_invalid"
        counterexamples << {
          "kind" => "semantic_preservation_evidence_invalid",
          "equivalent_claimed" => false,
          "reason" => error.message
        }
        return
      end

      binding["evidence_sha256"] = digest
      binding["candidate_count"] = generated_candidates.length
      if evidence["status"] != "proved_under_contract"
        binding["status"] = "not_proved"
        binding["reason"] = "W-RF03.3 evidence status is #{evidence['status'].inspect}, not proved_under_contract"
        gaps << "semantic_preservation_not_proved"
        return
      end

      comparison = compare_candidates!(generated_candidates, evidence, source_file_hashes)
      unless comparison["ok"]
        binding["status"] = "mismatch"
        binding["reason"] = comparison["reason"]
        blockers << "semantic_preservation_evidence_mismatch"
        counterexamples << {
          "kind" => "semantic_preservation_evidence_mismatch",
          "equivalent_claimed" => false,
          "reason" => comparison["reason"]
        }
        return
      end

      binding["status"] = "proved_under_contract"
      binding["matched_candidates"] = comparison["matched"]
      binding["proof_count"] = Array(evidence["proof_name_and_type"]).length
      binding["reason"] = comparison["reason"]
      proof_fields["proof_name_and_type"] = JSON.parse(JSON.generate(Array(evidence["proof_name_and_type"])))
      proof_fields["axioms"] = JSON.parse(JSON.generate(evidence.fetch("axioms")))
      proof_fields["assumptions"] = Array(evidence.fetch("assumptions")) + Array(proof_fields["assumptions"])
      proof_fields["TCB"] = Array(evidence.fetch("TCB")) + Array(proof_fields["TCB"])
      proof_fields["unproved_boundaries"] = Array(evidence.fetch("unproved_boundaries")) + Array(proof_fields["unproved_boundaries"])
      Array(evidence["counterexamples"]).each do |entry|
        counterexamples << JSON.parse(JSON.generate(entry))
      end
      findings << {
        "kind" => "semantic_preservation_bound",
        "wrf033_status" => evidence["status"],
        "wrf033_sha256" => digest,
        "proved_candidates" => comparison["matched"],
        "proof_statement_count" => proof_fields["proof_name_and_type"].length
      }
    end

    def measure(root:, workspace: nil, candidates_path: nil, equivalence_path: nil, study_path: nil,
                study_root: nil, rules_path: nil, timeout: 120)
      raise InvalidInput, "timeout must be a positive integer" unless timeout.is_a?(Integer) && timeout.positive?

      started = Time.now.utc
      clock = Process.clock_gettime(Process::CLOCK_MONOTONIC)
      root = File.expand_path(root.to_s)
      raise InvalidInput, "scanned root does not exist: #{File.basename(root)}" unless File.directory?(root)

      if workspace
        workspace = File.expand_path(workspace.to_s)
        raise InvalidInput, "workspace must be outside the scanned checkout" if inside_directory?(workspace, root)
        FileUtils.mkdir_p(workspace)
        cleanup_workspace = false
      else
        workspace = Dir.mktmpdir("rf03-effectiveness-")
        cleanup_workspace = true
      end

      document = default_evidence_shape
      document["tool"]["input_root_basename"] = File.basename(root)
      document["commit"]["source_root_git_commit"] = git_head(root)
      document["commit"]["source_root_relative"] = relative_or_basename(root, ENGINE_ROOT)

      input_hashes = {}
      output_hashes = {}
      commands = []
      blockers = []
      gaps = []
      findings = []
      counterexamples = []
      redactions = [[root, "<root>"], [workspace, "<workspace>"], [ENGINE_ROOT, "<repo>"]]

      before_tree = tree_sha256(root)
      rules = rules_path ? File.expand_path(rules_path) : BusinessRuleInventory::DEFAULT_CATALOG
      raise InvalidInput, "rule catalog not found: #{File.basename(rules)}" unless File.file?(rules)

      input_hashes["rule_catalog"] = {
        "path" => relative_or_basename(rules, ENGINE_ROOT),
        "sha256" => sha256_file(rules)
      }

      # 1. Before inventory (read-only static scan).
      before_inventory_path = File.join(workspace, "before_inventory.json")
      before_run = run_inventory(
        root: root, rules_path: rules, repository: "#{File.basename(root)}_before",
        output_path: before_inventory_path, timeout: timeout, redactions: redactions
      )
      commands << command_record(before_run, "inventory_before")
      before_inventory = nil
      if before_run["timed_out"] || before_run["missing_executable"] || before_run["exit_status"] != 0 || !File.file?(before_inventory_path)
        blockers << "inventory_before_failed"
      else
        begin
          before_inventory = JSON.parse(File.read(before_inventory_path, encoding: "utf-8"))
          Validation.business_rule_inventory!(before_inventory)
          output_hashes["before_inventory.json"] = sha256_file(before_inventory_path)
        rescue JSON::ParserError, ArgumentError => error
          blockers << "inventory_before_invalid: #{error.message}"
          before_inventory = nil
        end
      end

      source_file_hashes = {}
      if before_inventory
        before_inventory.fetch("scan").fetch("categories").each_value do |payload|
          Array(payload["files"]).each do |file|
            source_file_hashes[file.fetch("path")] = file.fetch("sha256") if file["status"] == "analyzed"
          end
        end
        input_hashes["source_files"] = source_file_hashes.sort.to_h
      end

      # 2. Candidate generation or supplied candidates.
      candidates = nil
      if candidates_path
        candidate_file = File.expand_path(candidates_path)
        raise InvalidInput, "candidates file not found: #{File.basename(candidate_file)}" unless File.file?(candidate_file)

        input_hashes["candidates"] = {
          "path" => relative_or_basename(candidate_file, ENGINE_ROOT),
          "sha256" => sha256_file(candidate_file)
        }
        begin
          candidates = JSON.parse(File.read(candidate_file, encoding: "utf-8"))
          Validation.extraction_candidates!(candidates)
        rescue JSON::ParserError, ArgumentError => error
          blockers << "candidates_invalid: #{error.message}"
          candidates = nil
        end
      else
        candidate_file = File.join(workspace, "candidates.json")
        candidate_run = capture_command(
          [
            RbConfig.ruby, CANDIDATES_TOOL, "generate",
            "--root", root, "--rules", rules,
            "--repository", File.basename(root),
            "--output", candidate_file, "--timeout", timeout.to_s
          ],
          chdir: ENGINE_ROOT, timeout: timeout + 5, redactions: redactions
        )
        commands << command_record(candidate_run, "candidates_generate")
        if candidate_run["timed_out"] || candidate_run["missing_executable"] || candidate_run["exit_status"] != 0 || !File.file?(candidate_file)
          blockers << "candidate_generation_failed"
        else
          begin
            candidates = JSON.parse(File.read(candidate_file, encoding: "utf-8"))
            Validation.extraction_candidates!(candidates)
            output_hashes["candidates.json"] = sha256_file(candidate_file)
          rescue JSON::ParserError, ArgumentError => error
            blockers << "candidates_invalid: #{error.message}"
            candidates = nil
          end
        end
      end

      safe_candidates = candidates ? Array(candidates["candidates"]).select { |candidate| candidate["status"] == "safe_candidate_requires_review" } : []
      blockers << "no_safe_candidates" if safe_candidates.empty?
      candidates_by_name = safe_candidates.to_h { |candidate| [candidate.dig("proposed_function", "name"), candidate] }

      safe_candidates.each do |candidate|
        unless candidate.dig("contract", "status") == "complete" && candidate.dig("contract", "oracle", "status") == "matched"
          gaps << "candidate_contract_incomplete:#{candidate.dig('proposed_function', 'name')}"
        end
      end
      missing_kinds = REQUIRED_RULE_KINDS - safe_candidates.map { |candidate| candidate["kind"] }.uniq
      gaps << "missing_rule_kind_coverage:#{missing_kinds.join(',')}" unless missing_kinds.empty?

      site_rows = safe_candidates.empty? ? [] : candidate_site_rows(safe_candidates)
      location_keys = site_rows.map { |row| [row["function_name"], row["path"], row["line"], row["column"], row["end_line"], row["end_column"]] }
      if location_keys.uniq.length != location_keys.length
        blockers << "overlapping_candidate_sites"
      end

      # 3. Isolated after copy and after inventory.
      after_inventory = nil
      domain_module_source = nil
      domain_module_sha = nil
      after_root = File.join(workspace, "rails_after")
      changed_files = []
      if before_inventory && !safe_candidates.empty?
        domain_module_source = ExtractionEquivalence.render_domain_module(safe_candidates)
        domain_module_path = File.join(workspace, "extraction_domain_rules.rb")
        File.binwrite(domain_module_path, domain_module_source)
        domain_module_sha = sha256_file(domain_module_path)
        output_hashes["extraction_domain_rules.rb"] = domain_module_sha

        original_files = list_relative_files(root)
        FileUtils.rm_rf(after_root)
        ExtractionEquivalence.build_rails_app_copy(root, after_root, candidates: safe_candidates, domain_module_source: domain_module_source)
        current_files = list_relative_files(after_root)
        extra_files = current_files - original_files - [DOMAIN_MODULE_RELATIVE]
        extra_files.each { |relative| FileUtils.rm_f(File.join(after_root, relative)) }
        expected_after_files = (original_files + [DOMAIN_MODULE_RELATIVE]).sort
        if list_relative_files(after_root) != expected_after_files
          blockers << "isolated_after_tree_mismatch"
        end

        safe_candidates.each do |candidate|
          function_name = candidate.dig("proposed_function", "name")
          call = ExtractionEquivalence.refactored_call_expression(candidate)
          source_files = candidate.fetch("files")
          text = source_files.map { |relative| File.read(File.join(after_root, relative), encoding: "utf-8") }.join("\n")
          occurrences = text.scan(call).length
          if occurrences != candidate.fetch("sites").length
            blockers << "replacement_call_count_mismatch:#{function_name}"
          end
          old_expression = candidate.dig("proposed_function", "source_expression").gsub(/\s+/, " ").strip
          normalized_text = text.gsub(/\s+/, " ")
          if normalized_text.include?(old_expression)
            blockers << "original_expression_remains:#{function_name}"
          end
          definitions = domain_module_source.scan(/^\s*def #{Regexp.escape(function_name)}\(/).length
          blockers << "canonical_definition_count_mismatch:#{function_name}" unless definitions == 1
        end

        safe_candidates.flat_map { |candidate| candidate.fetch("files") }.uniq.sort.each do |relative|
          before_sha = sha256_text(File.join(root, relative))
          after_sha = sha256_text(File.join(after_root, relative))
          changed_files << {
            "path" => relative,
            "before_sha256" => before_sha,
            "after_sha256" => after_sha,
            "changed" => before_sha != after_sha
          }
        end
        unless changed_files.all? { |entry| entry["changed"] }
          blockers << "refactoring_did_not_change_all_candidate_files"
        end
        domain_sha = sha256_file(File.join(after_root, DOMAIN_MODULE_RELATIVE))
        refactoring_scope = {
          "schema_version" => 1,
          "kind" => "rails_formal_effectiveness_refactoring_scope",
          "source_root_modified" => false,
          "domain_module" => { "path" => DOMAIN_MODULE_RELATIVE, "sha256" => domain_sha },
          "changed_file_count" => changed_files.count { |entry| entry["changed"] },
          "files" => changed_files
        }
        scope_path = File.join(workspace, "refactoring_scope.json")
        File.binwrite(scope_path, JSON.pretty_generate(refactoring_scope) + "\n")
        output_hashes["refactoring_scope.json"] = sha256_file(scope_path)

        after_inventory_path = File.join(workspace, "after_inventory.json")
        after_run = run_inventory(
          root: after_root, rules_path: rules, repository: "#{File.basename(root)}_after",
          output_path: after_inventory_path, timeout: timeout, redactions: redactions
        )
        commands << command_record(after_run, "inventory_after")
        if after_run["timed_out"] || after_run["missing_executable"] || after_run["exit_status"] != 0 || !File.file?(after_inventory_path)
          blockers << "inventory_after_failed"
        else
          begin
            after_inventory = JSON.parse(File.read(after_inventory_path, encoding: "utf-8"))
            Validation.business_rule_inventory!(after_inventory)
            output_hashes["after_inventory.json"] = sha256_file(after_inventory_path)
          rescue JSON::ParserError, ArgumentError => error
            blockers << "inventory_after_invalid: #{error.message}"
            after_inventory = nil
          end
        end
      end

      after_tree = tree_sha256(root)
      if before_tree != after_tree
        blockers << "scanned_root_modified"
      end

      # 4. Semantic preservation evidence (optional W-RF03.3 document).
      proof_fields = {
        "proof_name_and_type" => [],
        "axioms" => { "allowed" => [], "by_theorem" => {}, "disallowed" => [], "audit_status" => "not_run" },
        "assumptions" => [
          "Before/after inventory measurements scan the same neutral source tree except for the isolated candidate refactoring copy; no customer or proprietary data is used.",
          "Rule duplication is measured from W-RF03.1 inventory duplicate groups and canonical definitions, not from LOC."
        ],
        "TCB" => [
          "Ruby/Prism static parser and W-RF03.1 BusinessRuleInventory scanner",
          "W-RF03.2 ExtractionCandidates static candidate generator",
          "W-RF03.3 ExtractionEquivalence isolated copy builder and proof/replay evidence",
          "Ruby JSON and digest implementation used to hash and validate artifacts"
        ],
        "unproved_boundaries" => [
          "Static inventory heuristics may misidentify or miss business-rule sites; every unconfirmed/dynamic entry remains explicit in the inventories.",
          "This measurement does not establish a human-approved normative specification.",
          "Without a completed #43 human study, comprehension accuracy, impact prediction, and work time remain unverified."
        ]
      }
      bind_semantic_preservation(
        equivalence_path: equivalence_path,
        generated_candidates: safe_candidates,
        source_file_hashes: source_file_hashes,
        input_hashes: input_hashes,
        binding: document["semantic_preservation_binding"],
        proof_fields: proof_fields,
        counterexamples: counterexamples,
        blockers: blockers,
        gaps: gaps,
        findings: findings
      )
      binding_proved = document.dig("semantic_preservation_binding", "status") == "proved_under_contract"

      # 5. #43 comprehension evidence.
      comprehension, _gate = evaluate_comprehension(
        study_path: study_path, study_root: study_root, input_hashes: input_hashes, redactions: redactions
      )

      # 6. Metrics.
      metrics = default_metrics
      if before_inventory && after_inventory
        before_dup = rule_duplication_summary(before_inventory)
        after_dup = rule_duplication_summary(after_inventory)
        reduction = before_dup["duplicate_group_count"] - after_dup["duplicate_group_count"]
        reduction_rate = before_dup["duplicate_group_count"].positive? ? (reduction.to_f / before_dup["duplicate_group_count"]).round(4) : 0.0
        changed_count = changed_files.count { |entry| entry["changed"] }
        centralized = {
          "path" => DOMAIN_MODULE_RELATIVE,
          "sha256" => domain_module_sha,
          "function_count" => safe_candidates.length,
          "per_rule" => safe_candidates.group_by { |candidate| candidate["rule_id"] }.transform_values(&:length)
        }
        before_trace = traceability_summary(site_rows, candidates_by_name, proof_verified: binding_proved)
        after_trace = traceability_summary(site_rows, candidates_by_name, proof_verified: binding_proved).merge(
          "replacement_call_sites_verified" => site_rows.length
        )
        metrics = {
          "status" => "measured",
          "rule_duplication" => {
            "before" => before_dup,
            "after" => after_dup,
            "delta" => {
              "duplicate_group_reduction" => reduction,
              "duplicated_site_reduction" => before_dup["duplicated_site_count"] - after_dup["duplicated_site_count"],
              "scattered_rule_reduction" => before_dup["scattered_rule_count"] - after_dup["scattered_rule_count"],
              "duplicate_group_reduction_rate" => reduction_rate
            },
            "centralized_definitions" => centralized,
            "refactoring_scope" => {
              "changed_file_count" => changed_count,
              "changed_files" => changed_files.select { |entry| entry["changed"] }.map { |entry| entry["path"] }
            }
          },
          "source_to_spec_traceability" => {
            "definition" => "Denominator is the number of consolidated source occurrences from W-RF03.2 candidates; approval/contract/proof levels are reported separately and never collapsed into an approved-normative-spec claim.",
            "before" => before_trace,
            "after" => after_trace,
            "delta" => {
              "traceable_to_spec_rate" => (after_trace["traceable_to_spec_rate"] - before_trace["traceable_to_spec_rate"]).round(4),
              "proved_traceability_rate" => (after_trace["proved_traceability_rate"] - before_trace["proved_traceability_rate"]).round(4)
            }
          },
          "comprehension" => comprehension,
          "loc_auxiliary" => {
            "before" => inventory_loc(before_inventory),
            "after" => after_inventory ? inventory_loc(after_inventory) + domain_module_source.to_s.lines.length : nil,
            "delta" => after_inventory ? (inventory_loc(after_inventory) + domain_module_source.to_s.lines.length - inventory_loc(before_inventory)) : nil,
            "not_understanding_metric" => true,
            "note" => "Line counts are auxiliary only and are never used as understanding-debt or comprehension evidence."
          }
        }
        if after_dup["duplicate_group_count"].positive?
          gaps << "residual_rule_duplication_after_refactor"
        end
        gaps << "rule_duplication_not_reduced" unless after_dup["duplicate_group_count"] < before_dup["duplicate_group_count"]
        if after_dup["duplicate_group_count"] > before_dup["duplicate_group_count"]
          blockers << "rule_duplication_increased"
        end
      else
        metrics["comprehension"] = comprehension
        metrics["status"] = "not_run"
        gaps << "inventory_measurement_not_completed"
      end

      gaps << HUMAN_GAP unless comprehension["measured"]
      gaps = gaps.uniq
      blockers = blockers.uniq

      status = if blockers.any?
        "rejected"
      elsif !binding_proved
        "incomplete"
      elsif gaps.any? { |gap| gap != HUMAN_GAP }
        "incomplete"
      elsif comprehension["measured"]
        "measured"
      else
        "unverified"
      end

      reason = case status
      when "measured"
        "before/after duplication and traceability were measured, W-RF03.3 semantic preservation was bound, and an independent #43 descriptive study was supplied with recorded provenance"
      when "unverified"
        "before/after duplication and traceability were measured and W-RF03.3 semantic preservation was bound, but the independent #43 human comprehension evaluation was not executed; no comprehension claim is made"
      when "incomplete"
        "before/after measurement was recorded with explicit gaps: #{gaps.join('; ')}"
      else
        "measurement rejected due to blockers: #{blockers.join('; ')}"
      end

      claims_allowed = comprehension["measured"] ? Array(comprehension["claims_allowed"]) : ["no comprehension claim"]
      governance = document["governance"]
      governance["human_results_claimed"] = comprehension["human_results_claimed"]
      governance["semantic_preservation_verified"] = binding_proved
      governance["claims_allowed"] = claims_allowed
      governance["normative_specification"] = {
        "status" => "not_established",
        "llm_used" => false,
        "llm_summary_is_normative" => false,
        "descriptive_only" => true,
        "reason" => "Descriptive measurements and independent contracts are not a human-approved normative specification."
      }

      issue_43_payload = {
        "task_id" => "W-RF03.4",
        "issue_id" => 200,
        "comprehension_status" => comprehension["status"],
        "human_results_claimed" => comprehension["human_results_claimed"],
        "claims_allowed" => claims_allowed,
        "gate_status" => comprehension["gate_status"],
        "denominators" => comprehension["denominators"],
        "negative_effects_count" => Array(comprehension["negative_effects"]).length,
        "study_supplied" => comprehension["study_supplied"]
      }
      issue_185_payload = {
        "task_id" => "W-RF03.4",
        "issue_id" => 200,
        "rule_duplication" => metrics["rule_duplication"],
        "source_to_spec_traceability" => metrics["source_to_spec_traceability"],
        "comprehension" => {
          "status" => comprehension["status"],
          "measured" => comprehension["measured"],
          "human_results_claimed" => comprehension["human_results_claimed"],
          "metrics" => comprehension["metrics"]
        },
        "loc_auxiliary_only" => true,
        "human_evaluation_verified" => comprehension["measured"]
      }
      connections = {
        "issue_43" => {
          "status" => "connected",
          "target_issue" => 43,
          "artifact" => {
            "kind" => "rails_formal_rf03_w4_issue43_export",
            "sha256" => canonical_sha256(issue_43_payload),
            "payload" => issue_43_payload
          }
        },
        "issue_185" => {
          "status" => "connected",
          "target_issue" => 185,
          "artifact" => {
            "kind" => "rails_formal_rf03_w4_issue185_export",
            "sha256" => canonical_sha256(issue_185_payload),
            "payload" => issue_185_payload
          }
        },
        "issue_84" => {
          "sync_module" => "RailsFormal::ReviewRequirementGate",
          "close_eligibility" => "not_evaluated_by_this_task"
        },
        "issue_95" => {
          "protocol" => "Issue #95 common work protocol",
          "required_fields_present" => true
        }
      }

      test_counts = {
        "candidates" => safe_candidates.length,
        "candidate_sites" => site_rows.length,
        "centralized_definitions" => safe_candidates.length,
        "duplicate_groups_before" => metrics.dig("rule_duplication", "before", "duplicate_group_count").to_i,
        "duplicate_groups_after" => metrics.dig("rule_duplication", "after", "duplicate_group_count").to_i,
        "duplicated_sites_before" => metrics.dig("rule_duplication", "before", "duplicated_site_count").to_i,
        "duplicated_sites_after" => metrics.dig("rule_duplication", "after", "duplicated_site_count").to_i,
        "inventory_sites_before" => metrics.dig("rule_duplication", "before", "site_count").to_i,
        "inventory_sites_after" => metrics.dig("rule_duplication", "after", "site_count").to_i,
        "changed_files" => changed_files.count { |entry| entry["changed"] },
        "proof_theorems" => proof_fields["proof_name_and_type"].length,
        "counterexamples" => counterexamples.length,
        "study_tasks" => comprehension.dig("denominators", "tasks").to_i,
        "study_groups" => Array(comprehension.dig("denominators", "groups")).length,
        "study_answers" => comprehension.dig("denominators", "answers").values.sum.to_i
      }

      native_observations = {
        "inventory_before" => before_inventory ? {
          "status" => before_inventory["status"],
          "input_manifest_sha256" => before_inventory["input_manifest_sha256"],
          "display" => before_inventory.dig("scan", "display")
        } : nil,
        "inventory_after" => after_inventory ? {
          "status" => after_inventory["status"],
          "input_manifest_sha256" => after_inventory["input_manifest_sha256"],
          "display" => after_inventory.dig("scan", "display")
        } : nil,
        "source_tree_sha256_before" => before_tree,
        "source_tree_sha256_after" => after_tree,
        "source_unchanged" => before_tree == after_tree,
        "refactoring_scope" => {
          "changed_file_count" => changed_files.count { |entry| entry["changed"] },
          "domain_module" => DOMAIN_MODULE_RELATIVE,
          "domain_module_sha256" => domain_module_sha
        },
        "semantic_preservation" => {
          "status" => document.dig("semantic_preservation_binding", "status"),
          "matched_candidates" => document.dig("semantic_preservation_binding", "matched_candidates"),
          "proof_count" => proof_fields["proof_name_and_type"].length
        },
        "comprehension" => {
          "status" => comprehension["status"],
          "measured" => comprehension["measured"],
          "human_results_claimed" => comprehension["human_results_claimed"]
        }
      }

      document["status"] = status
      document["reason"] = reason
      document["blockers"] = blockers
      document["gaps"] = gaps
      document["commands"] = commands
      document["input_artifact_hashes"] = input_hashes.sort.to_h
      document["output_artifact_hashes"] = output_hashes.sort.to_h
      document["proof_name_and_type"] = proof_fields["proof_name_and_type"]
      document["axioms"] = proof_fields["axioms"]
      document["assumptions"] = proof_fields["assumptions"].uniq
      document["TCB"] = proof_fields["TCB"].uniq
      document["unproved_boundaries"] = proof_fields["unproved_boundaries"].uniq
      document["limitations"] = [
        "All measurements use a neutral in-repository Rails fixture; no customer, employer, or proprietary source is included.",
        "Before/after structural metrics are static inventory observations, not a proof of business intent.",
        "Human comprehension accuracy, change-impact prediction, and work time require the independent #43 study; when absent this artifact reports no comprehension claim.",
        "LOC is reported only as an auxiliary observation and is never treated as understanding-debt reduction.",
        "No refactoring was applied to the scanned source checkout and no Issue was closed by this measurement."
      ]
      document["metrics"] = metrics
      document["test_counts"] = test_counts
      document["native_observations"] = native_observations
      document["counterexamples"] = counterexamples
      document["findings"] = findings
      document["governance"] = governance
      document["connections"] = connections
      document["started_at"] = started.iso8601
      document["finished_at"] = Time.now.utc.iso8601
      document["tool"]["duration_seconds"] = (Process.clock_gettime(Process::CLOCK_MONOTONIC) - clock).round(4)

      Validation.extraction_effectiveness!(document)
      document
    rescue InvalidInput
      raise
    ensure
      FileUtils.rm_rf(workspace) if cleanup_workspace && workspace && defined?(cleanup_workspace) && cleanup_workspace
    end
  end
end
