# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "time"
require "timeout"

require_relative "evidence"
require_relative "governance"
require_relative "read_only_inventory"
require_relative "spec_views"
require_relative "stable_digest"
require_relative "trusted_approval"
require_relative "validation"
require_relative "verification_portfolio"

module RailsFormal
  # Issue #198 W-RF01.2: resumable, fail-closed integrated workflow over the
  # existing Rails Formal CLIs. Every stage persists a versioned artifact whose
  # digest, target commit, contract digest, evidence digest, and status are bound
  # into a checksummed manifest. No stage turns an unapproved candidate into a
  # proved specification; execution is isolated and requires explicit consent.
  module Workflow
    VERSION = "1.0.0"
    KIND = "rails_formal_workflow_manifest"
    ENGINE_ROOT = File.expand_path("../..", __dir__)

    STAGES = %w[
      inventory evidence descriptive approval spec-map verification-plan
      execute counterexample report
    ].freeze

    DEPENDENCIES = {
      "inventory" => [],
      "evidence" => ["inventory"],
      "descriptive" => ["evidence"],
      "approval" => ["descriptive"],
      "spec-map" => ["approval"],
      "verification-plan" => ["approval"],
      "execute" => ["approval", "verification-plan"],
      "counterexample" => ["verification-plan"],
      "report" => STAGES.reject { |stage| stage == "report" }
    }.freeze

    HARD_PREREQUISITES = DEPENDENCIES.merge("report" => []).freeze

    STAGE_CONTRACT = {
      "name" => "rails_formal_workflow_stage_contract",
      "version" => 1,
      "stages" => STAGES,
      "dependencies" => DEPENDENCIES,
      "rules" => {
        "manifest_schema_version" => 1,
        "workflow_risk_floor" => "linked_scenario_high_v3",
        "unapproved_candidate_proved" => false,
        "target_ruby_executed_without_explicit_allow" => false,
        "external_llm_allowed" => false,
        "timeout_is_success" => false,
        "execution_pass_is_proof" => false
      }
    }.freeze
    CONTRACT_SHA256 = StableDigest.sha256(STAGE_CONTRACT)

    ALLOWED_STAGE_STATUSES = %w[
      complete pending_approval blocked rejected failed timeout
    ].freeze

    class InvalidInput < ArgumentError; end
    class ManifestError < StandardError; end
    class PolicyViolation < StandardError; end

    module_function

    def canonical_digest(value)
      StableDigest.sha256(value)
    end

    def normalize_path(path)
      path.to_s.tr("\\", "/").sub(%r{/\z}, "")
    end

    # Resolve symlinked ancestors even when the final workspace directory does
    # not exist yet. This keeps the checkout/workspace separation check correct
    # for aliases such as /var -> /private/var on macOS.
    def canonical_destination(path)
      expanded = File.expand_path(path.to_s)
      cursor = expanded
      suffix = []
      until File.exist?(cursor) || File.symlink?(cursor)
        parent = File.dirname(cursor)
        raise InvalidInput, "workspace has no existing ancestor" if parent == cursor

        suffix.unshift(File.basename(cursor))
        cursor = parent
      end
      resolved = File.realpath(cursor)
      File.expand_path(File.join(resolved, *suffix))
    rescue SystemCallError => error
      raise InvalidInput, "cannot resolve workspace path: #{error.class}"
    end

    def inside_directory?(candidate, base)
      c = normalize_path(candidate)
      b = normalize_path(base)
      if Gem.win_platform?
        c = c.downcase
        b = b.downcase
      end
      c == b || c.start_with?("#{b}/")
    end

    def relative_path?(path)
      path.is_a?(String) && !path.empty? && !path.start_with?("/", "\\") &&
        !path.match?(/\A[A-Za-z]:/) && !path.split(/[\\\/]/).include?("..")
    end

    def validate_manifest_document!(document, workspace:)
      begin
        Validation.workflow_manifest!(document)
      rescue ArgumentError => error
        raise ManifestError, "manifest schema validation failed: #{error.message}"
      end
      expected = StableDigest.sha256(document.reject { |key, _| key == "manifest_checksum" })
      raise ManifestError, "manifest checksum mismatch (file was modified or corrupted)" unless
        document["manifest_checksum"] == expected
      contract = document.fetch("contract")
      raise ManifestError, "manifest contract name is invalid" unless contract["name"] == STAGE_CONTRACT["name"]
      raise ManifestError, "manifest contract version is invalid" unless contract["version"] == 1
      raise ManifestError, "manifest contract digest mismatch" unless contract["sha256"] == CONTRACT_SHA256
      raise ManifestError, "manifest contract stage list mismatch" unless contract["stages"] == STAGES
      workflow = document.fetch("workflow")
      expected_workflow = { "name" => "rails_formal_workflow", "version" => VERSION,
                            "issue" => "#198", "task" => "W-RF01.2" }
      raise ManifestError, "workflow identity mismatch" unless workflow == expected_workflow

      workspace_real = File.realpath(workspace)
      stages = document.fetch("stages")
      stage_statuses = stages.values.map { |record| record["status"] }
      expected_manifest_status = if STAGES.all? { |stage| stages.dig(stage, "status") == "complete" }
        "complete"
      elsif stage_statuses.any? { |status| %w[blocked rejected failed timeout].include?(status) }
        "blocked"
      else
        "in_progress"
      end
      raise ManifestError, "manifest status does not match stage statuses" unless
        document["status"] == expected_manifest_status

      stages.each do |stage, record|
        raise ManifestError, "manifest stage key mismatch for #{stage.inspect}" unless record["stage"] == stage
        raise ManifestError, "unknown stage #{stage.inspect}" unless STAGES.include?(stage)
        raise ManifestError, "stage #{stage} contract digest mismatch" unless record["contract_sha256"] == CONTRACT_SHA256
        raise ManifestError, "stage #{stage} commit does not match manifest target" unless record["commit"] == document.dig("target", "commit")
        raise ManifestError, "stage #{stage} has unknown status" unless ALLOWED_STAGE_STATUSES.include?(record["status"])
        artifact = record["artifact"]
        next if artifact.nil?

        raise ManifestError, "stage #{stage} artifact path is not relative" unless relative_path?(artifact)
        absolute = File.expand_path(artifact, workspace)
        raise ManifestError, "stage #{stage} artifact escapes workspace" unless inside_directory?(absolute, workspace)
        raise ManifestError, "stage #{stage} artifact is missing: #{artifact}" unless File.file?(absolute)
        real_artifact = File.realpath(absolute)
        raise ManifestError, "stage #{stage} artifact escapes workspace" unless
          inside_directory?(real_artifact, workspace_real)
        actual = Digest::SHA256.file(absolute).hexdigest
        raise ManifestError, "stage #{stage} artifact digest mismatch" unless actual == record["output_sha256"]
      end

      stages.each do |stage, record|
        expected_evidence_sha = if stage == "inventory"
          nil
        elsif stage == "evidence"
          record["output_sha256"]
        else
          stages.dig("evidence", "output_sha256")
        end
        raise ManifestError, "stage #{stage} evidence digest mismatch" unless
          record["evidence_sha256"] == expected_evidence_sha

        HARD_PREREQUISITES.fetch(stage).each do |dependency|
          dependency_record = stages[dependency]
          acceptable = dependency == "approval" ? %w[complete pending_approval] : %w[complete]
          raise ManifestError, "stage #{stage} requires #{dependency} status #{acceptable.join('/')}" unless
            dependency_record && acceptable.include?(dependency_record["status"])
        end

        record.fetch("dependencies").each do |dependency, digest|
          dependency_record = stages[dependency]
          raise ManifestError, "stage #{stage} depends on missing stage #{dependency}" unless dependency_record
          raise ManifestError, "stage #{stage} dependency digest mismatch for #{dependency}" unless
            dependency_record["output_sha256"] == digest
        end
      end
      document
    end

    def read_manifest_file!(manifest_path)
      raise ManifestError, "manifest file does not exist" unless File.file?(manifest_path)

      raw = File.binread(manifest_path)
      document = begin
        JSON.parse(raw)
      rescue JSON::ParserError => error
        raise ManifestError, "manifest JSON is invalid: #{error.message}"
      end
      validate_manifest_document!(document, workspace: File.dirname(File.expand_path(manifest_path)))
    end

    # A tiny adapter for SpecificationMap's registry_status summary. Downstream
    # stages do not hold the reviewer key material; the approval artifact is the
    # authenticated record that was already verified at the approval stage.
    class ApprovalRegistryView
      def initialize(status)
        @status = status
      end

      def report
        { "status" => @status }
      end
    end

    class Runner
      attr_reader :root, :workspace, :manifest, :manifest_path, :timeout

      def initialize(root:, workspace:, timeout: 60, revision: nil, require_revision: false, repository: nil)
        raise InvalidInput, "timeout must be a positive integer" unless timeout.is_a?(Integer) && timeout.positive?

        @root = File.expand_path(root.to_s)
        raise InvalidInput, "repository checkout does not exist" unless File.exist?(@root)
        raise InvalidInput, "repository checkout must be a directory" unless File.directory?(@root)
        if File.lstat(@root).symlink?
          raise PolicyViolation, "repository root must not be a symlink"
        end
        physical_root = File.realpath(@root)
        @root = physical_root

        @workspace = Workflow.canonical_destination(workspace)
        if Workflow.inside_directory?(@workspace, @root)
          raise PolicyViolation, "--workspace must be outside the scanned checkout so the target remains read-only"
        end
        @manifest_path = File.join(@workspace, "manifest.json")
        @timeout = timeout
        @revision = revision
        @require_revision = require_revision
        @requested_repository = repository

        @current_target = target_state(@requested_repository)
        if File.file?(@manifest_path)
          @manifest = load_existing_manifest!
          verify_target_binding!
          @repository = @manifest.dig("target", "name")
        else
          @repository = @requested_repository || @current_target.fetch("name")
          @current_target = target_state(@repository)
          @manifest = new_manifest(@current_target)
        end
      end

      def load_existing_manifest!
        raw = File.binread(@manifest_path)
        document = JSON.parse(raw)
        Workflow.validate_manifest_document!(document, workspace: @workspace)
      rescue JSON::ParserError => error
        raise ManifestError, "manifest JSON is invalid: #{error.message}"
      end

      # ---- public stage entry points ------------------------------------

      def run_stage(stage, options = {})
        perform_stage(stage, options, resume: false)
      end

      def perform_stage(stage, options, resume:)
        raise InvalidInput, "unknown stage #{stage.inspect}" unless STAGES.include?(stage)
        ensure_prerequisites!(stage)
        started_at = Time.now.utc
        monotonic = Process.clock_gettime(Process::CLOCK_MONOTONIC)
        begin
          result = send("stage_#{stage.tr('-', '_')}", options)
          # A dirty path list can stay identical across edits. Retain the
          # prior artifacts only when the scanner sees the same content.
          if resume && stage == "inventory" && !options[:force] &&
             @manifest.dig("stages", stage, "status") == "complete" &&
             result.fetch(:output).fetch("input_manifest_sha256") == inventory_document.fetch("input_manifest_sha256")
            return 0
          end
        rescue PolicyViolation => error
          result = {
            status: "rejected",
            output: {
              "schema_version" => 1,
              "kind" => "rails_formal_workflow_stage_rejection",
              "stage" => stage,
              "status" => "rejected",
              "reason" => error.message,
              "commit" => @manifest.dig("target", "commit")
            },
            reason: error.message,
            exit_code: 3
          }
        rescue Timeout::Error
          result = {
            status: "timeout",
            output: {
              "schema_version" => 1,
              "kind" => "rails_formal_workflow_stage_timeout",
              "stage" => stage,
              "status" => "timeout",
              "reason" => "stage timed out after #{@timeout} second(s); no partial result accepted",
              "commit" => @manifest.dig("target", "commit")
            },
            reason: "timeout",
            exit_code: 124
          }
        end
        record_stage!(stage, result, started_at: started_at, monotonic: monotonic, options: options)
        result.fetch(:exit_code)
      end

      private :perform_stage

      def run_pipeline(through, options = {})
        target_index = STAGES.index(through)
        raise InvalidInput, "unknown stage #{through.inspect}" unless target_index

        exits = []
        STAGES.take(target_index + 1).each do |stage|
          if skip_in_pipeline?(stage, options)
            status = @manifest.fetch("stages").fetch(stage).fetch("status")
            exits << { "complete" => 0, "failed" => 1, "timeout" => 124 }.fetch(status, 3)
            break if %w[inventory evidence descriptive].include?(stage) && status != "complete"

            next
          end

          code = perform_stage(stage, options, resume: true)
          exits << code
          break if %w[inventory evidence descriptive].include?(stage) && code != 0
        end
        return 124 if exits.include?(124)
        return 3 if exits.include?(3)
        return 1 if exits.include?(1)
        return 2 if exits.include?(2)

        0
      end

      def summary
        {
          "schema_version" => 1,
          "kind" => "rails_formal_workflow_manifest_summary",
          "workspace" => @workspace,
          "manifest" => @manifest_path,
          "manifest_checksum" => @manifest["manifest_checksum"],
          "status" => @manifest["status"],
          "target" => @manifest["target"],
          "contract_sha256" => CONTRACT_SHA256,
          "timeout_seconds" => @timeout,
          "stages" => STAGES.to_h do |stage|
            record = @manifest.fetch("stages")[stage]
            [stage, record ? {
              "status" => record["status"],
              "reason" => record["reason"],
              "commit" => record["commit"],
              "contract_sha256" => record["contract_sha256"],
              "evidence_sha256" => record["evidence_sha256"],
              "output_sha256" => record["output_sha256"],
              "artifact" => record["artifact"]
            } : { "status" => "not_run" }]
          end
        }
      end

      private

      # ---- manifest management ------------------------------------------

      def target_state(repository)
        if @require_revision && (@revision.nil? || @revision.to_s.strip.empty?)
          raise InvalidInput, "--require-revision requires --revision SHA"
        end
        info = ReadOnlyInventory.repository_state(
          @root, repository: repository, revision: @revision
        )
        info.slice(
          "name", "git_repository", "commit", "commit_status", "dirty", "dirty_state",
          "dirty_entry_count", "dirty_entries"
        )
      rescue ReadOnlyInventory::InvalidInput => error
        raise InvalidInput, error.message
      end

      def new_manifest(target)
        now = Time.now.utc.iso8601
        {
          "schema_version" => 1,
          "kind" => KIND,
          "workflow" => {
            "name" => "rails_formal_workflow",
            "version" => VERSION,
            "issue" => "#198",
            "task" => "W-RF01.2"
          },
          "contract" => {
            "name" => STAGE_CONTRACT.fetch("name"),
            "version" => STAGE_CONTRACT.fetch("version"),
            "sha256" => CONTRACT_SHA256,
            "stages" => STAGES
          },
          "target" => target,
          "timeout_seconds" => @timeout,
          "created_at" => now,
          "updated_at" => now,
          "stages" => {},
          "status" => "in_progress",
          "manifest_checksum" => "0" * 64
        }
      end

      def verify_target_binding!
        stored = @manifest.fetch("target")
        current = target_state(stored["name"])
        keys = %w[name git_repository commit dirty_state dirty_entry_count dirty_entries]
        current_view = keys.to_h { |key| [key, current[key]] }
        stored_view = keys.to_h { |key| [key, stored[key]] }
        return if current_view == stored_view

        raise ManifestError, "target checkout changed since manifest was created (commit or dirty state mismatch)"
      end

      def save_manifest!
        stages = @manifest.fetch("stages")
        statuses = stages.values.map { |record| record.fetch("status") }
        @manifest["status"] = if STAGES.all? { |stage| stages[stage]&.fetch("status") == "complete" }
          "complete"
        elsif statuses.any? { |status| %w[blocked rejected failed timeout].include?(status) }
          "blocked"
        else
          "in_progress"
        end
        @manifest["timeout_seconds"] = @timeout
        @manifest["updated_at"] = Time.now.utc.iso8601
        unsigned = @manifest.reject { |key, _| key == "manifest_checksum" }
        @manifest["manifest_checksum"] = StableDigest.sha256(unsigned)
        FileUtils.mkdir_p(@workspace)
        Governance.write_json(@manifest_path, @manifest)
      end

      def dependents_of(stage)
        result = []
        frontier = [stage]
        until frontier.empty?
          current = frontier.shift
          STAGES.each do |candidate|
            next if candidate == stage || result.include?(candidate)
            next unless DEPENDENCIES.fetch(candidate).include?(current)

            result << candidate
            frontier << candidate
          end
        end
        result
      end

      def invalidate_dependents!(stage)
        dependents_of(stage).each do |dependent|
          record = @manifest.fetch("stages").delete(dependent)
          next unless record && record["artifact"]

          path = File.expand_path(record.fetch("artifact"), @workspace)
          File.delete(path) if File.file?(path)
        end
      end

      def dependency_hashes(stage)
        DEPENDENCIES.fetch(stage).each_with_object({}) do |dependency, memo|
          record = @manifest.fetch("stages")[dependency]
          memo[dependency] = record.fetch("output_sha256") if record
        end
      end

      def record_stage!(stage, result, started_at:, monotonic:, options:)
        invalidate_dependents!(stage)
        status = result.fetch(:status)
        raise InvalidInput, "internal invalid stage status #{status.inspect}" unless ALLOWED_STAGE_STATUSES.include?(status)

        output = result[:output]
        artifact = nil
        output_sha = nil
        if output
          artifact = "stages/#{stage}.json"
          absolute = File.join(@workspace, artifact)
          Governance.write_json(absolute, output)
          output_sha = Digest::SHA256.file(absolute).hexdigest
        end
        deps = dependency_hashes(stage)
        evidence_sha = if stage == "evidence"
          output_sha
        elsif stage == "inventory"
          nil
        else
          @manifest.fetch("stages").dig("evidence", "output_sha256")
        end
        finished_at = Time.now.utc
        duration_ms = ((Process.clock_gettime(Process::CLOCK_MONOTONIC) - monotonic) * 1000).round
        parameters = options.reject { |key, value| value.nil? || value == false || value == [] }
        input_sha = StableDigest.sha256(
          "stage" => stage,
          "commit" => @manifest.dig("target", "commit"),
          "dependencies" => deps,
          "parameters" => parameters,
          "timeout_seconds" => @timeout
        )
        record = {
          "stage" => stage,
          "status" => status,
          "commit" => @manifest.dig("target", "commit"),
          "contract_sha256" => CONTRACT_SHA256,
          "input_sha256" => input_sha,
          "evidence_sha256" => evidence_sha,
          "output_sha256" => output_sha,
          "artifact" => artifact,
          "dependencies" => deps,
          "started_at" => started_at.iso8601,
          "finished_at" => finished_at.iso8601,
          "duration_ms" => duration_ms,
          "reason" => result[:reason],
          "details" => result[:details] || {}
        }
        @manifest.fetch("stages")[stage] = record
        save_manifest!
      end

      def ensure_prerequisites!(stage)
        HARD_PREREQUISITES.fetch(stage).each do |dependency|
          record = @manifest.fetch("stages")[dependency]
          raise ManifestError, "stage #{stage} requires completed stage #{dependency}" unless record
          acceptable = if dependency == "approval"
            %w[complete pending_approval]
          else
            %w[complete]
          end
          raise ManifestError, "stage #{stage} requires #{dependency} status in #{acceptable.join('/')} (got #{record['status']})" unless
            acceptable.include?(record["status"])
        end
      end

      def skip_in_pipeline?(stage, options)
        record = @manifest.fetch("stages")[stage]
        return false unless record

        return false if stage == "inventory" && record["status"] == "complete"
        if stage == "approval" && options[:normative]
          return false
        end
        # Explicit input files may have changed in place since the last run.
        if stage == "spec-map" && %i[spec_model refinement verification_plan_registry quint].any? { |key| options[key] }
          return false
        end
        return false if stage == "verification-plan" && options[:property_registry]
        verify_resumed_verification_plan_inputs! if stage == "verification-plan"
        if stage == "execute" && (options[:allow_execution] || options[:execution_command] || options[:select])
          return false
        end
        if stage == "counterexample" && options[:counterexamples] && !options[:counterexamples].empty?
          return false
        end
        return false if options[:force]

        %w[complete pending_approval blocked failed timeout rejected].include?(record["status"])
      end

      def verify_resumed_verification_plan_inputs!
        plan = artifact("verification-plan")
        return unless plan["registry_source"] == "supplied_property_registry"

        registry_path = plan["registry_source_path"]
        unless registry_path.is_a?(String) && !registry_path.empty?
          raise InvalidInput, "verification-plan resume requires --property-registry because its source path was not recorded"
        end
        unless File.file?(registry_path)
          raise InvalidInput, "verification-plan property registry source is missing; rerun with --property-registry"
        end
        actual_registry_digest = Digest::SHA256.file(registry_path).hexdigest
        unless actual_registry_digest == plan["registry_sha256"]
          raise InvalidInput, "verification-plan property registry changed since it was planned; rerun with --property-registry"
        end

        registry_baseline_digest = plan.dig("registry", "risk_baseline_sha256")
        return unless registry_baseline_digest

        baseline_path = plan["risk_baseline_source_path"]
        unless baseline_path.is_a?(String) && !baseline_path.empty?
          raise InvalidInput, "verification-plan resume requires --risk-baseline because its source path was not recorded"
        end
        unless File.file?(baseline_path)
          raise InvalidInput, "verification-plan risk baseline source is missing; rerun with --risk-baseline"
        end
        actual_baseline_digest = Digest::SHA256.file(baseline_path).hexdigest
        unless actual_baseline_digest == registry_baseline_digest &&
               actual_baseline_digest == plan["risk_baseline_sha256"]
          raise InvalidInput, "verification-plan risk baseline changed since it was planned; rerun with --risk-baseline and --risk-baseline-sha256"
        end
      end

      def artifact(stage)
        record = @manifest.fetch("stages")[stage]
        raise ManifestError, "stage #{stage} artifact is missing" unless record && record["artifact"]

        absolute = File.expand_path(record.fetch("artifact"), @workspace)
        JSON.parse(File.binread(absolute))
      rescue JSON::ParserError => error
        raise ManifestError, "stage #{stage} artifact JSON is invalid: #{error.message}"
      end

      def inventory_document
        RailsFormal::Validation.read_only_inventory!(artifact("inventory"))
      end

      def evidence_document
        RailsFormal::Validation.evidence!(artifact("evidence"))
      end

      # ---- stage handlers ------------------------------------------------

      def stage_inventory(_options)
        document = ReadOnlyInventory.scan(
          root: @root,
          repository: @repository,
          revision: @revision,
          require_revision: @require_revision,
          timeout: @timeout
        )
        RailsFormal::Validation.read_only_inventory!(document)
        {
          status: "complete",
          output: document,
          reason: nil,
          exit_code: 0,
          details: {
            "denominators" => document.dig("denominators", "display"),
            "repository_commit" => document.dig("repository", "commit")
          }
        }
      rescue ReadOnlyInventory::InvalidInput => error
        raise InvalidInput, error.message
      rescue ReadOnlyInventory::PolicyViolation => error
        raise PolicyViolation, "#{error.code}: #{error.message}"
      end

      def stage_evidence(_options)
        inventory = inventory_document
        source_entries = evidence_source_entries(inventory)
        paths = source_entries.map { |entry| entry.fetch("path") }
        evidence = Timeout.timeout(@timeout) do
          EvidenceExtractor.new(root: @root).extract(paths)
        end
        RailsFormal::Validation.evidence!(evidence)
        expected_sources = source_entries.to_h { |entry| [entry.fetch("path"), entry["sha256"]] }
        observed_sources = evidence.fetch("sources").to_h { |source| [source.fetch("path"), source["sha256"]] }
        raise InvalidInput, "evidence source digest does not match inventory" unless observed_sources == expected_sources

        inventory_commit = inventory.dig("repository", "commit")
        if inventory.dig("repository", "git_repository") == true && evidence.dig("repository", "commit") != inventory_commit
          raise InvalidInput, "evidence commit does not match inventory commit"
        end
        {
          status: "complete",
          output: evidence,
          reason: nil,
          exit_code: 0,
          details: {
            "selected_source_count" => paths.length,
            "evidence_count" => evidence.fetch("evidence").length,
            "coverage_status" => evidence.fetch("coverage").group_by { |row| row.fetch("status") }
                                             .transform_values(&:length)
          }
        }
      end

      def stage_descriptive(_options)
        evidence = evidence_document
        inventory = inventory_document
        candidates = Governance.candidates(evidence)
        candidate_statuses = candidates.map do |candidate|
          {
            "id" => candidate.fetch("id"),
            "status" => "descriptive_unapproved",
            "approved" => false,
            "proved" => false
          }
        end
        unknowns = collect_unknowns(inventory, evidence)
        output = {
          "schema_version" => 1,
          "kind" => "rails_formal_workflow_descriptive_specs",
          "status" => "pending_approval",
          "commit" => @manifest.dig("target", "commit"),
          "evidence_sha256" => @manifest.fetch("stages").dig("evidence", "output_sha256"),
          "candidate_count" => candidates.length,
          "unknown_count" => unknowns.length,
          "candidates" => candidates,
          "candidate_status" => candidate_statuses,
          "unapproved_candidate_ids" => candidates.map { |candidate| candidate.fetch("id") },
          "unknowns" => unknowns,
          "out_of_scope_summary" => {
            "count" => inventory.dig("denominators", "files", "out_of_scope"),
            "note" => "Out-of-scope paths are inventoried by W-RF01.1 and are not treated as analyzed or proved."
          },
          "proved_specifications" => [],
          "safety" => {
            "external_llm_calls" => 0,
            "target_ruby_executed" => false,
            "target_process_executions" => 0
          },
          "limitations" => [
            "Descriptive candidates are implementation-derived observations, not approved normative requirements.",
            "No candidate is proved or marked approved by this stage.",
            "Unknown, dynamic, unparsed, and unsupported items remain listed instead of being dropped."
          ]
        }
        {
          status: "complete",
          output: output,
          reason: nil,
          exit_code: 0,
          details: { "candidate_count" => candidates.length, "unknown_count" => unknowns.length }
        }
      end

      def stage_approval(options)
        descriptive = artifact("descriptive")
        evidence_document
        candidates = descriptive.fetch("candidates")
        unknowns = descriptive.fetch("unknowns")
        descriptive_sha = @manifest.fetch("stages").dig("descriptive", "output_sha256")
        normative_path = options[:normative]

        if normative_path.nil? || normative_path.to_s.strip.empty?
          candidate_rows = candidates.map do |candidate|
            {
              "id" => candidate.fetch("id"),
              "descriptive_status" => "descriptive_unapproved",
              "normative_status" => "pending_approval",
              "normative_ids" => [],
              "approved" => false,
              "proved" => false
            }
          end
          output = {
            "schema_version" => 1,
            "kind" => "rails_formal_workflow_approval_state",
            "status" => "pending_approval",
            "commit" => @manifest.dig("target", "commit"),
            "evidence_sha256" => @manifest.fetch("stages").dig("evidence", "output_sha256"),
            "descriptive_sha256" => descriptive_sha,
            "normative_input_sha256" => nil,
            "approved_normative_ids" => [],
            "rejected_normative_ids" => [],
            "approved_normative" => [],
            "candidates" => candidate_rows,
            "pending_candidate_ids" => candidates.map { |candidate| candidate.fetch("id") },
            "unresolved_unknowns" => unknowns,
            "problems" => ["normative specification input was not supplied; signed human approval is pending"],
            "proved_specifications" => [],
            "note" => "Unapproved descriptive candidates remain unapproved and are never treated as proved specifications."
          }
          return {
            status: "pending_approval",
            output: output,
            reason: "normative approval pending",
            exit_code: 3,
            details: { "pending_candidate_count" => candidates.length }
          }
        end

        normative_path = File.expand_path(normative_path.to_s)
        raise InvalidInput, "normative input file does not exist" unless File.file?(normative_path)

        normative_document = parse_json_file(normative_path, "normative input")
        normative_document = { "normative" => normative_document } if normative_document.is_a?(Array)
        begin
          RailsFormal::Validation.workflow_normative_input!(normative_document)
        rescue ArgumentError => error
          raise InvalidInput, error.message
        end
        normative_entries = normative_document.fetch("normative")
        domains = if options[:domains_file]
          parse_json_file(File.expand_path(options[:domains_file].to_s), "domains input")
        else
          normative_document["domains"] || {}
        end
        reviewer_keys = if options[:reviewer_keys]
          path = File.expand_path(options[:reviewer_keys].to_s)
          raise InvalidInput, "reviewer keys file does not exist" unless File.file?(path)

          parse_json_file(path, "reviewer keys")
        else
          {}
        end
        unless reviewer_keys.is_a?(Hash)
          raise InvalidInput, "reviewer keys must be a JSON object"
        end
        trusted = Array(options[:trusted_reviewers]).flat_map { |value| value.to_s.split(",") }.map(&:strip).reject(&:empty?)
        revoked = Array(options[:revoked_approvals]).map(&:to_s)
        now = parse_time_option(options[:now])
        previous = if options[:previous_normative]
          path = File.expand_path(options[:previous_normative].to_s)
          raise InvalidInput, "previous normative file does not exist" unless File.file?(path)

          parsed_previous = parse_json_file(path, "previous normative input")
          parsed_previous.is_a?(Hash) ? (parsed_previous["normative"] || Array(parsed_previous)) : Array(parsed_previous)
        else
          normative_document["previous_normative"] || []
        end
        smt = options.fetch(:smt, false)

        registry = SpecViews::SpecificationRegistry.new(
          descriptive: [], normative: normative_entries, domains: domains,
          previous_normative: previous, smt: smt, reviewer_keys: reviewer_keys,
          trusted_reviewers: trusted, revoked_approval_ids: revoked, now: now
        )
        report = registry.report
        problems = Array(report["problems"])
        approval_checks = Array(report["approval_checks"])
        problems_by_id = problems.group_by do |problem|
          problem.to_s[/\A(?:error: )?([^:]+):/, 1]
        end
        valid_entries = normative_entries.select do |entry|
          id = entry["id"].to_s
          check = approval_checks.find { |item| item["id"] == id }
          check && check["valid"] == true && Array(problems_by_id[id]).empty?
        end
        valid_ids = valid_entries.map { |entry| entry.fetch("id") }
        rejected_ids = normative_entries.map { |entry| entry.fetch("id") } - valid_ids
        covered_by = Hash.new { |hash, key| hash[key] = [] }
        valid_entries.each do |entry|
          ids = Array(entry["descriptive_candidate_ids"]).map(&:to_s)
          ids << entry["id"].to_s
          ids.uniq.each { |candidate_id| covered_by[candidate_id] << entry.fetch("id") }
        end
        candidate_rows = candidates.map do |candidate|
          id = candidate.fetch("id")
          covering = covered_by[id]
          invalid_cover = normative_entries.any? do |entry|
            !valid_ids.include?(entry["id"]) &&
              (entry["id"].to_s == id || Array(entry["descriptive_candidate_ids"]).map(&:to_s).include?(id))
          end
          normative_status = if covering.any?
            "approved"
          elsif invalid_cover
            "rejected"
          else
            "pending_approval"
          end
          {
            "id" => id,
            "descriptive_status" => "descriptive_unapproved",
            "normative_status" => normative_status,
            "normative_ids" => covering,
            "approved" => covering.any?,
            "proved" => false
          }
        end
        all_covered = candidate_rows.all? { |row| row["approved"] }
        status = if valid_entries.any? && valid_ids.length == normative_entries.length &&
                    all_covered && report["status"] == "approved"
          "approved"
        elsif valid_entries.any?
          "pending_approval"
        else
          "rejected"
        end
        output = {
          "schema_version" => 1,
          "kind" => "rails_formal_workflow_approval_state",
          "status" => status,
          "commit" => @manifest.dig("target", "commit"),
          "evidence_sha256" => @manifest.fetch("stages").dig("evidence", "output_sha256"),
          "descriptive_sha256" => descriptive_sha,
          "normative_input_sha256" => Digest::SHA256.file(normative_path).hexdigest,
          "registry_status" => report["status"],
          "approved_normative_ids" => valid_ids,
          "rejected_normative_ids" => rejected_ids,
          "approved_normative" => valid_entries,
          "candidates" => candidate_rows,
          "pending_candidate_ids" => candidate_rows.reject { |row| row["approved"] }.map { |row| row["id"] },
          "unresolved_unknowns" => unknowns,
          "problems" => problems,
          "approval_checks" => approval_checks,
          "proved_specifications" => [],
          "note" => "Approved normative requirements are human-approved requirements, not formal proofs. " \
                    "Unapproved descriptive candidates remain unapproved and are never treated as proved specifications."
        }
        reason = status == "approved" ? nil : "normative approval or coverage is incomplete"
        {
          status: status == "approved" ? "complete" : (status == "rejected" ? "rejected" : "pending_approval"),
          output: output,
          reason: reason,
          exit_code: status == "approved" ? 0 : 3,
          details: {
            "approved_normative_count" => valid_ids.length,
            "pending_candidate_count" => output["pending_candidate_ids"].length
          }
        }
      rescue JSON::ParserError => error
        raise InvalidInput, "invalid JSON input: #{error.message}"
      end

      def stage_spec_map(options)
        inventory_document
        evidence_document
        descriptive = artifact("descriptive")
        approval = artifact("approval")
        model_path = options[:spec_model] || File.join(ENGINE_ROOT, "rails_formal/assurance/spec_model.json")
        refinement_path = options[:refinement] || File.join(ENGINE_ROOT, "rails_example/formal/refinement.json")
        plan_path = options[:verification_plan_registry] ||
                    File.join(ENGINE_ROOT, "rails_formal/assurance/verification_plan.json")
        quint_path = options[:quint]
        [model_path, refinement_path, plan_path].each do |path|
          raise InvalidInput, "spec-map input file does not exist: #{path}" unless File.file?(path)
        end
        model = parse_json_file(model_path, "spec model")
        refinement = parse_json_file(refinement_path, "refinement")
        plan_registry = parse_json_file(plan_path, "verification plan registry")
        plan = RailsFormal::VerificationPortfolio.verification_plan(plan_registry, root: ENGINE_ROOT)
        quint = if quint_path
          raise InvalidInput, "quint model file does not exist: #{quint_path}" unless File.file?(quint_path)

          SpecViews::QuintModel.parse(File.binread(quint_path).force_encoding("UTF-8"), path: quint_path)
        end
        registry_view = ApprovalRegistryView.new(approval["status"] == "approved" ? "approved" : "needs_review")
        map = SpecViews::SpecificationMap.new(
          model: model, refinement: refinement, plan: plan,
          proof_bindings: refinement.fetch("proof_bindings", {}),
          quint: quint, root: ENGINE_ROOT, registry: registry_view
        ).to_h
        approved_ids = Array(approval["approved_normative_ids"])
        output = {
          "schema_version" => 1,
          "kind" => "rails_formal_workflow_spec_map",
          "status" => "complete",
          "commit" => @manifest.dig("target", "commit"),
          "evidence_sha256" => @manifest.fetch("stages").dig("evidence", "output_sha256"),
          "approval_status" => approval["status"],
          "approved_normative_ids" => approved_ids,
          "unapproved_candidate_ids" => Array(descriptive["unapproved_candidate_ids"]) - approved_ids,
          "proved_specifications" => [],
          "reference_model" => {
            "model_path" => portable_path(model_path),
            "model_sha256" => Digest::SHA256.file(model_path).hexdigest,
            "refinement_path" => portable_path(refinement_path),
            "refinement_sha256" => Digest::SHA256.file(refinement_path).hexdigest,
            "plan_registry_path" => portable_path(plan_path),
            "plan_registry_sha256" => Digest::SHA256.file(plan_path).hexdigest,
            "quint_path" => quint_path ? portable_path(quint_path) : nil,
            "quint_sha256" => quint_path ? Digest::SHA256.file(quint_path).hexdigest : nil
          },
          "map" => map,
          "workflow_binding" => {
            "inventory_sha256" => @manifest.fetch("stages").dig("inventory", "output_sha256"),
            "evidence_sha256" => @manifest.fetch("stages").dig("evidence", "output_sha256"),
            "descriptive_sha256" => @manifest.fetch("stages").dig("descriptive", "output_sha256"),
            "approval_sha256" => @manifest.fetch("stages").dig("approval", "output_sha256")
          },
          "note" => "This map is the reused reference model view bound to the workflow artifacts. " \
                    "It does not prove the scanned implementation. Unapproved candidates remain unverified."
        }
        {
          status: "complete",
          output: output,
          reason: approval["status"] == "approved" ? nil : "specification map includes pending approval items",
          exit_code: 0,
          details: {
            "approval_status" => approval["status"],
            "unverified_requirement_count" => map.dig("verification", "unverified_requirements")&.length
          }
        }
      end

      def stage_verification_plan(options)
        descriptive = artifact("descriptive")
        approval = artifact("approval")
        properties = workflow_properties(descriptive, approval)
        if options[:property_registry]
          path = File.expand_path(options[:property_registry].to_s)
          raise InvalidInput, "property registry file does not exist" unless File.file?(path)

          registry_hash = nil
          registry = parse_json_file(path, "property registry") { |bytes| registry_hash = Digest::SHA256.hexdigest(bytes) }
          registry_source = "supplied_property_registry"
        else
          registry = {
            "require_all_risk_dimensions" => true,
            "schema_version" => 1,
            "kind" => "rails_formal_property_registry",
            "properties" => properties,
            "source" => "rails_formal_workflow_generated_from_descriptive_and_approved_inputs"
          }
          registry_source = "generated_from_workflow_artifacts"
          registry_hash = StableDigest.sha256(registry)
        end

        if Array(registry["properties"]).empty?
          output = {
            "schema_version" => 1,
            "kind" => "rails_formal_workflow_verification_plan",
            "status" => "blocked",
            "reason" => "no_property_candidates",
            "commit" => @manifest.dig("target", "commit"),
            "evidence_sha256" => @manifest.fetch("stages").dig("evidence", "output_sha256"),
            "approval_status" => approval["status"],
            "registry_sha256" => registry_hash,
            "plan" => nil,
            "proved_specifications" => [],
            "note" => "An empty property set is blocked, not passed."
          }
          return {
            status: "blocked",
            output: output,
            reason: "no_property_candidates",
            exit_code: 3
          }
        end

        # Preserve the supplied bytes and digest for audit. The workflow owns
        # the coverage requirement, even for registries that omit or disable it.
        if options[:property_registry]
          check_risk_baseline_scope!(registry, options[:risk_baseline])
          VerificationPortfolio.declare_verification_plan(registry)
          if registry["plan_input"] == "extracted_test_expectations"
            check_expectation_risk_registry!(registry, descriptive, properties,
                                             risk_baseline: options[:risk_baseline])
          elsif registry.key?("plan_input")
            raise InvalidInput, "unsupported property registry plan input"
          else
            check_workflow_risks!(registry, properties)
          end
        end
        plan = VerificationPortfolio.verification_plan(registry.merge("require_all_risk_dimensions" => true),
                                                       root: ENGINE_ROOT)
        output = {
          "schema_version" => 1,
          "kind" => "rails_formal_workflow_verification_plan",
          "status" => "complete",
          "commit" => @manifest.dig("target", "commit"),
          "evidence_sha256" => @manifest.fetch("stages").dig("evidence", "output_sha256"),
          "approval_status" => approval["status"],
          "approved_normative_ids" => Array(approval["approved_normative_ids"]),
          "unapproved_candidate_ids" => Array(approval["pending_candidate_ids"]),
          "registry_source" => registry_source,
          "registry_source_path" => options[:property_registry] ? path : nil,
          "registry_sha256" => registry_hash,
          "risk_baseline_source_path" => options.dig(:risk_baseline, :path) &&
                                          File.expand_path(options.dig(:risk_baseline, :path)),
          "risk_baseline_sha256" => options.dig(:risk_baseline, :digest),
          "registry" => registry,
          "plan" => plan,
          "proved_specifications" => [],
          "note" => "A verification plan declares required methods and gaps only. " \
                    "It never marks an unapproved candidate or an unexecuted method as passed or proved."
        }
        {
          status: "complete",
          output: output,
          reason: nil,
          exit_code: 0,
          details: {
            "plan_status" => plan["status"],
            "property_count" => plan.dig("properties")&.length,
            "gap_count" => plan.dig("gaps")&.length
          }
        }
      rescue VerificationPortfolio::InvalidPlan, VerificationPortfolio::InvalidContract => error
        raise InvalidInput, error.message
      end

      def stage_execute(options)
        approval = artifact("approval")
        plan_document = artifact("verification-plan")
        evidence_sha = @manifest.fetch("stages").dig("evidence", "output_sha256")

        unless approval["status"] == "approved"
          return execute_blocked(
            "normative_approval_#{approval['status']}",
            approval: approval, plan_document: plan_document, evidence_sha: evidence_sha
          )
        end
        unless options[:allow_execution] == true
          return execute_blocked(
            "explicit_execution_allow_required",
            approval: approval, plan_document: plan_document, evidence_sha: evidence_sha
          )
        end

        properties = Array(plan_document.dig("plan", "properties"))
        property_ids = properties.map { |property| property.fetch("id") }
        selected = Array(options[:select]).map(&:to_s).reject(&:empty?)
        selected = property_ids if selected.empty?
        raise InvalidInput, "no selected properties are available for execution" if selected.empty?

        unknown = selected - property_ids
        raise InvalidInput, "selected properties are not in the verification plan: #{unknown.join(', ')}" unless unknown.empty?

        command = options[:execution_command]
        unless command.is_a?(Array) && !command.empty? && command.all? { |part| part.is_a?(String) && !part.empty? }
          raise InvalidInput, "--execution-command with --allow-execution must be a non-empty JSON argv array of strings"
        end

        run_id = "execute-#{Time.now.utc.strftime('%Y%m%d%H%M%S')}-#{$$}"
        run_dir = File.join(@workspace, "runs", run_id)
        isolated = File.join(run_dir, "checkout")
        FileUtils.mkdir_p(isolated)
        copy_checkout!(@root, isolated)
        FileUtils.mkdir_p(File.join(isolated, "db"))

        stdout_path = File.join(run_dir, "stdout.log")
        stderr_path = File.join(run_dir, "stderr.log")
        env = isolated_environment(run_dir, isolated)
        timed_out = false
        exit_status = nil
        spawn_error = nil
        begin
          pid = Process.spawn(env, *command, chdir: isolated, in: File::NULL, out: stdout_path, err: stderr_path)
        rescue SystemCallError => error
          raise InvalidInput, "execution command could not be started: #{error.class}: #{error.message}"
        end
        deadline = Process.clock_gettime(Process::CLOCK_MONOTONIC) + @timeout
        loop do
          waited = Process.waitpid2(pid, Process::WNOHANG)
          if waited
            exit_status = waited[1]
            break
          end
          if Process.clock_gettime(Process::CLOCK_MONOTONIC) >= deadline
            timed_out = true
            begin
              Process.kill("KILL", pid)
            rescue SystemCallError
              nil
            end
            begin
              Process.waitpid2(pid)
            rescue SystemCallError
              nil
            end
            break
          end
          sleep 0.05
        end

        stdout = File.file?(stdout_path) ? File.binread(stdout_path) : ""
        stderr = File.file?(stderr_path) ? File.binread(stderr_path) : ""
        after_target = target_state(@repository)
        target_mutated = after_target["commit"] != @manifest.dig("target", "commit") ||
                         after_target["dirty_entries"] != @manifest.dig("target", "dirty_entries")
        process_status = if timed_out
          "timeout"
        elsif spawn_error
          "failed"
        elsif exit_status&.success?
          "passed"
        else
          "failed"
        end
        property_results, result_protocol_error = parse_execution_results(stdout, selected)
        status = if process_status == "timeout"
          "timeout"
        elsif process_status != "passed"
          "failed"
        elsif result_protocol_error
          "unknown"
        else
          aggregate_execution_results(property_results)
        end
        stage_status = if timed_out
          "timeout"
        elsif process_status == "passed" && (result_protocol_error || status == "unknown")
          "blocked"
        elsif status == "passed" && !target_mutated
          "complete"
        else
          "failed"
        end
        if target_mutated
          status = "failed"
          stage_status = "failed"
        end
        output = {
          "schema_version" => 1,
          "kind" => "rails_formal_workflow_isolated_execution",
          "status" => status,
          "reason" => if timed_out
            "execution_timeout"
          elsif result_protocol_error
            "property_result_protocol_#{result_protocol_error}"
          elsif status == "unknown"
            "property_result_unknown"
          elsif target_mutated
            "original_checkout_modified"
          elsif stage_status != "complete"
            "execution_failed"
          else
            nil
          end,
          "commit" => @manifest.dig("target", "commit"),
          "evidence_sha256" => evidence_sha,
          "approval_status" => approval["status"],
          "approval_sha256" => @manifest.fetch("stages").dig("approval", "output_sha256"),
          "plan_sha256" => @manifest.fetch("stages").dig("verification-plan", "output_sha256"),
          "selected_property_ids" => selected,
          "command" => command,
          "explicit_execution_allow" => true,
          "isolation" => {
            "mode" => "temporary_checkout_copy",
            "isolated_copy" => true,
            "target_checkout_read_only" => true,
            "original_checkout_modified" => target_mutated,
            "database" => "sqlite_file_in_isolated_copy",
            "network" => "environment_deny_only",
            "network_denial_mechanism" => "DISABLE_NETWORK=1 and loopback proxy environment; no OS firewall",
            "inherited_secret_environment" => false,
            "run_logs" => "workspace-local private run directory"
          },
          "exit_status" => timed_out ? 124 : exit_status&.exitstatus,
          "property_result_protocol" => result_protocol_error ? "invalid_or_missing" : "valid",
          "timed_out" => timed_out,
          "timeout_seconds" => @timeout,
          "stdout_sha256" => Digest::SHA256.hexdigest(stdout),
          "stderr_sha256" => Digest::SHA256.hexdigest(stderr),
          "stdout_bytes" => stdout.bytesize,
          "stderr_bytes" => stderr.bytesize,
          "logs" => {
            "stdout" => relative_to_workspace(stdout_path),
            "stderr" => relative_to_workspace(stderr_path)
          },
          "results" => property_results.map do |result|
            result.merge("execution_status" => result.fetch("status"),
                         "specification_status" => "approved_normative", "proved" => false)
          end,
          "proved_specifications" => [],
          "note" => "An execution result is an observation, not a formal proof. " \
                    "Exit 0 never promotes a candidate to a proved specification."
        }
        exit_code = if timed_out
          124
        elsif stage_status == "complete"
          0
        else
          1
        end
        {
          status: stage_status,
          output: output,
          reason: output["reason"],
          exit_code: exit_code,
          details: {
            "execution_status" => status,
            "selected_property_count" => selected.length,
            "exit_status" => output["exit_status"]
          }
        }
      end

      def parse_execution_results(stdout, selected)
        document = JSON.parse(stdout)
        unless document.is_a?(Hash) && document["schema_version"] == 1 &&
               document["kind"] == "rails_formal_property_results" && document["results"].is_a?(Array)
          return [[], "schema"]
        end

        rows = document.fetch("results")
        ids = rows.map { |row| row.is_a?(Hash) ? row["property_id"] : nil }
        return [[], "property_ids"] unless ids.all? { |id| id.is_a?(String) && !id.empty? } &&
                                             ids.sort == selected.sort && ids.uniq == ids
        return [[], "status"] unless rows.all? do |row|
          row.is_a?(Hash) && %w[passed failed unknown].include?(row["status"])
        end

        [rows.map { |row| { "property_id" => row.fetch("property_id"), "status" => row.fetch("status") } }, nil]
      rescue JSON::ParserError
        [[], "json"]
      end

      def aggregate_execution_results(results)
        return "unknown" if results.empty? || results.any? { |result| result.fetch("status") == "unknown" }
        return "failed" if results.any? { |result| result.fetch("status") == "failed" }

        "passed"
      end

      def stage_counterexample(options)
        paths = Array(options[:counterexamples]).map(&:to_s).reject(&:empty?)
        entries = paths.map do |value|
          path = File.expand_path(value)
          raise InvalidInput, "counterexample file does not exist: #{value}" unless File.file?(path)

          document = begin
            JSON.parse(File.binread(path))
          rescue JSON::ParserError => error
            raise InvalidInput, "counterexample JSON is invalid: #{error.message}"
          end
          begin
            RailsFormal::Validation.counterexample!(document)
          rescue ArgumentError => error
            raise InvalidInput, "counterexample schema validation failed: #{error.message}"
          end
          {
            "id" => document.fetch("id"),
            "property" => document.fetch("property"),
            "classification" => document.fetch("classification"),
            "trace_sha256" => document.fetch("trace_sha256"),
            "minimization_status" => document.dig("minimization", "status"),
            "replay_status" => document.dig("replay", "status"),
            "lifecycle_status" => "open",
            "source_sha256" => Digest::SHA256.file(path).hexdigest,
            "document" => document
          }
        end
        output = {
          "schema_version" => 1,
          "kind" => "rails_formal_workflow_counterexamples",
          "status" => entries.empty? ? "none_recorded" : "open_counterexamples",
          "commit" => @manifest.dig("target", "commit"),
          "evidence_sha256" => @manifest.fetch("stages").dig("evidence", "output_sha256"),
          "counterexample_count" => entries.length,
          "counterexamples" => entries,
          "proved_specifications" => [],
          "note" => "Counterexamples remain open observations; they are never treated as proofs."
        }
        {
          status: "complete",
          output: output,
          reason: entries.empty? ? "no counterexample artifact supplied" : nil,
          exit_code: 0,
          details: { "counterexample_count" => entries.length }
        }
      end

      def stage_report(_options)
        inventory = @manifest.fetch("stages")["inventory"] ? inventory_document : nil
        evidence = @manifest.fetch("stages")["evidence"] ? evidence_document : nil
        descriptive = @manifest.fetch("stages")["descriptive"] ? artifact("descriptive") : nil
        approval = @manifest.fetch("stages")["approval"] ? artifact("approval") : nil
        map = @manifest.fetch("stages")["spec-map"] ? artifact("spec-map") : nil
        plan = @manifest.fetch("stages")["verification-plan"] ? artifact("verification-plan") : nil
        execution = @manifest.fetch("stages")["execute"] ? artifact("execute") : nil
        counterexamples = @manifest.fetch("stages")["counterexample"] ? artifact("counterexample") : nil

        stage_status = STAGES.reject { |stage| stage == "report" }.to_h do |stage|
          [stage, @manifest.fetch("stages")[stage] ? @manifest.fetch("stages")[stage]["status"] : "not_run"]
        end
        approved_ids = approval ? Array(approval["approved_normative_ids"]) : []
        unapproved_ids = descriptive ? Array(descriptive["unapproved_candidate_ids"]) - approved_ids : []
        blocked_statuses = %w[blocked rejected failed timeout]
        gate_status = if approval && approval["status"] == "pending_approval"
          "pending_approval"
        elsif stage_status.values.any? { |status| blocked_statuses.include?(status) }
          "blocked"
        elsif approval && approval["status"] == "approved"
          "approved_unproved"
        elsif approval
          "pending_approval"
        else
          "not_started"
        end
        review_status = if stage_status["execute"] == "not_run"
          "planned_unexecuted"
        elsif execution && execution["status"] == "passed"
          "executed_unproved"
        elsif execution
          "execution_#{execution['status']}"
        else
          "not_run"
        end
        report_status = if gate_status == "blocked"
          "blocked"
        elsif gate_status == "pending_approval"
          "pending_approval"
        elsif stage_status.values.include?("not_run")
          "incomplete"
        else
          review_status
        end
        artifacts = STAGES.reject { |stage| stage == "report" }.to_h do |stage|
          record = @manifest.fetch("stages")[stage]
          [stage, record ? {
            "status" => record["status"],
            "path" => record["artifact"],
            "sha256" => record["output_sha256"],
            "commit" => record["commit"],
            "contract_sha256" => record["contract_sha256"],
            "evidence_sha256" => record["evidence_sha256"]
          } : { "status" => "not_run" }]
        end
        output = {
          "schema_version" => 1,
          "kind" => "rails_formal_workflow_report",
          "status" => report_status,
          "gate_status" => gate_status,
          "proof_status" => "not_proved",
          "commit" => @manifest.dig("target", "commit"),
          "contract_sha256" => CONTRACT_SHA256,
          "evidence_sha256" => @manifest.fetch("stages").dig("evidence", "output_sha256"),
          "inventory" => inventory ? {
            "denominators" => inventory["denominators"],
            "safety" => inventory["safety"]
          } : nil,
          "evidence_summary" => evidence ? {
            "extraction_summary" => evidence["extraction_summary"],
            "evidence_count" => evidence.fetch("evidence").length
          } : nil,
          "descriptive" => descriptive ? {
            "candidate_count" => descriptive["candidate_count"],
            "unknown_count" => descriptive["unknown_count"],
            "unapproved_candidate_ids" => descriptive["unapproved_candidate_ids"],
            "unknowns" => descriptive["unknowns"],
            "out_of_scope_summary" => descriptive["out_of_scope_summary"]
          } : nil,
          "approval" => approval ? {
            "status" => approval["status"],
            "approved_normative_ids" => approved_ids,
            "pending_candidate_ids" => approval["pending_candidate_ids"],
            "unresolved_unknowns" => approval["unresolved_unknowns"],
            "problems" => approval["problems"]
          } : nil,
          "spec_map" => map ? {
            "approval_status" => map["approval_status"],
            "approved_normative_ids" => map["approved_normative_ids"],
            "unapproved_candidate_ids" => map["unapproved_candidate_ids"],
            "unverified_requirements" => map.dig("map", "verification", "unverified_requirements"),
            "reference_model" => map["reference_model"]
          } : nil,
          "verification_plan" => plan ? {
            "status" => plan["status"],
            "approval_status" => plan["approval_status"],
            "plan_status" => plan.dig("plan", "status"),
            "gaps" => plan.dig("plan", "gaps"),
            "property_count" => plan.dig("plan", "properties")&.length
          } : nil,
          "execution" => execution ? {
            "status" => execution["status"],
            "reason" => execution["reason"],
            "selected_property_ids" => execution["selected_property_ids"],
            "exit_status" => execution["exit_status"],
            "isolation" => execution["isolation"],
            "results" => execution["results"]
          } : { "status" => "not_run" },
          "counterexamples" => counterexamples ? {
            "status" => counterexamples["status"],
            "counterexample_count" => counterexamples["counterexample_count"],
            "ids" => Array(counterexamples["counterexamples"]).map { |entry| entry["id"] }
          } : { "status" => "not_run" },
          "provenance" => {
            "approved_normative_ids" => approved_ids,
            "unapproved_candidate_ids" => unapproved_ids,
            "proved_specifications" => [],
            "rule" => "No unapproved candidate or execution observation is promoted to a proved specification."
          },
          "artifacts" => artifacts,
          "next_actions" => next_actions(approval, stage_status),
          "limitations" => [
            "This workflow integrates existing stages; it does not add a Lean proof stage and never claims proved specifications.",
            "Static inventory and evidence extraction cover only declared paths and supported constructs.",
            "Execution in W-RF01.2 uses a temporary checkout copy and environment-level network denial, not an OS firewall.",
            "Unapproved, unparseable, dynamic, unsupported, and out-of-scope items remain explicitly listed."
          ]
        }
        {
          status: "complete",
          output: output,
          reason: nil,
          exit_code: 0,
          details: { "report_status" => report_status, "gate_status" => gate_status }
        }
      end

      # ---- helpers -------------------------------------------------------

      def execute_blocked(reason, approval:, plan_document:, evidence_sha:)
        output = {
          "schema_version" => 1,
          "kind" => "rails_formal_workflow_isolated_execution",
          "status" => "blocked",
          "reason" => reason,
          "commit" => @manifest.dig("target", "commit"),
          "evidence_sha256" => evidence_sha,
          "approval_status" => approval["status"],
          "approval_sha256" => @manifest.fetch("stages").dig("approval", "output_sha256"),
          "plan_sha256" => @manifest.fetch("stages").dig("verification-plan", "output_sha256"),
          "selected_property_ids" => [],
          "command" => nil,
          "explicit_execution_allow" => false,
          "proved_specifications" => [],
          "results" => [],
          "note" => "Execution was not started. No target code was executed and no specification was proved."
        }
        {
          status: "blocked",
          output: output,
          reason: reason,
          exit_code: 3,
          details: { "approval_status" => approval["status"], "reason" => reason }
        }
      end

      def copy_checkout!(source, destination)
        Dir.children(source).sort.each do |name|
          next if name == ".git"

          FileUtils.cp_r(File.join(source, name), File.join(destination, name))
        end
      end

      def isolated_environment(run_dir, isolated)
        env = {}
        %w[PATH Path SystemRoot SYSTEMROOT ComSpec COMSPEC PATHEXT TEMP TMP LANG LC_ALL].each do |key|
          env[key] = ENV[key] if ENV[key]
        end
        # Keep HOME isolated to the temporary run directory so local credentials
        # or global gem configuration from the operator account are not exposed.
        env["HOME"] = run_dir
        env["USERPROFILE"] = run_dir if Gem.win_platform?
        database = File.join(isolated, "db", "workflow_test.sqlite3").tr("\\", "/")
        env.merge!(
          "RAILS_ENV" => "test",
          "RACK_ENV" => "test",
          "NODE_ENV" => "test",
          "DISABLE_NETWORK" => "1",
          "NETWORK_ALLOWED" => "0",
          "HTTP_PROXY" => "http://127.0.0.1:9",
          "HTTPS_PROXY" => "http://127.0.0.1:9",
          "ALL_PROXY" => "http://127.0.0.1:9",
          "http_proxy" => "http://127.0.0.1:9",
          "https_proxy" => "http://127.0.0.1:9",
          "all_proxy" => "http://127.0.0.1:9",
          "NO_PROXY" => "",
          "no_proxy" => "",
          "DATABASE_URL" => "sqlite3:#{database}",
          "WORKFLOW_ISOLATION" => "temporary_checkout_copy"
        )
        env
      end

      def evidence_source_paths(inventory)
        evidence_source_entries(inventory).map { |entry| entry.fetch("path") }
      end

      def evidence_source_entries(inventory)
        categories = inventory.dig("inventory", "categories") || {}
        categories.values.flat_map { |entry| Array(entry["files"]) }
                  .uniq { |entry| entry.fetch("path") }
                  .sort_by { |entry| entry.fetch("path") }
      end

      def collect_unknowns(inventory, evidence)
        unknowns = []
        inventory.dig("inventory", "categories").each do |category, entry|
          Array(entry["files"]).each do |file|
            next unless %w[unparsed dynamic].include?(file["status"])

            unknowns << {
              "id" => "inventory:file:#{file['path']}",
              "kind" => "inventory_file_#{file['status']}",
              "category" => category,
              "path" => file["path"],
              "status" => file["status"],
              "reason" => file["reason"] || "dynamic construct detected"
            }
          end
          Array(entry["declarations"]).each do |declaration|
            next unless %w[unparsed dynamic].include?(declaration["status"])

            unknowns << {
              "id" => "inventory:declaration:#{declaration['path']}:#{declaration['line']}",
              "kind" => "inventory_declaration_#{declaration['status']}",
              "category" => category,
              "path" => declaration["path"],
              "line" => declaration["line"],
              "status" => declaration["status"],
              "reason" => declaration["reason"] || "dynamic declaration"
            }
          end
        end
        Array(inventory.dig("inventory", "out_of_scope")).each do |file|
          unknowns << {
            "id" => "inventory:out_of_scope:#{file['path']}",
            "kind" => "inventory_file_out_of_scope",
            "category" => "out_of_scope",
            "path" => file["path"],
            "status" => file["status"],
            "reason" => file["reason"] || "file is outside the declared inventory categories"
          }
        end
        Array(evidence["coverage"]).each do |row|
          next if row["status"] == "supported" && row["disposition"] == "extracted"

          unknowns << {
            "id" => "evidence:#{row['source']}",
            "kind" => "evidence_coverage_#{row['status']}",
            "category" => row["source_class"],
            "path" => row["source"],
            "status" => row["status"],
            "disposition" => row["disposition"],
            "reason" => row["reason"] || "source was not fully extracted"
          }
        end
        unknowns.sort_by { |row| [row["kind"], row["path"].to_s, row["line"].to_i] }
      end

      def workflow_properties(descriptive, approval)
        rows = evidence_document.fetch("evidence")
        by_id = rows.to_h { |row| [row.fetch("id"), row] }
        scenarios = rows.filter_map do |row|
          data = row["data"]
          data if data.is_a?(Hash) && data["spec_path"] && data["scenario"] && data["action_index"].is_a?(Integer)
        end.group_by { |data| data.values_at("spec_path", "scenario") }
        approved = Array(approval["approved_normative"]).to_h { |entry| [entry.fetch("id"), entry] }
        candidates = descriptive.fetch("candidates").to_h { |entry| [entry.fetch("id"), entry] }
        (candidates.keys | approved.keys).map do |id|
          candidate = candidates[id]
          expression = approved[id]&.dig("formal", "expression")
          context = [expression]
          Array(candidate&.fetch("evidence_ids")).each do |reference|
            row = by_id.fetch(reference)
            data = row.fetch("data")
            context << row["statement"] << data["spec_path"]
            scenarios.fetch(data.values_at("spec_path", "scenario"), []).each do |step|
              next if step["action_index"] > data.fetch("action_index")

              context << step.dig("action", "type") << step["ast_ir_source"]
            end
          end
          status = Array(approval["approved_normative_ids"]).include?(id) ? "approved_normative" : "descriptive_unapproved"
          generated_property(id, candidate&.fetch("predicate") || expression || id, status, context)
        end
      end

      def check_workflow_risks!(registry, properties)
        supplied = registry.fetch("properties").to_h { |entry| [entry.fetch("id"), entry] }
        extra = supplied.keys - properties.map { |property| property.fetch("id") }
        raise InvalidInput, "property registry added unknown candidates: #{extra.join(', ')}" unless extra.empty?

        properties.each do |property|
          id = property.fetch("id")
          entry = supplied[id]
          raise InvalidInput, "property registry omitted #{id}" unless entry
          unless entry["description"] == property.fetch("description")
            raise InvalidInput, "property registry changed the predicate for #{id}"
          end
          unless entry["risk_terms"] == property.fetch("risk_terms")
            raise InvalidInput, "property registry changed workflow risk terms for #{id}"
          end
          if entry.key?("candidate_status") && entry["candidate_status"] != property.fetch("candidate_status")
            raise InvalidInput, "property registry changed the approval status for #{id}"
          end

          property.fetch("risk_terms").each_key do |dimension|
            next if entry.dig("risks", dimension) == "high"

            raise InvalidInput, "property #{id} requires #{dimension}/high from workflow evidence"
          end
        end
      end

      def check_expectation_risk_registry!(registry, descriptive, workflow_properties, risk_baseline: nil)
        if workflow_properties.any? { |property| property["candidate_status"] == "approved_normative" }
          raise InvalidInput, "expectation registry cannot replace approved workflow candidates"
        end
        supplied_rows = registry.fetch("properties")
        raise InvalidInput, "expectation registry requires extracted test expectations" if supplied_rows.empty?

        require_relative "spec_review"
        rows = evidence_document.fetch("evidence").select { |row| row["class"] == "test_expectation" }
        raise InvalidInput, "expectation registry requires extracted test expectations" if rows.empty?

        baseline_properties = nil
        registry_baseline_digest = registry["risk_baseline_sha256"]
        if registry_baseline_digest
          unless risk_baseline.is_a?(Hash)
            raise InvalidInput, "expectation registry risk baseline requires " \
                                "--risk-baseline FILE --risk-baseline-sha256 SHA256"
          end
          baseline_digest = risk_baseline.fetch(:digest)
          unless baseline_digest == registry_baseline_digest
            raise InvalidInput, "property registry risk baseline digest does not match --risk-baseline"
          end
          baseline = SpecReview.load_baseline(risk_baseline.fetch(:path), baseline_digest)
          baseline_rows = rows.map do |row|
            data = row.fetch("data", {})
            actual = data.dig("actual", "source") if data["actual"].is_a?(Hash)
            row.slice("id", "kind", "source", "statement").merge(
              "actual" => actual, "semantic_status" => data.fetch("semantic_status", "unknown")
            )
          end
          baseline_registry = SpecReview.registry(baseline_rows, descriptive)
          baseline_registry["risk_inputs_sha256"] = SpecReview.risk_inputs_sha256(@root, artifact("inventory"))
          SpecReview.apply_baseline(baseline_registry, baseline, baseline_digest)
          baseline_properties = baseline_registry.fetch("properties").to_h { |entry| [entry.fetch("id"), entry] }
        elsif risk_baseline
          raise InvalidInput, "--risk-baseline requires a property registry with risk_baseline_sha256"
        end

        expected = rows.to_h { |row| [row.fetch("id"), row] }
        supplied = supplied_rows.to_h { |entry| [entry.fetch("id"), entry] }
        raise InvalidInput, "duplicate extracted expectation property id" unless supplied.size == supplied_rows.size

        extra = supplied.keys - expected.keys
        missing = expected.keys - supplied.keys
        raise InvalidInput, "property registry has unknown expectation ids: #{extra.join(', ')}" unless extra.empty?
        raise InvalidInput, "property registry omitted expectation ids: #{missing.join(', ')}" unless missing.empty?

        linked = Hash.new { |hash, id| hash[id] = [] }
        descriptive.fetch("candidates").each do |candidate|
          candidate.fetch("evidence_ids").each { |id| linked[id] << candidate.fetch("id") }
        end
        rows.each do |row|
          entry = supplied.fetch(row.fetch("id"))
          data = row.fetch("data", {})
          actual = data.dig("actual", "source") if data["actual"].is_a?(Hash)
          source = row.fetch("source")
          source_path = source.fetch("path")
          source_file = File.join(@root, source_path)
          unless ReadOnlyInventory.relative_path?(source_path) && File.file?(source_file) &&
                 !File.symlink?(source_file) && ReadOnlyInventory.path_inside_root?(source_file, @root) &&
                 source["sha256"].to_s.match?(/\A[0-9a-f]{64}\z/) &&
                 Digest::SHA256.file(source_file).hexdigest == source["sha256"]
            raise InvalidInput, "extracted expectation source is missing, stale, or unbound for #{row.fetch('id')}"
          end
          expected_terms = SpecReview.risk_hints([source.fetch("path"), row["kind"], actual, row["statement"]].join(" "))
          unless entry["source"] == source && entry["description"] == row["statement"] &&
                 entry["semantic_status"] == data.fetch("semantic_status", "unknown") &&
                 entry["scenario_ids"] == linked[row.fetch("id")] && entry["risk_terms"] == expected_terms &&
                 entry["candidate_status"] == "descriptive_unapproved"
            raise InvalidInput, "property registry does not match extracted expectation #{row.fetch('id')}"
          end
          expected_terms.each_key do |dimension|
            next if entry.dig("risks", dimension) == "high"

            raise InvalidInput, "property #{row.fetch('id')} requires #{dimension}/high from extracted evidence"
          end
          next unless baseline_properties

          baseline_entry = baseline_properties.fetch(row.fetch("id"))
          unless entry["risks"] == baseline_entry["risks"] &&
                 entry["risk_reason"] == baseline_entry["risk_reason"] &&
                 entry["risk_assumptions"] == baseline_entry["risk_assumptions"]
            raise InvalidInput, "property registry changed risk baseline obligations for #{row.fetch('id')}"
          end
        end
      end

      def check_risk_baseline_scope!(registry, risk_baseline)
        return if risk_baseline.nil?
        return if registry["plan_input"] == "extracted_test_expectations"

        raise InvalidInput, "--risk-baseline only applies to extracted_test_expectations registries"
      end

      def generated_property(id, description, source_status, context)
        require_relative "spec_review"
        hints = SpecReview.risk_hints([description, *context].join(" "))
        risks = hints.transform_values { "high" }
        risks["crud"] = "low" if risks.empty?
        methods = RailsFormal::VerificationPortfolio::PLAN_METHODS.to_h { |method| [method, "not_run"] }
        {
          "id" => id.to_s,
          "description" => description.to_s,
          "risks" => risks, "risk_terms" => hints, "risk_review" => "pending",
          "methods" => methods,
          "candidate_status" => source_status,
          "assumption" => "Matched terms set a high minimum. No match defaults to crud/low pending review. All methods remain not_run."
        }
      end

      def parse_json_file(path, label)
        bytes = File.binread(path)
        yield bytes if block_given?
        JSON.parse(bytes)
      rescue JSON::ParserError => error
        raise InvalidInput, "#{label} JSON is invalid: #{error.message}"
      end

      def parse_time_option(value)
        return Time.now.utc if value.nil? || value.to_s.strip.empty?

        Time.iso8601(value.to_s)
      rescue ArgumentError
        raise InvalidInput, "--now must be ISO8601, got #{value.inspect}"
      end

      def portable_path(path)
        absolute = File.expand_path(path.to_s)
        root = Workflow.normalize_path(ENGINE_ROOT)
        normalized = Workflow.normalize_path(absolute)
        if Gem.win_platform?
          return normalized.delete_prefix("#{root}/") if normalized.downcase.start_with?("#{root.downcase}/")
        elsif normalized.start_with?("#{root}/")
          return normalized.delete_prefix("#{root}/")
        end
        File.basename(absolute)
      end

      def relative_to_workspace(path)
        absolute = Workflow.normalize_path(File.expand_path(path))
        base = Workflow.normalize_path(@workspace)
        if Gem.win_platform?
          return absolute.delete_prefix("#{base}/") if absolute.downcase.start_with?("#{base.downcase}/")
        elsif absolute.start_with?("#{base}/")
          return absolute.delete_prefix("#{base}/")
        end
        File.basename(absolute)
      end

      def next_actions(approval, stage_status)
        actions = []
        if stage_status["inventory"] != "complete"
          actions << "Run the static read-only inventory stage."
        end
        if stage_status["evidence"] != "complete"
          actions << "Run the evidence extraction stage over the selected paths."
        end
        if stage_status["approval"] != "complete"
          actions << "Supply a human-approved, signed normative requirement input covering descriptive candidates."
        elsif approval && approval["pending_candidate_ids"] && !approval["pending_candidate_ids"].empty?
          actions << "Approve the remaining pending descriptive candidates."
        end
        if stage_status["verification-plan"] == "not_run"
          actions << "Generate the verification plan and review declared gaps."
        end
        if stage_status["execute"] == "not_run" || stage_status["execute"] == "blocked"
          actions << "After approval, select properties and pass --allow-execution with --execution-command for isolated execution."
        end
        actions << "Provide or reproduce counterexamples before any regression promotion."
        actions
      end
    end
  end
end
