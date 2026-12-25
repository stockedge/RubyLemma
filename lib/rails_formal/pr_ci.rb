# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "time"
require "timeout"

require_relative "governance"
require_relative "read_only_inventory"
require_relative "semantic_diff"
require_relative "stable_digest"
require_relative "validation"

module RailsFormal
  # Issue #198 W-RF01.4 / RF01.C3: static PR verification over two independent
  # base/head checkouts. It reuses the W-RF01.1 read-only inventory and the #40
  # SemanticDiff PR report, reports affected properties, permission transitions
  # (allow<->deny), state/effect differences, unverified dependencies, and
  # reproduction commands. Required gates that are absent or failed can never
  # yield a merge-safe result. The local private report is kept separate from a
  # strictly aggregate anonymous summary; neither output claims whole-program
  # proof.
  module PrCi
    VERSION = "1.0.0"
    KIND = "rails_formal_pr_ci_report"
    ANONYMOUS_KIND = "rails_formal_pr_ci_anonymous_summary"
    INPUT_KIND = "rails_formal_pr_ci_input"

    ISSUE = "#198"
    TASK = "W-RF01.4"
    FEATURE = "RF01.C3"

    DEFAULT_REQUIRED_GATES = %w[
      inventory semantic_diff change_coverage dependency_verification
    ].freeze
    SOURCE_CATEGORIES = %w[
      route model policy service job callback controller schema migration config rbs
    ].freeze
    CHECKOUT_BLOCKER_CODES = %w[
      checkout_not_git_versioned checkout_dirty checkout_revision_mismatch
      inventory_policy_violation inventory_error
    ].freeze
    COVERAGE_BLOCKER_CODES = %w[
      changed_file_unparsed changed_file_dynamic changed_declaration_dynamic
      unmapped_changed_source_file property_not_in_contract out_of_scope_code_change
    ].freeze
    SAFE_OUT_OF_SCOPE_EXTENSIONS = %w[.md .txt .rst .png .jpg .jpeg .gif .svg].freeze
    SEMANTIC_BLOCKER_CODES = %w[
      semantic_diff_incomplete semantic_diff_incomparable
      checkout_comparison_not_complete semantic_diff_skipped
    ].freeze
    STATE_CHANGE_KINDS = %w[
      source_state_changed target_state_changed operability_added
      operability_removed outcome_added outcome_removed outcome_changed
    ].freeze
    EFFECT_CHANGE_KINDS = %w[state_update_changed state_update_unverifiable].freeze
    PERMISSION_CHANGE_KINDS = %w[allow_to_deny deny_to_allow].freeze

    class InvalidInput < ArgumentError; end
    class PolicyViolation < StandardError
      attr_reader :code

      def initialize(message, code: "policy_violation")
        super(message)
        @code = code
      end
    end

    module_function

    def normalize_path(path)
      path.to_s.tr("\\", "/").sub(%r{/\z}, "")
    end

    def inside_directory?(candidate, base)
      c = normalize_path(File.expand_path(candidate.to_s))
      b = normalize_path(File.expand_path(base.to_s))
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

    def digest_file(path)
      Digest::SHA256.file(path).hexdigest
    end

    def parse_json_file(path, label)
      JSON.parse(File.binread(path))
    rescue JSON::ParserError => error
      raise InvalidInput, "#{label} JSON is invalid: #{error.message}"
    rescue SystemCallError => error
      raise InvalidInput, "#{label} could not be read: #{error.class}: #{error.message}"
    end

    def load_json_input(path, label)
      expanded = File.expand_path(path.to_s)
      raise InvalidInput, "#{label} file does not exist" unless File.file?(expanded)

      [parse_json_file(expanded, label), expanded]
    end

    class Runner
      attr_reader :base_root, :head_root, :workspace, :timeout,
                  :private_output_path, :anonymous_output_path

      def initialize(base_checkout:, head_checkout:, workspace:, timeout: 60,
                     input_path: nil, contract_path: nil, domains_path: nil,
                     properties_path: nil, dependencies_path: nil, replay_path: nil,
                     gates_path: nil, required_gates: [], base_revision: nil,
                     head_revision: nil, smt: false,
                     private_output_path: nil, anonymous_output_path: nil)
        raise InvalidInput, "timeout must be a positive integer" unless timeout.is_a?(Integer) && timeout.positive?
        raise InvalidInput, "--base-checkout PATH is required" if blank?(base_checkout)
        raise InvalidInput, "--head-checkout PATH is required" if blank?(head_checkout)
        raise InvalidInput, "--workspace DIR is required" if blank?(workspace)

        @timeout = timeout
        @smt = smt == true
        @base_root = validate_checkout_root(base_checkout, "base")
        @head_root = validate_checkout_root(head_checkout, "head")
        if same_checkout?(@base_root, @head_root)
          raise PolicyViolation.new(
            "base and head checkouts must be distinct independent directories", code: "checkout_not_separate"
          )
        end

        @workspace = File.expand_path(workspace.to_s)
        [@base_root, @head_root].each do |root|
          if PrCi.inside_directory?(@workspace, root)
            raise PolicyViolation.new(
              "workspace must be outside both scanned checkouts so they remain read-only",
              code: "workspace_inside_checkout"
            )
          end
        end

        @private_output_path = private_output_path ? File.expand_path(private_output_path.to_s) :
                                                      File.join(@workspace, "private-report.json")
        @anonymous_output_path = anonymous_output_path ? File.expand_path(anonymous_output_path.to_s) :
                                                          File.join(@workspace, "anonymous-summary.json")
        [@private_output_path, @anonymous_output_path].each do |path|
          [@base_root, @head_root].each do |root|
            if PrCi.inside_directory?(path, root)
              raise PolicyViolation.new(
                "output path must be outside both scanned checkouts: #{File.basename(path)}",
                code: "output_inside_checkout"
              )
            end
          end
        end

        @base_revision = blank?(base_revision) ? nil : base_revision.to_s.strip
        @head_revision = blank?(head_revision) ? nil : head_revision.to_s.strip
        @input_path = nil
        @input_dir = nil
        load_input_defaults!(input_path)
        apply_cli_inputs!(
          contract_path: contract_path, domains_path: domains_path,
          properties_path: properties_path, dependencies_path: dependencies_path,
          replay_path: replay_path, gates_path: gates_path, required_gates: required_gates
        )
        @contract_path = @contract_path.to_s.strip
        raise InvalidInput, "contract path is required (--contract or input contract_path)" if @contract_path.empty?

        validate_contract_path!(@contract_path)
        @required_gates = (DEFAULT_REQUIRED_GATES + Array(@required_gates).map(&:to_s)).map(&:strip)
                                                                                          .reject(&:empty?).uniq
      end

      def run(write_files: true)
        report, anonymous, exit_code = Timeout.timeout(@timeout) { analyze }
        Validation.pr_ci_report!(report)
        Validation.pr_ci_anonymous_summary!(anonymous)
        if write_files
          FileUtils.mkdir_p(@workspace)
          Governance.write_json(@private_output_path, report)
          Governance.write_json(@anonymous_output_path, anonymous)
        end
        [report, anonymous, exit_code]
      end

      def private_path
        @private_output_path
      end

      def anonymous_path
        @anonymous_output_path
      end

      private

      def blank?(value)
        value.nil? || value.to_s.strip.empty?
      end

      def validate_checkout_root(path, label)
        expanded = File.expand_path(path.to_s)
        raise InvalidInput, "#{label} checkout does not exist: #{path}" unless File.exist?(expanded)
        raise InvalidInput, "#{label} checkout must be a directory: #{path}" unless File.directory?(expanded)
        if File.lstat(expanded).symlink?
          raise PolicyViolation.new("#{label} checkout root must not be a symlink", code: "symlink_root")
        end

        File.realpath(expanded)
      rescue SystemCallError => error
        raise InvalidInput, "#{label} checkout cannot be accessed: #{error.class}"
      end

      def same_checkout?(left, right)
        a = PrCi.normalize_path(left)
        b = PrCi.normalize_path(right)
        if Gem.win_platform?
          a = a.downcase
          b = b.downcase
        end
        a == b
      end

      def validate_contract_path!(path)
        unless PrCi.relative_path?(path)
          raise InvalidInput, "contract path must be relative to both checkouts: #{path.inspect}"
        end
      end

      def load_input_defaults!(input_path)
        @properties = []
        @dependencies = []
        @domains = {}
        @assumptions = { "old" => [], "new" => [] }
        @replay = nil
        @input_required_gates = []
        @supplied_gates = []
        @supplied_gates_base_dir = Dir.pwd
        @input_reproduction_commands = []
        @contract_path = nil
        @domains_file_for_command = nil
        return if blank?(input_path)

        document, expanded = PrCi.load_json_input(input_path, "PR CI input")
        Validation.pr_ci_input!(document)
        @input_path = expanded
        @input_dir = File.dirname(expanded)
        @supplied_gates_base_dir = @input_dir
        @contract_path = document["contract_path"]
        @properties = normalize_property_map(document["properties"] || [])
        @dependencies = normalize_dependency_rows(document["dependencies"] || [], base_dir: @input_dir)
        if document.key?("domains") && document["domains"].is_a?(Hash)
          @domains = document["domains"]
        elsif document["domains_file"]
          path = resolve_input_relative(document["domains_file"])
          @domains = unwrap_domains(PrCi.load_json_input(path, "domains")[0])
          @domains_file_for_command = path
        end
        assumptions = document["assumptions"]
        if assumptions
          unless assumptions.is_a?(Hash) && Array(assumptions["old"]).all? { |v| v.is_a?(String) } &&
                 Array(assumptions["new"]).all? { |v| v.is_a?(String) }
            raise InvalidInput, "input assumptions must have string arrays old and new"
          end
          @assumptions = {
            "old" => Array(assumptions["old"]).map(&:to_s),
            "new" => Array(assumptions["new"]).map(&:to_s)
          }
        end
        if document["replay"]
          @replay = normalize_replay_input(document["replay"], "input replay")
        elsif document["replay_file"]
          path = resolve_input_relative(document["replay_file"])
          @replay = normalize_replay_input(PrCi.load_json_input(path, "replay")[0], "replay file")
        end
        @input_required_gates = normalize_required_gates(document["required_gates"] || [])
        @supplied_gates = normalize_supplied_gate_specs(document["gates"] || [])
        @input_reproduction_commands = normalize_reproduction_commands(document["reproduction_commands"] || [])
      end

      def apply_cli_inputs!(contract_path:, domains_path:, properties_path:, dependencies_path:,
                            replay_path:, gates_path:, required_gates:)
        @contract_path = contract_path unless blank?(contract_path)
        if domains_path
          document, _expanded = PrCi.load_json_input(domains_path, "domains")
          @domains = unwrap_domains(document)
          @domains_file_for_command = File.expand_path(domains_path.to_s)
        end
        if properties_path
          document, _expanded = PrCi.load_json_input(properties_path, "properties")
          document = document["properties"] if document.is_a?(Hash) && document.key?("properties")
          @properties = normalize_property_map(document || [])
        end
        if dependencies_path
          document, _expanded = PrCi.load_json_input(dependencies_path, "dependencies")
          document = document["dependencies"] if document.is_a?(Hash) && document.key?("dependencies")
          @dependencies = normalize_dependency_rows(document || [], base_dir: Dir.pwd)
        end
        if replay_path
          document, _expanded = PrCi.load_json_input(replay_path, "replay")
          @replay = normalize_replay_input(document, "replay file")
        end
        if gates_path
          document, expanded = PrCi.load_json_input(gates_path, "gates")
          document = document["gates"] if document.is_a?(Hash) && document.key?("gates")
          @supplied_gates = normalize_supplied_gate_specs(document || [])
          @supplied_gates_base_dir = File.dirname(expanded)
        end
        extra_required = Array(required_gates).flat_map { |value| value.to_s.split(",") }
                                              .map(&:strip).reject(&:empty?)
        @required_gates = @input_required_gates + extra_required
      end

      def unwrap_domains(document)
        return document.fetch("domains") if document.is_a?(Hash) && document["domains"].is_a?(Hash)

        document
      end

      def resolve_input_relative(value)
        raise InvalidInput, "input file reference must be a nonempty string" unless value.is_a?(String) && !value.strip.empty?

        File.expand_path(value, @input_dir || Dir.pwd)
      end

      def normalize_property_map(value)
        raise InvalidInput, "properties must be an array" unless value.is_a?(Array)

        rows = value.map.with_index do |entry, index|
          raise InvalidInput, "property entry #{index} must be an object" unless entry.is_a?(Hash)
          id = entry["id"].to_s
          raise InvalidInput, "property entry #{index} needs a nonempty id" if id.strip.empty?

          paths = entry["paths"]
          unless paths.is_a?(Array) && !paths.empty? &&
                 paths.all? { |path| PrCi.relative_path?(path) }
            raise InvalidInput, "property #{id} needs repository-relative glob paths"
          end
          kind = entry["kind"]
          unless kind.nil? || kind.is_a?(String)
            raise InvalidInput, "property #{id} kind must be a string"
          end
          { "id" => id, "kind" => kind, "paths" => paths.map(&:to_s).uniq }
        end
        ids = rows.map { |row| row.fetch("id") }
        raise InvalidInput, "duplicate property ids in property map" unless ids.uniq == ids

        rows
      end

      def normalize_dependency_rows(value, base_dir:)
        raise InvalidInput, "dependencies must be an array" unless value.is_a?(Array)

        value.map.with_index do |entry, index|
          if entry.is_a?(String)
            raise InvalidInput, "dependency id must be nonempty" if entry.strip.empty?

            { "id" => entry, "verified" => false, "status" => "unverified" }
          elsif entry.is_a?(Hash)
            id = entry["id"].to_s
            raise InvalidInput, "dependency entry #{index} needs a nonempty id" if id.strip.empty?

            row = entry.dup
            row["id"] = id
            row["verified"] = entry["verified"] == true
            row["status"] = row["verified"] ? "verified" : "unverified"
            if row["path"].is_a?(String) && !row["path"].empty? && entry["evidence_file"]
              row["evidence_file"] = File.expand_path(entry["evidence_file"].to_s, base_dir)
            end
            row
          else
            raise InvalidInput, "dependency entry #{index} must be a string or object"
          end
        end
      end

      def normalize_replay_input(value, label)
        raise InvalidInput, "#{label} must be a JSON object" unless value.is_a?(Hash)

        value
      end

      def normalize_required_gates(value)
        raise InvalidInput, "required_gates must be an array" unless value.is_a?(Array)

        value.map do |entry|
          id = entry.to_s.strip
          raise InvalidInput, "required gate id must be nonempty" if id.empty?

          id
        end.uniq
      end

      def normalize_supplied_gate_specs(value)
        raise InvalidInput, "gates must be an array" unless value.is_a?(Array)

        value.map.with_index do |entry, index|
          raise InvalidInput, "gate entry #{index} must be an object" unless entry.is_a?(Hash)
          id = entry["id"].to_s.strip
          raise InvalidInput, "gate entry #{index} needs a nonempty id" if id.empty?

          status = entry["status"].to_s.strip
          raise InvalidInput, "gate #{id} needs a status" if status.empty?

          entry.merge("id" => id, "status" => status)
        end
      end

      def normalize_reproduction_commands(value)
        raise InvalidInput, "reproduction_commands must be an array" unless value.is_a?(Array)

        value.map.with_index do |entry, index|
          case entry
          when String
            raise InvalidInput, "reproduction command #{index} is empty" if entry.strip.empty?

            {
              "id" => "input_#{index + 1}", "source" => "input",
              "purpose" => "supplied reproduction command", "command" => entry
            }
          when Array
            unless !entry.empty? && entry.all? { |part| part.is_a?(String) && !part.empty? }
              raise InvalidInput, "reproduction command #{index} must be a nonempty argv array"
            end
            {
              "id" => "input_#{index + 1}", "source" => "input",
              "purpose" => "supplied reproduction command", "command" => entry.dup
            }
          when Hash
            id = (entry["id"] || "input_#{index + 1}").to_s
            raise InvalidInput, "reproduction command #{index} needs an id" if id.strip.empty?

            command = entry["command"]
            valid = command.is_a?(String) ? !command.strip.empty? :
                    (command.is_a?(Array) && !command.empty? &&
                     command.all? { |part| part.is_a?(String) && !part.empty? })
            raise InvalidInput, "reproduction command #{id} is invalid" unless valid

            {
              "id" => id, "source" => "input",
              "purpose" => (entry["purpose"] || "supplied reproduction command").to_s,
              "command" => command.is_a?(Array) ? command.dup : command
            }
          else
            raise InvalidInput, "reproduction command #{index} must be a string, argv array, or object"
          end
        end
      end

      def analyze
        started_at = Time.now.utc
        base_inventory, base_inventory_error = scan_checkout(@base_root, "base", @base_revision)
        head_inventory, head_inventory_error = scan_checkout(@head_root, "head", @head_revision)

        blockers = []
        blockers.concat(checkout_blockers(base_inventory, base_inventory_error, "base", @base_revision))
        blockers.concat(checkout_blockers(head_inventory, head_inventory_error, "head", @head_revision))

        changes = if base_inventory && head_inventory
                    compare_inventories(@base_root, @head_root, base_inventory, head_inventory)
                  else
                    []
                  end
        changed_paths = changes.map { |row| row.fetch("path") }

        blockers.concat(changed_coverage_blockers(changes, base_inventory, head_inventory))

        semantic_pr = nil
        semantic_skip_reason = nil
        if base_inventory.nil? || head_inventory.nil?
          semantic_skip_reason = "semantic diff was skipped because an inventory failed"
        else
          begin
            semantic_pr = RailsFormal::SemanticDiff.checkouts(
              base_checkout: @base_root, head_checkout: @head_root,
              contract_path: @contract_path, domains: @domains, smt: @smt,
              pr_report: true, dependencies: @dependencies, replay: @replay,
              assumptions: @assumptions
            )
          rescue RailsFormal::SemanticDiff::InvalidDiff => error
            semantic_skip_reason = "#{error.class}: #{error.message}"
          rescue StandardError => error
            semantic_skip_reason = "semantic diff failed closed: #{error.class}: #{error.message}"
          end
        end

        semantic_blocks, semantic_details = analyze_semantic_diff(semantic_pr, semantic_skip_reason)
        blockers.concat(semantic_blocks)

        # Rebuild coverage blockers now that property mappings can be checked
        # against the contract ids observed by the semantic diff.
        property_statuses, property_kinds, property_change_counts = collect_property_statuses(semantic_pr)
        blockers.concat(property_mapping_blockers(changes, property_statuses, semantic_checked: !semantic_pr.nil?))
        blockers = deduplicate_blockers(blockers)

        dependency_rows = normalized_dependencies(semantic_pr)
        changed_dependency_paths, dependency_files_changed = dependency_change_paths(changes)
        implicit_unverified = implicit_unverified_dependencies(changed_dependency_paths, dependency_rows)
        dependency_rows = dependency_rows + implicit_unverified
        unverified_dependencies = dependency_rows.reject { |row| row["verified"] == true }
        dependency_change = changed_dependency_paths.any?

        affected_properties = build_affected_properties(
          changes, property_statuses, property_kinds, property_change_counts, semantic_pr
        )

        gates = build_gates(
          base_inventory, head_inventory, semantic_pr, blockers,
          unverified_dependencies
        )
        all_gates_passed = gates.fetch("all_required_passed")

        analysis_complete = blockers.empty? && gates.fetch("rows").find { |row| row["id"] == "inventory" }&.fetch("status") == "passed" &&
                            gates.fetch("rows").find { |row| row["id"] == "semantic_diff" }&.fetch("status") == "passed"
        semantic_change_observed = semantic_details.fetch("semantic_change_observed")
        classification = if !analysis_complete || blockers.any?
          "analysis_incomplete"
        elsif semantic_change_observed
          "unintended_change"
        elsif dependency_change
          "dependency_change"
        else
          "safe_change"
        end
        merge_safe = all_gates_passed && analysis_complete && !semantic_change_observed &&
                     unverified_dependencies.empty?
        status = if merge_safe
          "passed"
        elsif classification == "unintended_change"
          "review_required"
        else
          "blocked"
        end
        gate_decision = if merge_safe
          "merge_safe"
        elsif classification == "analysis_incomplete"
          "review_required_analysis_incomplete"
        elsif classification == "unintended_change"
          "review_required_semantic_change"
        elsif unverified_dependencies.any?
          "blocked_unverified_dependencies"
        elsif !all_gates_passed
          missing = gates.fetch("missing_required_gate_ids")
          !missing.empty? ? "blocked_missing_required_gate" : "blocked_failed_required_gate"
        elsif classification == "dependency_change"
          "review_required_dependency_change"
        else
          "blocked_failed_required_gate"
        end

        reproduction_commands = reproduction_commands(semantic_details)

        report = {
          "schema_version" => 1,
          "kind" => KIND,
          "issue" => ISSUE,
          "task" => TASK,
          "feature" => FEATURE,
          "status" => status,
          "classification" => classification,
          "merge_safe" => merge_safe,
          "gate_decision" => gate_decision,
          "proof_status" => "not_proved",
          "proved_specifications" => [],
          "tool" => {
            "name" => "rails_formal_pr_ci",
            "version" => VERSION,
            "tool_versions" => tool_versions(base_inventory, head_inventory)
          },
          "started_at" => started_at.iso8601,
          "finished_at" => Time.now.utc.iso8601,
          "timeout_seconds" => @timeout,
          "base" => checkout_report(@base_root, base_inventory, base_inventory_error, @base_revision),
          "head" => checkout_report(@head_root, head_inventory, head_inventory_error, @head_revision),
          "checkout_policy" => {
            "independent_checkouts_required" => true,
            "separate_checkout_directories" => true,
            "target_ruby_executed" => false,
            "target_process_executions" => 0,
            "network_connections" => 0,
            "production_connections" => 0,
            "external_llm_calls" => 0,
            "workspace_outside_checkouts" => true,
            "output_paths_outside_checkouts" => true
          },
          "contract" => {
            "path" => @contract_path,
            "sha256_base" => semantic_pr&.dig("checkout_comparison", "base", "contract_sha256"),
            "sha256_head" => semantic_pr&.dig("checkout_comparison", "head", "contract_sha256"),
            "domains_sha256" => StableDigest.sha256(@domains),
            "properties_sha256" => StableDigest.sha256(@properties)
          },
          "changed_files" => changes,
          "changed_file_counts" => change_counts(changes),
          "affected_properties" => affected_properties,
          "property_changes" => semantic_details.fetch("property_changes"),
          "permission_changes" => semantic_details.fetch("permission_changes"),
          "state_changes" => semantic_details.fetch("state_changes"),
          "effect_changes" => semantic_details.fetch("effect_changes"),
          "dependency_change" => dependency_change,
          "dependency_files_changed" => dependency_files_changed,
          "changed_dependency_paths" => changed_dependency_paths,
          "dependencies" => dependency_rows,
          "unverified_dependencies" => unverified_dependencies,
          "analysis_blockers" => blockers,
          "gates" => gates,
          "reproduction_commands" => reproduction_commands,
          "inventory" => {
            "base" => inventory_summary(base_inventory, base_inventory_error),
            "head" => inventory_summary(head_inventory, head_inventory_error)
          },
          "semantic_diff_pr_report" => semantic_pr,
          "integrations" => {
            "semantic_diff_issue" => "#40",
            "spec_views_issue" => "#45",
            "incremental_impact_issue" => "#45",
            "assurance_issue" => "#84",
            "semantic_diff_reused" => !semantic_pr.nil?,
            "affected_property_basis" => "changed_paths_and_compared_contract",
            "unmapped_change_policy" => "fail_closed_analysis_incomplete",
            "required_gate_policy" => "fail_closed_not_merge_safe",
            "rule" => "PR semantics reuse the #40 checkout comparison/pr_report; property ids come from that contract. " \
                      "Unmapped changes fall back to analysis_incomplete (#45) instead of skipping verification, and " \
                      "required gates fail closed (#84); no separate specification map or proof claim is fabricated."
          },
          "privacy" => {
            "private_report_local_only" => true,
            "anonymous_summary_separate" => true,
            "anonymous_summary_excludes_paths_commits_ids_and_commands" => true,
            "anonymous_summary_path" => @anonymous_output_path,
            "private_report_path" => @private_output_path
          },
          "limitations" => [
            "This is a static base/head comparison over the declared contract, finite domains, and property mapping; it is not a whole-program equivalence proof.",
            "Changed out-of-scope paths and unsupported/dynamic constructs remain explicit coverage boundaries and are not silently treated as analyzed.",
            "Target Ruby code is never loaded or executed by this PR verification; implementation replay must be supplied and verified separately.",
            "External gate records count only with a matching local evidence digest, and are not independently re-executed by this tool.",
            "A merge-safe result means no blocker was observed under these bounded checks and gates, not that the change is universally correct.",
            "The anonymous summary contains aggregate counts/statuses only and must not be used to infer omitted identifiers or source behavior."
          ]
        }
        anonymous = build_anonymous_summary(report)
        report["anonymous_summary_sha256"] = StableDigest.sha256(anonymous)
        exit_code = merge_safe ? 0 : 3
        [report, anonymous, exit_code]
      end

      def scan_checkout(root, label, expected_revision)
        inventory = RailsFormal::ReadOnlyInventory.scan(
          root: root, repository: "pr-ci-#{label}", revision: expected_revision,
          timeout: @timeout
        )
        [inventory, nil]
      rescue RailsFormal::ReadOnlyInventory::PolicyViolation => error
        [nil, { "kind" => "policy_violation", "code" => error.code, "message" => error.message,
                "path" => error.path, "line" => error.line, "rule" => error.rule }.compact]
      rescue RailsFormal::ReadOnlyInventory::InvalidInput => error
        [nil, { "kind" => "invalid_input", "code" => "inventory_error", "message" => error.message }]
      end

      def checkout_blockers(inventory, error, side, expected_revision)
        blockers = []
        if error
          code = if error["kind"] == "policy_violation"
            "inventory_policy_violation"
          elsif error["message"].to_s.include?("revision mismatch")
            "checkout_revision_mismatch"
          else
            "inventory_error"
          end
          blockers << blocker(side, code, error["message"], error)
          return blockers
        end
        repository = inventory.fetch("repository")
        unless repository["git_repository"] == true
          blockers << blocker(side, "checkout_not_git_versioned",
                              "checkout is not a git repository; commit identity cannot be bound", {})
        end
        if repository["git_repository"] == true && repository["dirty"] == true
          blockers << blocker(side, "checkout_dirty",
                              "checkout has uncommitted changes (#{repository['dirty_entry_count']} entries)",
                              { "dirty_entry_count" => repository["dirty_entry_count"] })
        end
        if expected_revision && repository["commit"] != expected_revision
          blockers << blocker(side, "checkout_revision_mismatch",
                              "expected revision #{expected_revision}, got #{repository['commit'] || 'unversioned'}",
                              { "expected_revision" => expected_revision, "actual_revision" => repository["commit"] })
        end
        blockers
      end

      def blocker(side, code, message, details)
        { "side" => side, "code" => code, "message" => message, "details" => details || {} }
      end

      def inventory_files(root, inventory)
        entries = {}
        inventory.dig("inventory", "categories").each do |category, entry|
          Array(entry["files"]).each do |file|
            copy = file.dup
            copy["category"] = category
            copy["sha256"] ||= file_digest(root, file["path"])
            entries[file.fetch("path")] = copy
          end
        end
        Array(inventory.dig("inventory", "out_of_scope")).each do |file|
          copy = file.dup
          copy["category"] = "out_of_scope"
          copy["sha256"] = file_digest(root, file["path"])
          entries[file.fetch("path")] = copy
        end
        entries
      end

      def file_digest(root, relative)
        return nil unless PrCi.relative_path?(relative)

        path = File.expand_path(relative, root)
        return nil unless PrCi.inside_directory?(path, root) && File.file?(path)
        return nil if File.lstat(path).symlink?

        Digest::SHA256.file(path).hexdigest
      rescue SystemCallError
        nil
      end

      def compare_inventories(base_root, head_root, base_inventory, head_inventory)
        base_files = inventory_files(base_root, base_inventory)
        head_files = inventory_files(head_root, head_inventory)
        rows = []
        (base_files.keys | head_files.keys).sort.each do |path|
          base = base_files[path]
          head = head_files[path]
          change_type = if base.nil?
            "added"
          elsif head.nil?
            "removed"
          else
            same = base["sha256"] && head["sha256"] ? base["sha256"] == head["sha256"] :
                                                        (base["status"] == head["status"] && base["bytes"] == head["bytes"])
            same ? nil : "modified"
          end
          next unless change_type

          rows << {
            "path" => path,
            "change_type" => change_type,
            "category" => (head || base).fetch("category"),
            "base_status" => base && base["status"],
            "head_status" => head && head["status"],
            "base_reason" => base && base["reason"],
            "head_reason" => head && head["reason"],
            "base_sha256" => base && base["sha256"],
            "head_sha256" => head && head["sha256"],
            "base_bytes" => base && base["bytes"],
            "head_bytes" => head && head["bytes"]
          }
        end
        rows
      end

      def changed_coverage_blockers(changes, base_inventory, head_inventory)
        blockers = []
        changes.each do |change|
          next if change["category"] == "out_of_scope"

          %w[base_status head_status].each do |key|
            status = change[key]
            side = key.start_with?("base") ? "base" : "head"
            reason = change["#{side}_reason"]
            if status == "unparsed"
              blockers << blocker(side, "changed_file_unparsed",
                                  "changed file could not be statically parsed: #{change['path']}",
                                  { "path" => change["path"], "reason" => reason })
            elsif status == "dynamic"
              blockers << blocker(side, "changed_file_dynamic",
                                  "changed file contains dynamic constructs: #{change['path']}",
                                  { "path" => change["path"], "reason" => reason })
            end
          end
        end
        [base_inventory, head_inventory].compact.each do |inventory|
          side = inventory.equal?(base_inventory) ? "base" : "head"
          declaration_paths = changes.map { |row| row["path"] }
          inventory.dig("inventory", "categories").each do |category, entry|
            Array(entry["declarations"]).each do |declaration|
              next unless %w[unparsed dynamic].include?(declaration["status"])
              next unless declaration_paths.include?(declaration["path"])

              blockers << blocker(side, "changed_declaration_dynamic",
                                  "changed #{category} declaration is not fully static: #{declaration['path']}:#{declaration['line']}",
                                  { "path" => declaration["path"], "line" => declaration["line"],
                                    "status" => declaration["status"], "reason" => declaration["reason"] })
            end
          end
        end
        blockers
      end

      def property_mapping_blockers(changes, property_statuses, semantic_checked:)
        blockers = []
        if semantic_checked
          @properties.each do |property|
            next if property_statuses.key?(property.fetch("id"))

            blockers << blocker("head", "property_not_in_contract",
                                "property map id #{property['id'].inspect} is not present in the compared contract",
                                { "property_id" => property["id"] })
          end
        end
        source_changes = changes.select { |row| SOURCE_CATEGORIES.include?(row["category"]) }
        source_changes.each do |change|
          mapped = @properties.any? do |property|
            property.fetch("paths").any? { |pattern| PrCi.path_matches?(change.fetch("path"), pattern) }
          end
          next if mapped

          blockers << blocker("head", "unmapped_changed_source_file",
                              "changed source file has no property mapping: #{change['path']}",
                              { "path" => change["path"], "category" => change["category"] })
        end
        changes.each do |change|
          next unless change["category"] == "out_of_scope"
          next if change["path"] == @contract_path

          extension = File.extname(change["path"]).downcase
          next if SAFE_OUT_OF_SCOPE_EXTENSIONS.include?(extension)

          blockers << blocker("head", "out_of_scope_code_change",
                              "changed out-of-scope file is not statically analyzed or mapped: #{change['path']}",
                              { "path" => change["path"], "category" => change["category"] })
        end
        blockers
      end

      def analyze_semantic_diff(semantic_pr, skip_reason)
        blockers = []
        details = {
          "semantic_change_observed" => false,
          "property_changes" => [],
          "permission_changes" => [],
          "state_changes" => [],
          "effect_changes" => []
        }
        if semantic_pr.nil?
          blockers << blocker("both", "semantic_diff_skipped",
                              skip_reason || "semantic diff did not run", {})
          return [blockers, details]
        end

        comparison = semantic_pr["checkout_comparison"]
        unless comparison.is_a?(Hash) && comparison["status"] == "compared"
          blockers << blocker(
            "both", "checkout_comparison_not_complete",
            "base/head contract checkout comparison did not complete: #{comparison&.dig('failure_class') || 'incomplete'}",
            { "status" => comparison && comparison["status"],
              "failure_class" => comparison && comparison["failure_class"],
              "problems" => Array(comparison && comparison["problems"]) }
          )
        end
        diff = semantic_pr["semantic_diff"] || {}
        diff_status = diff["status"] || semantic_pr["status"]
        if diff_status == "incomparable"
          blockers << blocker("both", "semantic_diff_incomparable",
                              "semantic diff is incomparable; no no-change conclusion is allowed",
                              { "incomparable_changes" => diff["incomparable_changes"] })
        elsif %w[incomplete unknown unsupported timeout].include?(diff_status)
          blockers << blocker("both", "semantic_diff_incomplete",
                              "semantic diff is incomplete: #{diff_status}",
                              { "incomplete_changes" => diff["incomplete_changes"] })
        end
        if semantic_pr["status"].to_s.start_with?("blocked")
          blockers << blocker("both", "semantic_diff_incomplete",
                              "semantic diff PR report is blocked: #{semantic_pr['status']}",
                              { "status" => semantic_pr["status"] })
        end

        details["semantic_change_observed"] = diff_status == "differences_found" ||
                                              semantic_pr["semantic_change_observed"] == true

        property_changes = []
        %w[expressions invariants].each do |section|
          Array(diff[section]).each do |report|
            next if report["status"] == "no_observed_difference"

            property_changes << {
              "property" => report.fetch("id"),
              "section" => section == "expressions" ? "expression" : "invariant",
              "status" => report.fetch("status"),
              "witness_count" => report["witness_count"].to_i,
              "witnesses" => Array(report["witnesses"]),
              "failure_class" => report["failure_class"],
              "error" => report["error"]
            }.compact
            next unless report["status"] == "differences_found"

            Array(report["witnesses"]).each do |witness|
              change = witness["change"]
              next unless PERMISSION_CHANGE_KINDS.include?(change)

              details["permission_changes"] << {
                "property" => report.fetch("id"),
                "section" => section == "expressions" ? "expression" : "invariant",
                "environment" => witness["environment"],
                "old" => witness["old"],
                "new" => witness["new"],
                "change" => change,
                "method" => witness["method"] || report["method"],
                "replay_verified" => replay_confirmed?(semantic_pr, report.fetch("id"), change, witness["environment"])
              }
            end
          end
        end

        operations = diff["operations"] || {}
        unchanged_operations = {}
        Array(operations["differences"]).each do |row|
          id = row["operation"]
          next if row["change"] == "unchanged"

          unchanged_operations[id] = true
          property_changes << {
            "property" => id,
            "section" => "operation",
            "status" => operation_change_status(row["change"]),
            "change" => row["change"],
            "environment" => row["environment"],
            "old_updates" => row["old_updates"],
            "new_updates" => row["new_updates"],
            "witness" => row["witness"],
            "action" => row["action"]
          }.compact
          if PERMISSION_CHANGE_KINDS.include?(row["change"])
            environment = row["environment"] || row.dig("witness", "environment")
            details["permission_changes"] << {
              "property" => id,
              "section" => "operation",
              "environment" => environment,
              "old" => row["old"],
              "new" => row["new"],
              "change" => row["change"],
              "action" => row["action"],
              "replay_verified" => replay_confirmed?(semantic_pr, id, row["change"], environment)
            }
          end
          if STATE_CHANGE_KINDS.include?(row["change"])
            details["state_changes"] << operation_change_row(row, false)
          end
          if EFFECT_CHANGE_KINDS.include?(row["change"])
            environment = row["environment"] || { "property" => id, "change" => row["change"] }
            details["effect_changes"] << operation_change_row(row, true).merge(
              "replay_verified" => row["change"] == "state_update_changed" &&
                                   replay_confirmed?(semantic_pr, id, row["change"], environment)
            )
          end
        end
        Array(operations["operations_only_old"]).each do |id|
          property_changes << { "property" => id, "section" => "operation", "status" => "differences_found",
                                "change" => "operability_removed" }
          details["state_changes"] << { "property" => id, "section" => "operation",
                                        "change" => "operability_removed", "old" => id, "new" => nil }
        end
        Array(operations["operations_only_new"]).each do |id|
          property_changes << { "property" => id, "section" => "operation", "status" => "differences_found",
                                "change" => "operability_added" }
          details["state_changes"] << { "property" => id, "section" => "operation",
                                        "change" => "operability_added", "old" => nil, "new" => id }
        end
        Array(diff["incomparable_changes"]).each do |issue|
          id = issue["id"] || issue.dig("report", "id")
          next unless id

          property_changes << { "property" => id, "section" => issue["section"] || "unknown",
                                "status" => "incomparable", "reason" => issue["reason"] }
        end
        Array(diff["incomplete_changes"]).each do |issue|
          id = issue["id"] || issue.dig("report", "id")
          next unless id

          property_changes << { "property" => id, "section" => issue["section"] || "unknown",
                                "status" => issue["status"] || "incomplete",
                                "reason" => issue["reason"] }
        end
        details["property_changes"] = property_changes
        [blockers, details]
      end

      def operation_change_row(row, include_updates)
        result = {
          "property" => row["operation"],
          "section" => "operation",
          "change" => row["change"],
          "environment" => row["environment"],
          "action" => row["action"]
        }
        %w[old_from new_from old_to new_to old new reason outcome].each do |key|
          result[key] = row[key] if row.key?(key)
        end
        if include_updates
          result["old_updates"] = row["old_updates"]
          result["new_updates"] = row["new_updates"]
          result["witness"] = row["witness"]
        end
        result.compact
      end

      def operation_change_status(change)
        case change
        when "incomparable" then "incomparable"
        when "incomplete", "guard_unavailable", "state_update_unverifiable", "evaluation_error" then "incomplete"
        else "differences_found"
        end
      end

      def replay_confirmed?(semantic_pr, id, change, environment)
        Array(semantic_pr["implementation_confirmed_differences"]).any? do |item|
          next false unless item["replay_verified"] == true && item["change"] == change
          next false unless item["expression"] == id || item["operation"] == id
          next false unless item["environment"] == environment

          true
        end
      end

      def collect_property_statuses(semantic_pr)
        statuses = {}
        kinds = {}
        counts = Hash.new(0)
        return [statuses, kinds, counts] if semantic_pr.nil?

        diff = semantic_pr["semantic_diff"] || {}
        %w[expressions invariants].each do |section|
          kind = section == "expressions" ? "expression" : "invariant"
          Array(diff[section]).each do |report|
            id = report["id"]
            next if id.nil?

            kinds[id] ||= kind
            statuses[id] = merge_status(statuses[id], report["status"].to_s)
            counts[id] += [report["witness_count"].to_i, 1].max if report["status"] == "differences_found"
          end
        end
        operations = diff["operations"] || {}
        Array(operations["differences"]).each do |row|
          id = row["operation"]
          next if id.nil?

          kinds[id] ||= "operation"
          status = row["change"] == "unchanged" ? "no_observed_difference" : operation_change_status(row["change"])
          statuses[id] = merge_status(statuses[id], status)
          counts[id] += 1 unless row["change"] == "unchanged"
        end
        Array(operations["operations_only_old"]).each do |id|
          kinds[id] ||= "operation"
          statuses[id] = merge_status(statuses[id], "differences_found")
          counts[id] += 1
        end
        Array(operations["operations_only_new"]).each do |id|
          kinds[id] ||= "operation"
          statuses[id] = merge_status(statuses[id], "differences_found")
          counts[id] += 1
        end
        Array(diff["incomparable_changes"]).each do |issue|
          id = issue["id"] || issue.dig("report", "id")
          next if id.nil?

          kinds[id] ||= issue["section"].to_s.sub(/s\z/, "")
          statuses[id] = merge_status(statuses[id], "incomparable")
          counts[id] += 1
        end
        Array(diff["incomplete_changes"]).each do |issue|
          id = issue["id"] || issue.dig("report", "id")
          next if id.nil?

          kinds[id] ||= issue["section"].to_s.sub(/s\z/, "")
          statuses[id] = merge_status(statuses[id], "incomplete")
          counts[id] += 1
        end
        [statuses, kinds, counts]
      end

      def merge_status(left, right)
        rank = {
          "incomparable" => 5, "incomplete" => 4, "unknown" => 4, "unsupported" => 4,
          "timeout" => 4, "differences_found" => 3, "no_observed_difference" => 2
        }
        return right if left.nil?

        rank.fetch(right, 1) > rank.fetch(left, 0) ? right : left
      end

      def build_affected_properties(changes, property_statuses, property_kinds, property_change_counts, semantic_pr)
        rows = []
        @properties.each do |property|
          matched = changes.select do |change|
            property.fetch("paths").any? { |pattern| PrCi.path_matches?(change.fetch("path"), pattern) }
          end.map { |change| change.fetch("path") }
          next if matched.empty?

          id = property.fetch("id")
          rows << {
            "id" => id,
            "kind" => property["kind"] || property_kinds[id] || "property",
            "mapping_status" => "mapped_by_changed_paths",
            "changed_paths" => matched,
            "semantic_status" => property_statuses[id] || "not_in_contract",
            "change_count" => property_change_counts[id].to_i
          }
        end
        semantic_pr_changed_ids(semantic_pr).each do |id|
          next if rows.any? { |row| row["id"] == id }

          rows << {
            "id" => id,
            "kind" => property_kinds[id] || "property",
            "mapping_status" => "semantic_diff_only",
            "changed_paths" => [],
            "semantic_status" => property_statuses[id] || "differences_found",
            "change_count" => property_change_counts[id].to_i
          }
        end
        rows.sort_by { |row| row.fetch("id").to_s }
      end

      def semantic_pr_changed_ids(semantic_pr)
        return [] if semantic_pr.nil?

        statuses, = collect_property_statuses(semantic_pr)
        statuses.select { |_id, status| %w[differences_found incomparable incomplete unknown unsupported timeout].include?(status) }.keys
      end

      def normalized_dependencies(semantic_pr)
        if semantic_pr && semantic_pr["dependencies"].is_a?(Array)
          return semantic_pr["dependencies"].map do |row|
            copy = row.dup
            copy["verified"] = copy["verified"] == true
            copy["status"] = copy["verified"] ? "verified" : "unverified"
            copy
          end
        end
        @dependencies.map do |row|
          copy = row.dup
          copy["verified"] = copy["verified"] == true
          copy["status"] = copy["verified"] ? "verified" : "unverified"
          copy
        end
      end

      def dependency_change_paths(changes)
        lockfiles = changes.select { |row| row["category"] == "lockfile" }.map { |row| row.fetch("path") }
        explicit_paths = @dependencies.map { |row| row["path"] }.compact
        dependency_paths = changes.select do |row|
          row["category"] == "lockfile" || explicit_paths.include?(row["path"])
        end.map { |row| row.fetch("path") }
        [dependency_paths.uniq.sort, lockfiles.uniq.sort]
      end

      def implicit_unverified_dependencies(changed_dependency_paths, dependency_rows)
        changed_dependency_paths.filter_map do |path|
          covered = dependency_rows.any? do |row|
            row["verified"] == true && (row["path"] == path || row["id"] == "lockfile:#{path}")
          end
          next if covered

          {
            "id" => "lockfile:#{path}",
            "path" => path,
            "verified" => false,
            "status" => "unverified",
            "source" => "changed_dependency_without_verified_record",
            "reason" => "dependency artifact changed but no matching verified dependency record was supplied"
          }
        end
      end

      def build_gates(base_inventory, head_inventory, semantic_pr, blockers,
                      unverified_dependencies)
        computed_rows = []
        inventory_blockers = blockers.select { |row| CHECKOUT_BLOCKER_CODES.include?(row["code"]) }
        inventory_ok = base_inventory && head_inventory && inventory_blockers.empty?
        computed_rows << gate_row(
          "inventory", "computed", inventory_ok ? "passed" : "failed",
          inventory_ok ? "both base and head checkouts are static, clean, versioned, and separate" :
                         inventory_blockers.map { |row| row["code"] }.uniq.join(", ")
        )
        semantic_blockers = blockers.select { |row| SEMANTIC_BLOCKER_CODES.include?(row["code"]) }
        comparison = semantic_pr && semantic_pr["checkout_comparison"]
        semantic_ok = semantic_pr && comparison && comparison["status"] == "compared" &&
                      semantic_blockers.empty?
        computed_rows << gate_row(
          "semantic_diff", "computed", semantic_ok ? "passed" : "failed",
          semantic_ok ? "base/head contract comparison completed without incomplete/incomparable layers" :
                        (semantic_blockers.map { |row| row["code"] }.uniq.join(", ").then { |v| v.empty? ? "semantic diff did not complete" : v })
        )
        coverage_blockers = blockers.select { |row| COVERAGE_BLOCKER_CODES.include?(row["code"]) }
        coverage_ok = coverage_blockers.empty? && base_inventory && head_inventory
        coverage_reason = if coverage_ok
          "changed source files are statically analyzed and mapped to contract properties"
        elsif coverage_blockers.any?
          coverage_blockers.map { |row| row["code"] }.uniq.join(", ")
        else
          "inventory unavailable; change coverage was not established"
        end
        computed_rows << gate_row(
          "change_coverage", "computed", coverage_ok ? "passed" : "failed",
          coverage_reason
        )
        dependency_ok = unverified_dependencies.empty?
        computed_rows << gate_row(
          "dependency_verification", "computed", dependency_ok ? "passed" : "failed",
          dependency_ok ? "no unverified dependencies or unverified changed dependency artifacts" :
                          "#{unverified_dependencies.length} unverified dependency record(s)"
        )

        supplied = @supplied_gates.map { |spec| verify_supplied_gate(spec) }
        computed_ids = computed_rows.map { |row| row.fetch("id") }
        # Computed gates are authoritative and cannot be overridden by input.
        supplied = supplied.reject { |row| computed_ids.include?(row.fetch("id")) }
        rows_by_id = {}
        (computed_rows + supplied).each { |row| rows_by_id[row.fetch("id")] = row }

        required = @required_gates.uniq.sort
        required.each do |id|
          next if rows_by_id.key?(id)

          rows_by_id[id] = {
            "id" => id, "source" => "required", "status" => "missing",
            "reason" => "required gate was not supplied with verifiable evidence",
            "evidence_verified" => false
          }
        end
        rows = rows_by_id.values.sort_by { |row| [required.include?(row["id"]) ? 0 : 1, row["id"]] }
        required_rows = required.map { |id| rows_by_id.fetch(id) }
        missing = required_rows.select { |row| row["status"] == "missing" }.map { |row| row["id"] }
        unverified = required_rows.select { |row| row["status"] == "unverified" }.map { |row| row["id"] }
        failed = required_rows.reject { |row| row["status"] == "passed" }.map { |row| row["id"] }
        {
          "required_ids" => required,
          "rows" => rows,
          "all_required_passed" => failed.empty?,
          "missing_required_gate_ids" => missing,
          "unverified_required_gate_ids" => unverified,
          "failed_required_gate_ids" => failed
        }
      end

      def gate_row(id, source, status, reason, extra = {})
        text = reason.to_s.strip
        text = "gate status is #{status}" if text.empty?
        {
          "id" => id, "source" => source, "status" => status, "reason" => text,
          "evidence_verified" => source == "computed" ? true : false
        }.merge(extra)
      end

      def verify_supplied_gate(spec)
        id = spec.fetch("id")
        status = spec.fetch("status")
        unless %w[passed failed not_run unknown timeout skipped unverified].include?(status)
          return gate_row(id, "supplied", "unknown", "unknown supplied gate status #{status.inspect}",
                          { "evidence_verified" => false })
        end
        return gate_row(id, "supplied", status, "supplied gate did not pass", { "evidence_verified" => false }) unless status == "passed"

        evidence_file = spec["evidence_file"]
        declared = spec["evidence_sha256"].to_s
        unless evidence_file.is_a?(String) && !evidence_file.strip.empty?
          return gate_row(id, "supplied", "unverified",
                          "supplied passed gate has no evidence_file; self-declaration is not accepted",
                          { "evidence_verified" => false })
        end
        unless declared.match?(/\A[0-9a-f]{64}\z/)
          return gate_row(id, "supplied", "unverified",
                          "supplied passed gate has no valid evidence_sha256",
                          { "evidence_verified" => false })
        end
        path = File.expand_path(evidence_file, @supplied_gates_base_dir)
        unless File.file?(path)
          return gate_row(id, "supplied", "unverified",
                          "supplied gate evidence file is missing", { "evidence_verified" => false })
        end
        actual = Digest::SHA256.file(path).hexdigest
        unless actual == declared
          return gate_row(id, "supplied", "unverified",
                          "supplied gate evidence digest mismatch",
                          { "evidence_verified" => false, "evidence_file" => path,
                            "declared_evidence_sha256" => declared, "actual_evidence_sha256" => actual })
        end
        gate_row(
          id, "supplied", "passed", "supplied gate evidence digest matched",
          { "evidence_verified" => true, "evidence_file" => path, "evidence_sha256" => actual }
        )
      end

      def reproduction_commands(semantic_details)
        commands = []
        semantic_command = [
          "ruby", "tools/semantic_diff.rb",
          "--base-checkout", "<BASE_CHECKOUT>",
          "--head-checkout", "<HEAD_CHECKOUT>",
          "--contract", @contract_path,
          "--domains-file", "<DOMAINS_FILE>",
          "--pr-report"
        ]
        commands << {
          "id" => "rerun_semantic_diff",
          "source" => "generated",
          "purpose" => "reproduce contract property, permission, state, and effect differences between base and head",
          "command" => semantic_command
        }
        rerun = [
          "ruby", "tools/rails_pr_ci.rb", "verify",
          "--base-checkout", "<BASE_CHECKOUT>",
          "--head-checkout", "<HEAD_CHECKOUT>",
          "--workspace", "<WORKSPACE>",
          "--contract", @contract_path
        ]
        rerun << "--input" << "<PR_CI_INPUT>" if @input_path
        rerun << "--domains" << "<DOMAINS_FILE>" if @domains_file_for_command && !@input_path
        rerun << "--properties" << "<PROPERTIES_FILE>" if !@properties.empty? && !@input_path
        commands << {
          "id" => "rerun_pr_ci",
          "source" => "generated",
          "purpose" => "reproduce the complete PR verification report and gate decision",
          "command" => rerun
        }
        changes = semantic_details.fetch("permission_changes") +
                  semantic_details.fetch("state_changes") +
                  semantic_details.fetch("effect_changes")
        changes.each_with_index do |change, index|
          commands << {
            "id" => "inspect_change_#{index + 1}",
            "source" => "generated",
            "purpose" => "inspect #{change['change']} on property #{change['property']} with the semantic diff report",
            "command" => semantic_command
          }
        end
        commands.concat(@input_reproduction_commands)
        commands
      end

      def checkout_report(root, inventory, error, expected_revision)
        repository = inventory ? inventory.fetch("repository") : {}
        {
          "root" => root,
          "revision" => repository["commit"],
          "revision_requested" => expected_revision,
          "revision_verified" => expected_revision ? repository["commit"] == expected_revision : nil,
          "git_repository" => repository["git_repository"],
          "commit_status" => repository["commit_status"],
          "dirty" => repository["dirty"],
          "dirty_state" => repository["dirty_state"],
          "dirty_entry_count" => repository["dirty_entry_count"],
          "inventory_status" => inventory ? inventory["status"] : "rejected",
          "inventory_error" => error,
          "denominators" => inventory && inventory.dig("denominators", "display"),
          "input_manifest_sha256" => inventory && inventory["input_manifest_sha256"]
        }
      end

      def inventory_summary(inventory, error)
        return { "status" => "rejected", "error" => error } if inventory.nil?

        {
          "status" => inventory["status"],
          "mode" => inventory["mode"],
          "denominators" => inventory["denominators"],
          "safety" => inventory["safety"],
          "limitations" => inventory["limitations"]
        }
      end

      def tool_versions(base_inventory, head_inventory)
        base_tools = base_inventory&.dig("tool", "tool_versions") || {}
        head_tools = head_inventory&.dig("tool", "tool_versions") || {}
        git = base_tools["git"] || head_tools["git"] || "unavailable"
        {
          "ruby" => RUBY_VERSION,
          "prism" => base_tools["prism"] || head_tools["prism"] || "unavailable",
          "rbs" => base_tools["rbs"] || head_tools["rbs"] || "unavailable",
          "git" => git
        }
      end

      def change_counts(changes)
        {
          "total" => changes.length,
          "added" => changes.count { |row| row["change_type"] == "added" },
          "removed" => changes.count { |row| row["change_type"] == "removed" },
          "modified" => changes.count { |row| row["change_type"] == "modified" },
          "source" => changes.count { |row| SOURCE_CATEGORIES.include?(row["category"]) },
          "out_of_scope" => changes.count { |row| row["category"] == "out_of_scope" },
          "lockfile" => changes.count { |row| row["category"] == "lockfile" }
        }
      end

      def deduplicate_blockers(blockers)
        seen = {}
        blockers.each_with_object([]) do |row, memo|
          key = [row["side"], row["code"], row.dig("details", "path"), row.dig("details", "line"), row["message"]]
          next if seen[key]

          seen[key] = true
          memo << row
        end.sort_by { |row| [row["side"].to_s, row["code"].to_s, row.dig("details", "path").to_s, row.dig("details", "line").to_i] }
      end

      def build_anonymous_summary(report)
        changes = report.fetch("changed_files")
        counts = {
          "changed_files" => changes.length,
          "added_files" => changes.count { |row| row["change_type"] == "added" },
          "removed_files" => changes.count { |row| row["change_type"] == "removed" },
          "modified_files" => changes.count { |row| row["change_type"] == "modified" },
          "changed_source_files" => changes.count { |row| SOURCE_CATEGORIES.include?(row["category"]) },
          "changed_out_of_scope_files" => changes.count { |row| row["category"] == "out_of_scope" },
          "changed_lockfiles" => changes.count { |row| row["category"] == "lockfile" },
          "affected_properties" => report.fetch("affected_properties").length,
          "changed_property_count" => report.fetch("affected_properties").count do |row|
            row["semantic_status"] != "no_observed_difference" && row["semantic_status"] != "not_in_contract"
          end,
          "permission_changes" => report.fetch("permission_changes").length,
          "allow_to_deny" => report.fetch("permission_changes").count { |row| row["change"] == "allow_to_deny" },
          "deny_to_allow" => report.fetch("permission_changes").count { |row| row["change"] == "deny_to_allow" },
          "state_changes" => report.fetch("state_changes").length,
          "effect_changes" => report.fetch("effect_changes").length,
          "verified_dependencies" => report.fetch("dependencies").count { |row| row["verified"] == true },
          "unverified_dependencies" => report.fetch("unverified_dependencies").length,
          "analysis_blockers" => report.fetch("analysis_blockers").length,
          "reproduction_commands" => report.fetch("reproduction_commands").length,
          "required_gates" => report.dig("gates", "required_ids").length,
          "passed_required_gates" => report.dig("gates", "required_ids").count do |id|
            row = report.dig("gates", "rows").find { |item| item["id"] == id }
            row && row["status"] == "passed"
          end
        }
        counts["failed_required_gates"] = counts["required_gates"] - counts["passed_required_gates"]
        {
          "schema_version" => 1,
          "kind" => ANONYMOUS_KIND,
          "issue" => ISSUE,
          "task" => TASK,
          "feature" => FEATURE,
          "tool" => {
            "name" => "rails_formal_pr_ci",
            "version" => VERSION
          },
          "status" => report.fetch("status"),
          "classification" => report.fetch("classification"),
          "merge_safe" => report.fetch("merge_safe"),
          "gate_decision" => report.fetch("gate_decision"),
          "proof_status" => "not_proved",
          "analysis_complete" => report.fetch("analysis_blockers").empty? &&
                                 report.fetch("classification") != "analysis_incomplete",
          "permission_change_observed" => report.fetch("permission_changes").any?,
          "state_or_effect_change_observed" => report.fetch("state_changes").any? ||
                                                report.fetch("effect_changes").any?,
          "dependency_change" => report.fetch("dependency_change"),
          "all_required_gates_passed" => report.dig("gates", "all_required_passed"),
          "unverified_dependencies_present" => report.fetch("unverified_dependencies").any?,
          "counts" => counts,
          "limitations" => [
            "Anonymous aggregate only: repository names, paths, commits, property identifiers, dependency identifiers, and commands are intentionally omitted.",
            "Bounded static comparison only; merge_safe is not a universal proof and does not establish whole-program equivalence.",
            "Counts describe observed supplied inputs and gates, not customer data or runtime behavior."
          ]
        }
      end
    end

    def path_matches?(path, pattern)
      return path == pattern unless pattern.match?(/[?*\[]/)

      File.fnmatch?(pattern, path, File::FNM_PATHNAME | File::FNM_EXTGLOB)
    end
  end
end
