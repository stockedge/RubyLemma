# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "prism"
require "time"

require_relative "evidence"
require_relative "evidence_audit"
require_relative "evidence_independent_verifier"
require_relative "governance"
require_relative "validation"

module RailsFormal
  # Issue #13 RF13.W3: connect the Evidence IR bundle to an independent
  # checked-in source-span/connection expectation and expose denominator data
  # for Issue #198 while keeping every unsupported or uninterpreted item
  # visible.
  module EvidenceConnection
    VERSION = "1.0.0"
    KIND = "rails_formal_evidence_connection"
    EXPECTATIONS_KIND = "rails_formal_evidence_connection_expectations"
    ENGINE_ROOT = File.expand_path("../..", __dir__)
    EXPECTATIONS_PATH = File.join(ENGINE_ROOT, "rails_formal/assurance/rf13_w3_evidence_connection_expectations.json")
    RELATED_ISSUES = %w[#198 #84 #95].freeze
    CRITERIA = %w[RF13.W1 RF13.W2 RF13.W3 RF.13.C1].freeze
    EVIDENCE_CRITERIA = %w[13.R1 13.R2 13.R3 13.R4 13.R5].freeze
    EDGE_RELATIONS = %w[route_target source_reference model_table].freeze

    class InvalidInput < ArgumentError; end

    module_function

    def normalize_path(path)
      EvidenceIndependentVerifier.normalize_relative_path(path.to_s)
    end

    def relative_path?(path)
      path.is_a?(String) && !path.empty? && !path.start_with?("/", "\\") &&
        !path.match?(/\A[A-Za-z]:/) && !path.split(/[\\\/]/).include?("..")
    end

    def load_expectations(path = EXPECTATIONS_PATH)
      raw = File.binread(File.expand_path(path.to_s))
      document = JSON.parse(raw)
      validate_expectations!(document)
      [document, Digest::SHA256.hexdigest(raw)]
    rescue Errno::ENOENT, Errno::EACCES => error
      raise InvalidInput, "expectations file cannot be read: #{error.class}"
    rescue JSON::ParserError => error
      raise InvalidInput, "expectations JSON is invalid: #{error.message}"
    end

    def validate_expectations!(document)
      raise InvalidInput, "expectations must be an object" unless document.is_a?(Hash)
      raise InvalidInput, "expectations schema_version must be 1" unless document["schema_version"] == 1
      raise InvalidInput, "expectations kind is invalid" unless document["kind"] == EXPECTATIONS_KIND

      %w[issue task feature].each do |key|
        value = document[key]
        raise InvalidInput, "expectations #{key} must be a nonempty string" unless value.is_a?(String) && !value.strip.empty?
      end

      scope = document.fetch("scope")
      raise InvalidInput, "expectations scope must be an object" unless scope.is_a?(Hash)
      includes = scope.fetch("include")
      unless includes.is_a?(Array) && !includes.empty? && includes.all? { |item| item.is_a?(String) && !item.empty? }
        raise InvalidInput, "expectations scope.include must be a nonempty string array"
      end
      %w[exclude].each do |key|
        next unless scope.key?(key)

        values = scope[key]
        raise InvalidInput, "expectations scope.#{key} must be an array" unless values.is_a?(Array)
      end

      expected_files = document.fetch("expected_files")
      unless expected_files.is_a?(Array) && !expected_files.empty? &&
             expected_files.all? { |path| relative_path?(path) } && expected_files.uniq == expected_files
        raise InvalidInput, "expected_files must be unique repository-relative paths"
      end

      required_classes = Array(document["required_source_classes"])
      unknown_classes = required_classes - RailsFormal::SOURCE_CLASSES
      raise InvalidInput, "unknown required source classes: #{unknown_classes.join(', ')}" unless unknown_classes.empty?

      chain = document.fetch("chain")
      raise InvalidInput, "expectations chain must be an object" unless chain.is_a?(Hash)
      roles = chain.fetch("roles")
      unless roles.is_a?(Array) && !roles.empty? && roles.all? { |role| role.is_a?(Hash) }
        raise InvalidInput, "expectations chain.roles must be a nonempty array"
      end
      role_ids = roles.map { |role| role["id"] }
      raise InvalidInput, "chain role IDs must be unique nonempty strings" unless
        role_ids.all? { |id| id.is_a?(String) && !id.empty? } && role_ids.uniq == role_ids
      roles.each do |role|
        %w[id role path pattern expected_kind symbol].each do |key|
          value = role[key]
          raise InvalidInput, "chain role #{role['id'].inspect} #{key} must be a nonempty string" unless
            value.is_a?(String) && !value.empty?
        end
        raise InvalidInput, "chain role #{role['id']} path must be repository relative" unless relative_path?(role["path"])
        compile_pattern!(role["pattern"], "chain role #{role['id']}")
        %w[expected_line].each do |key|
          next unless role.key?(key)

          value = role[key]
          raise InvalidInput, "chain role #{role['id']} #{key} must be a positive integer" unless
            value.is_a?(Integer) && value.positive?
        end
        next unless role.key?("expected_column")

        value = role["expected_column"]
        raise InvalidInput, "chain role #{role['id']} expected_column must be a nonnegative integer" unless
          value.is_a?(Integer) && value >= 0
        raise InvalidInput, "chain role #{role['id']} evidence_data must be an object" if role.key?("evidence_data") && !role["evidence_data"].is_a?(Hash)
      end

      edges = chain.fetch("edges")
      unless edges.is_a?(Array) && !edges.empty? && edges.all? { |edge| edge.is_a?(Hash) }
        raise InvalidInput, "expectations chain.edges must be a nonempty array"
      end
      edge_ids = edges.map { |edge| edge["id"] }
      raise InvalidInput, "chain edge IDs must be unique nonempty strings" unless
        edge_ids.all? { |id| id.is_a?(String) && !id.empty? } && edge_ids.uniq == edge_ids
      edges.each do |edge|
        unless role_ids.include?(edge["from"]) && role_ids.include?(edge["to"])
          raise InvalidInput, "chain edge #{edge['id']} references an unknown role"
        end
        raise InvalidInput, "chain edge #{edge['id']} has unknown relation" unless EDGE_RELATIONS.include?(edge["relation"])

        required = case edge["relation"]
                   when "route_target" then %w[target controller action]
                   when "source_reference" then %w[reference]
                   when "model_table" then %w[reference model_path model_pattern table]
                   end
        required.each do |key|
          value = edge[key]
          raise InvalidInput, "chain edge #{edge['id']} #{key} must be a nonempty string" unless
            value.is_a?(String) && !value.empty?
        end
        compile_pattern!(edge["model_pattern"], "chain edge #{edge['id']}") if edge["relation"] == "model_table"
        raise InvalidInput, "chain edge #{edge['id']} model_path must be repository relative" if
          edge["relation"] == "model_table" && !relative_path?(edge["model_path"])
      end

      helper_references = document.dig("helper_resolution", "references")
      unless helper_references.is_a?(Array) && !helper_references.empty? &&
             helper_references.all? { |entry| entry.is_a?(Hash) }
        raise InvalidInput, "expectations helper_resolution.references must be a nonempty array"
      end
      reference_ids = helper_references.map { |entry| entry["id"] }
      raise InvalidInput, "helper reference IDs must be unique nonempty strings" unless
        reference_ids.all? { |id| id.is_a?(String) && !id.empty? } && reference_ids.uniq == reference_ids
      helper_references.each do |entry|
        caller_spec = entry["caller"]
        helper_spec = entry["helper"]
        raise InvalidInput, "helper reference #{entry['id']} caller must be an object" unless caller_spec.is_a?(Hash)
        raise InvalidInput, "helper reference #{entry['id']} helper must be an object" unless helper_spec.is_a?(Hash)

        %w[path pattern].each do |key|
          value = caller_spec[key]
          raise InvalidInput, "helper reference #{entry['id']} caller #{key} is required" unless
            value.is_a?(String) && !value.empty?
        end
        raise InvalidInput, "helper reference #{entry['id']} caller path must be repository relative" unless
          relative_path?(caller_spec["path"])
        compile_pattern!(caller_spec["pattern"], "helper reference #{entry['id']} caller")

        %w[path module module_pattern method method_pattern].each do |key|
          value = helper_spec[key]
          raise InvalidInput, "helper reference #{entry['id']} helper #{key} is required" unless
            value.is_a?(String) && !value.empty?
        end
        raise InvalidInput, "helper reference #{entry['id']} helper path must be repository relative" unless
          relative_path?(helper_spec["path"])
        compile_pattern!(helper_spec["module_pattern"], "helper reference #{entry['id']} module")
        compile_pattern!(helper_spec["method_pattern"], "helper reference #{entry['id']} method")
      end
      document
    rescue KeyError => error
      raise InvalidInput, "expectations document is missing #{error.message}"
    end

    def compile_pattern!(pattern, label)
      Regexp.new(pattern.to_s)
    rescue RegexpError => error
      raise InvalidInput, "#{label} has an invalid pattern: #{error.message}"
    end

    # Verify a fresh extraction or an existing evidence bundle against the
    # independent connection expectations. Never mutates the input document.
    def verify(root:, expectations_path: EXPECTATIONS_PATH, evidence_document: nil,
               repository: nil, evidence_output: nil, command: [], timeout: 120,
               verify_git: :auto, verify_git_blobs: true)
      raise InvalidInput, "timeout must be a positive integer" unless timeout.is_a?(Integer) && timeout.positive?

      started_at = Time.now.utc
      started_clock = Process.clock_gettime(Process::CLOCK_MONOTONIC)
      expanded_root = File.expand_path(root.to_s)
      raise InvalidInput, "repository checkout does not exist: #{expanded_root}" unless File.exist?(expanded_root)
      raise InvalidInput, "repository checkout must be a directory: #{expanded_root}" unless File.directory?(expanded_root)

      expectations, expectations_digest = load_expectations(expectations_path)
      scope = expectations.fetch("scope")
      inventory = EvidenceIndependentVerifier.source_inventory(root: expanded_root, scope: scope)
      inventory_files = Array(inventory["files"]).sort_by { |entry| entry.fetch("path") }
      inventory_by_path = inventory_files.to_h { |entry| [normalize_path(entry.fetch("path")), entry] }
      expected_files = expectations.fetch("expected_files").map { |path| normalize_path(path) }.sort
      missing_expected = expected_files - inventory_by_path.keys
      added_files = inventory_by_path.keys - expected_files

      issues = []
      missing_expected.each do |path|
        issues << "expected source file #{path} is missing from the independent source inventory"
      end
      added_files.each do |path|
        issues << "added/unexpected source file #{path} is not in the fixed expectation manifest"
      end

      document =
        if evidence_document
          JSON.parse(JSON.generate(evidence_document))
        else
          RailsFormal::EvidenceExtractor.new(root: expanded_root).extract(inventory_by_path.keys.sort)
        end
      RailsFormal::Validation.evidence!(document)
      bundle_origin = evidence_document ? "provided_evidence_bundle" : "fresh_extraction"

      audit = RailsFormal::EvidenceAudit.audit_evidence(
        document,
        root: expanded_root,
        required_source_classes: Array(expectations["required_source_classes"]),
        independent_inventory: inventory,
        verify_git: verify_git,
        verify_git_blobs: verify_git_blobs
      )
      issues.concat(audit.fetch("issues"))

      repository_commit = document.dig("repository", "commit").to_s.strip
      hash_mismatch_paths = {}
      source_by_path = document.fetch("sources").to_h { |source| [normalize_path(source["path"]), source] }
      expected_files.each do |path|
        inv_entry = inventory_by_path[path]
        source = source_by_path[path]
        next unless inv_entry && source

        next if source["sha256"] == inv_entry["sha256"]

        hash_mismatch_paths[path] = true
        issues << "source #{path} evidence hash differs from the independent inventory (altered hash)"
      end

      role_records, role_issues = verify_chain_roles(
        expectations.dig("chain", "roles"),
        document: document, root: expanded_root, inventory_by_path: inventory_by_path,
        repository_commit: repository_commit, hash_mismatch_paths: hash_mismatch_paths
      )
      issues.concat(role_issues)
      role_by_id = role_records.to_h { |record| [record.fetch("id"), record] }

      edge_records, edge_issues = verify_edges(
        expectations.dig("chain", "edges"),
        role_by_id: role_by_id, document: document, root: expanded_root,
        inventory_by_path: inventory_by_path, repository_commit: repository_commit,
        hash_mismatch_paths: hash_mismatch_paths
      )
      issues.concat(edge_issues)

      helper_records, helper_issues = verify_helpers(
        expectations.dig("helper_resolution", "references"),
        document: document, root: expanded_root, inventory_by_path: inventory_by_path,
        repository_commit: repository_commit, hash_mismatch_paths: hash_mismatch_paths
      )
      issues.concat(helper_issues)

      issues = issues.uniq
      evidence_artifact = write_or_digest_evidence(document, evidence_output, expanded_root)
      audit_denominators = audit.fetch("denominators")
      resolved_roles = role_records.count { |record| record.fetch("status") == "resolved" }
      verified_edges = edge_records.count { |record| record.fetch("status") == "verified" }
      resolved_helpers = helper_records.count { |record| record.fetch("status") == "resolved" }
      unresolved_helpers = helper_records.length - resolved_helpers
      missing_files = (missing_expected | Array(audit.dig("independent_verification", "missing_files"))).uniq

      denominators = {
        "expected_file_denominator" => expected_files.length,
        "independent_file_denominator" => audit_denominators["independent_file_denominator"],
        "submitted_file_count" => audit_denominators["submitted_file_count"],
        "missing_expected_files" => missing_expected.length,
        "missing_files" => missing_files.length,
        "added_files" => added_files.length,
        "hash_mismatches" => hash_mismatch_paths.length,
        "unauthorized_exclusions" => audit_denominators["unauthorized_exclusions"],
        "expected_chain_roles" => role_records.length,
        "resolved_chain_roles" => resolved_roles,
        "unresolved_chain_roles" => role_records.length - resolved_roles,
        "expected_edges" => edge_records.length,
        "verified_edges" => verified_edges,
        "unverified_edges" => edge_records.length - verified_edges,
        "expected_helper_references" => helper_records.length,
        "resolved_helpers" => resolved_helpers,
        "unresolved_helpers" => unresolved_helpers,
        "helpers_with_uninterpreted_semantics" => helper_records.count do |record|
          record["semantic_status"] != "extracted_not_proven"
        end,
        "independent_assertion_denominator" => audit_denominators["independent_assertion_denominator"],
        "extracted_assertions" => audit_denominators["extracted_assertions"],
        "missing_assertions" => audit_denominators["missing_assertions"],
        "misattributed_assertions" => audit_denominators["misattributed_assertions"],
        "unsupported_assertions" => audit_denominators["unsupported_assertions"],
        "dynamic_unknown_assertions" => audit_denominators["dynamic_unknown_assertions"],
        "fragment_mismatches" => audit_denominators["fragment_mismatches"],
        "runtime_observations" => audit_denominators["runtime_observations"],
        "runtime_observation_present" => audit_denominators["runtime_observation_present"],
        "sources" => audit_denominators["sources"],
        "coverage_supported" => audit_denominators["coverage_supported"],
        "coverage_partial" => audit_denominators["coverage_partial"],
        "coverage_unsupported" => audit_denominators["coverage_unsupported"],
        "coverage_failed_closed" => audit_denominators["coverage_failed_closed"],
        "coverage_not_scanned" => audit_denominators["coverage_not_scanned"],
        "unscanned_files" => audit_denominators["unscanned_files"],
        "uninterpreted_constructs" => audit_denominators["uninterpreted_constructs"],
        "unsupported_constructs" => audit_denominators["unsupported_constructs"],
        "target_code_sources" => audit_denominators["target_code_sources"],
        "target_code_lines" => audit_denominators["target_code_lines"],
        "target_code_scanned_lines" => audit_denominators["target_code_scanned_lines"],
        "target_code_unscanned_lines" => audit_denominators["target_code_unscanned_lines"],
        "assertions_with_expected" => audit_denominators["assertions_with_expected"],
        "assertions_with_actual" => audit_denominators["assertions_with_actual"],
        "assertions_preserved_on_failure" => audit_denominators["assertions_preserved_on_failure"],
        "assertions_marked_unsupported" => audit_denominators["assertions_marked_unsupported"]
      }

      status = issues.empty? ? "valid" : "invalid"
      connection_status =
        if status == "valid" && resolved_roles == role_records.length &&
           verified_edges == edge_records.length && unresolved_helpers.zero?
          "verified"
        else
          "unverified"
        end
      exit_code = status == "valid" ? 0 : 1
      completed_at = Time.now.utc
      duration_ms = ((Process.clock_gettime(Process::CLOCK_MONOTONIC) - started_clock) * 1000).round

      evidence_by_kind = document.fetch("evidence").group_by { |item| item.fetch("kind") }.transform_values(&:length)
      coverage_by_status = document.fetch("coverage").group_by { |row| row.fetch("status") }.transform_values(&:length)
      source_rows = expected_files.filter_map do |path|
        inv_entry = inventory_by_path[path]
        { "path" => path, "sha256" => inv_entry && inv_entry["sha256"] }
      end

      source_bindings = {
        "RF13.W1" => {
          "implementation" => "lib/rails_formal/evidence.rb",
          "test" => "test/rf13_w1_rails_inventory_test.rb"
        },
        "RF13.W2" => {
          "implementation" => "lib/rails_formal/evidence_independent_verifier.rb",
          "audit" => "lib/rails_formal/evidence_audit.rb",
          "test" => "test/rf13_w2_evidence_verification_test.rb"
        },
        "RF13.W3" => {
          "implementation" => "lib/rails_formal/evidence_connection.rb",
          "tool" => "tools/evidence_connection.rb",
          "test" => "test/rf13_w3_evidence_connection_test.rb",
          "fixture" => "test/fixtures/rf13_w3/neutral_connection_app",
          "expectations" => "rails_formal/assurance/rf13_w3_evidence_connection_expectations.json"
        }
      }

      unmet = [
        "No Lean theorem or proof binds this static evidence connection to extraction semantics.",
        "No native Rails runtime execution was performed; runtime_observation_present is false.",
        "Uninterpreted method bodies and unsupported constructs remain partial and are not promoted to supported.",
        "Helper resolution checks source-span/evidence presence only; helper behavior semantics remain uninterpreted unless separately proved.",
        "Only the neutral fixture is checked by RF13.W3; external OSS measurements are separate work."
      ]
      unmet << "Chain roles unresolved: #{role_records.reject { |r| r['status'] == 'resolved' }.map { |r| r['id'] }.join(', ')}" if resolved_roles < role_records.length
      unmet << "Edges unverified: #{edge_records.reject { |r| r['status'] == 'verified' }.map { |r| r['id'] }.join(', ')}" if verified_edges < edge_records.length
      unmet << "Unresolved helpers: #{helper_records.select { |r| r['status'] != 'resolved' }.map { |r| r['id'] }.join(', ')}" if unresolved_helpers.positive?

      assumptions = [
        "The checked-in expectation manifest and neutral fixture are independent inputs, not generated from the extractor.",
        "Git commit verification applies when the checkout is a Git repository; non-Git checkouts keep commit verification explicitly unverified.",
        "Source spans bind paths, lines, columns, file SHA-256 digests, and commit strings; they do not prove runtime behavior.",
        "Unsupported/uninterpreted diagnostics are preserved and never counted as supported extraction."
      ]

      report = {
        "schema_version" => 1,
        "kind" => KIND,
        "issue" => "#13",
        "task" => "RF13.W3",
        "feature" => "RF.13.C1",
        "criteria" => CRITERIA,
        "evidence_criteria" => EVIDENCE_CRITERIA,
        "related_issues" => RELATED_ISSUES,
        "bindings" => {
          "targets" => source_bindings,
          "regression_commands" => [
            "ruby -w test/rf13_w1_rails_inventory_test.rb",
            "ruby -w test/rf13_w2_evidence_verification_test.rb",
            "ruby -w test/rf13_w3_evidence_connection_test.rb",
            "ruby -w test/evidence_audit_r1_r5_test.rb"
          ]
        },
        "status" => status,
        "connection_status" => connection_status,
        "extraction_completeness_status" => audit.fetch("completeness_status"),
        "proof_status" => "not_proved",
        "engine_version" => VERSION,
        "tool_versions" => {
          "ruby" => RUBY_DESCRIPTION,
          "prism" => Prism::VERSION,
          "git" => git_version,
          "extractor" => document.fetch("extractor_version"),
          "evidence_connection" => VERSION
        },
        "repository" => {
          "name" => repository.to_s.strip.empty? ? File.basename(expanded_root) : repository.to_s,
          "commit" => repository_commit,
          "commit_verification" => audit.dig("independent_verification", "commit_verification")
        },
        "expectations" => {
          "path" => File.basename(expectations_path.to_s),
          "kind" => expectations.fetch("kind"),
          "issue" => expectations.fetch("issue"),
          "task" => expectations.fetch("task"),
          "feature" => expectations.fetch("feature"),
          "sha256" => expectations_digest,
          "scope" => scope,
          "expected_file_count" => expected_files.length,
          "chain_role_count" => role_records.length,
          "edge_count" => edge_records.length,
          "helper_reference_count" => helper_records.length
        },
        "timeout_seconds" => timeout,
        "execution" => {
          "command" => Array(command).map(&:to_s),
          "exit_code" => exit_code,
          "started_at" => started_at.iso8601,
          "finished_at" => completed_at.iso8601,
          "duration_ms" => duration_ms
        },
        "inputs" => {
          "expectations_sha256" => expectations_digest,
          "expected_files_sha256" => Digest::SHA256.hexdigest(JSON.generate(expected_files)),
          "source_manifest_sha256" => Digest::SHA256.hexdigest(JSON.generate(source_rows)),
          "files" => source_rows
        },
        "artifacts" => {
          "evidence" => evidence_artifact
        },
        "source_files" => {
          "expected" => expected_files,
          "inventory" => inventory_by_path.keys.sort,
          "missing_expected" => missing_expected,
          "added" => added_files,
          "hash_mismatches" => hash_mismatch_paths.keys.sort,
          "unauthorized_exclusions" => inventory.fetch("unauthorized_exclusions")
        },
        "independent_inventory" => {
          "origin" => inventory.fetch("origin"),
          "file_count" => inventory_files.length,
          "excluded_files" => Array(inventory["excluded_files"]).map { |entry| entry["path"] },
          "unauthorized_exclusions" => inventory.fetch("unauthorized_exclusions")
        },
        "chain" => {
          "roles" => role_records,
          "edges" => edge_records
        },
        "helper_resolution" => {
          "references" => helper_records,
          "resolved_helpers" => resolved_helpers,
          "unresolved_helpers" => unresolved_helpers
        },
        "denominators" => denominators,
        "observations" => {
          "mode" => "static_evidence_inspection",
          "evidence_bundle_origin" => bundle_origin,
          "evidence_count" => document.fetch("evidence").length,
          "evidence_by_kind" => evidence_by_kind,
          "coverage_by_status" => coverage_by_status,
          "chain_resolved_roles" => resolved_roles,
          "edges_verified" => verified_edges,
          "helpers_resolved" => resolved_helpers,
          "native_runtime_executed" => false,
          "runtime_observation_present" => audit_denominators["runtime_observation_present"] == true,
          "extracted_assertions" => audit_denominators["extracted_assertions"],
          "independent_assertions" => audit_denominators["independent_assertion_denominator"]
        },
        "audit" => {
          "status" => audit.fetch("status"),
          "completeness_status" => audit.fetch("completeness_status"),
          "issues" => audit.fetch("issues"),
          "denominators" => audit_denominators,
          "source_classes" => audit.fetch("source_classes"),
          "independent_verification_status" => audit.dig("independent_verification", "status"),
          "commit_verification" => audit.dig("independent_verification", "commit_verification"),
          "assertion_inventory_count" => audit.dig("independent_verification", "assertion_inventories")&.length
        },
        "consumer" => {
          "issue" => "#198",
          "task" => "W-RF01.3",
          "feature" => "RF01.C2",
          "provides" => "Denominator counts and verified source-span bindings for the neutral Rails consumer workflow.",
          "denominators" => denominators,
          "source_spans" => role_records.map do |record|
            {
              "id" => record["id"], "role" => record["role"], "path" => record["path"],
              "line" => record.dig("span", "line"), "column" => record.dig("span", "column"),
              "sha256" => record.dig("span", "sha256"), "status" => record["status"],
              "evidence_id" => record["evidence_id"]
            }
          end,
          "unresolved_helpers" => helper_records.select { |record| record["status"] != "resolved" }
        },
        "proof" => {
          "proof_status" => "not_proved",
          "theorems" => [],
          "formal_specification" => "none for RF13.W3 extraction/connection; typed coverage completeness is tracked under 13.R5",
          "assumptions" => assumptions,
          "tcb" => [
            "Ruby runtime and Prism parser",
            "Git command-line tool and filesystem read APIs",
            "RailsFormal evidence extractor",
            "RailsFormal independent verifier and audit"
          ],
          "unmet" => unmet
        },
        "assumptions" => assumptions,
        "limitations" => [
          "Static evidence connection only; target Ruby code is never executed by this tool.",
          "Source spans, hashes, and commit binding do not prove semantic preservation or runtime behavior.",
          "Unresolved helpers and unexpected/missing files fail closed instead of being silently omitted.",
          "Partial/uninterpreted/unsupported extraction remains visible in coverage and denominators."
        ],
        "issues" => issues
      }
      RailsFormal::Validation.evidence_connection!(report)
      [report, exit_code, document]
    end

    def write_or_digest_evidence(document, evidence_output, root)
      if evidence_output
        path = File.expand_path(evidence_output.to_s)
        RailsFormal::Governance.write_json(path, document)
        {
          "path" => portable_path(path, root),
          "sha256" => Digest::SHA256.file(path).hexdigest
        }
      else
        {
          "path" => "in-memory",
          "sha256" => Digest::SHA256.hexdigest(JSON.generate(document))
        }
      end
    end

    def portable_path(path, root)
      expanded_root = File.expand_path(root)
      expanded = File.expand_path(path)
      normalized = expanded.tr("\\", "/")
      normalized_root = expanded_root.tr("\\", "/")
      if normalized.start_with?("#{normalized_root}/")
        normalized.delete_prefix("#{normalized_root}/")
      else
        File.basename(path)
      end
    end

    def git_version
      stdout, _stderr, status = Open3.capture3("git", "--version")
      status.success? ? stdout.strip : "unavailable"
    rescue Errno::ENOENT
      "unavailable"
    end

    def locate_source_span(root, path, pattern, expected_line: nil, expected_column: nil)
      issues = []
      relative = path.to_s
      unless relative_path?(relative)
        return [nil, ["source path #{relative.inspect} is not repository-relative"]]
      end
      expanded = File.expand_path(relative, root)
      if EvidenceIndependentVerifier.path_escapes_root?(expanded, root)
        return [nil, ["source path #{relative} escapes repository root"]]
      end
      if File.symlink?(expanded)
        return [nil, ["source path #{relative} is a symlink and cannot be bound by a static span"]]
      end
      unless File.file?(expanded)
        return [nil, ["expected source file #{relative} is missing"]]
      end

      bytes = File.binread(expanded)
      text = bytes.dup.force_encoding("UTF-8")
      unless text.valid_encoding?
        return [nil, ["source file #{relative} is not valid UTF-8"]]
      end
      regex = pattern.is_a?(Regexp) ? pattern : Regexp.new(pattern.to_s)
      lines = text.lines
      index = lines.index { |line| regex.match?(line.sub(/\r?\n\z/, "")) }
      unless index
        return [nil, ["pattern #{pattern.inspect} was not found in #{relative}"]]
      end
      line_number = index + 1
      line_text = lines[index].sub(/\r?\n\z/, "")
      match = regex.match(line_text)
      column = match.begin(0)
      if expected_line && expected_line != line_number
        issues << "independent span line #{line_number} differs from expected line #{expected_line} for #{relative}"
      end
      if expected_column && expected_column != column
        issues << "independent span column #{column} differs from expected column #{expected_column} for #{relative}"
      end
      [{
        "path" => relative,
        "line" => line_number,
        "column" => column,
        "line_text" => line_text.strip,
        "sha256" => Digest::SHA256.hexdigest(bytes)
      }, issues]
    end

    def verify_chain_roles(roles, document:, root:, inventory_by_path:, repository_commit:, hash_mismatch_paths:)
      records = []
      issues = []
      evidence = document.fetch("evidence")
      roles.each do |role|
        role_issues = []
        pattern = Regexp.new(role.fetch("pattern").to_s)
        span, span_issues = locate_source_span(
          root, role.fetch("path"), pattern,
          expected_line: role["expected_line"], expected_column: role["expected_column"]
        )
        role_issues.concat(span_issues.map { |entry| "chain role #{role['id']}: #{entry}" })
        normalized_path = normalize_path(role.fetch("path"))
        inventory_entry = inventory_by_path[normalized_path]
        if inventory_entry.nil?
          role_issues << "chain role #{role['id']}: #{normalized_path} is missing from the independent source inventory"
        elsif span && inventory_entry["sha256"] != span["sha256"]
          hash_mismatch_paths[normalized_path] = true
          role_issues << "chain role #{role['id']}: #{normalized_path} hash differs from independent inventory (altered hash)"
        end

        selected = nil
        if span
          candidates = evidence.select do |item|
            normalize_path(item.dig("source", "path").to_s) == span["path"] &&
              item["kind"] == role.fetch("expected_kind") &&
              item.dig("source", "line") == span["line"]
          end
          expected_data = role["evidence_data"].is_a?(Hash) ? role["evidence_data"] : {}
          data_candidates = candidates.select do |item|
            data = item["data"].is_a?(Hash) ? item["data"] : {}
            expected_data.all? { |key, value| data[key.to_s] == value }
          end
          selected =
            if role["expected_column"]
              data_candidates.find { |item| item.dig("source", "column") == role["expected_column"] }
            else
              data_candidates.first
            end
          selected ||= data_candidates.first
        end

        if selected.nil?
          role_issues << "chain role #{role['id']} (#{role['role']}) expected #{role['expected_kind']} evidence " \
                         "at #{normalized_path}:#{span && span['line']} was not found"
        else
          validate_evidence_binding(
            selected, span, repository_commit, document.fetch("extractor_version"),
            "chain role #{role['id']}", role_issues, hash_mismatch_paths, inventory_by_path
          )
        end

        records << {
          "id" => role["id"],
          "role" => role["role"],
          "symbol" => role["symbol"],
          "path" => span ? span["path"] : normalized_path,
          "expected" => {
            "kind" => role.fetch("expected_kind"),
            "pattern" => role.fetch("pattern"),
            "expected_line" => role["expected_line"],
            "expected_column" => role["expected_column"],
            "evidence_data" => role["evidence_data"] || {}
          },
          "span" => span && span.merge(
            "commit" => repository_commit,
            "extractor_version" => document.fetch("extractor_version")
          ),
          "status" => role_issues.empty? && !selected.nil? ? "resolved" : "unresolved",
          "evidence_id" => selected && selected["id"],
          "evidence_kind" => selected && selected["kind"],
          "reason" => role_issues.empty? ? nil : role_issues.join("; ")
        }
        issues.concat(role_issues)
      end
      [records, issues]
    end

    def verify_edges(edges, role_by_id:, document:, root:, inventory_by_path:, repository_commit:, hash_mismatch_paths:)
      records = []
      issues = []
      evidence_by_id = document.fetch("evidence").to_h { |item| [item["id"], item] }
      edges.each do |edge|
        edge_issues = []
        from_role = role_by_id[edge["from"]]
        to_role = role_by_id[edge["to"]]
        unless from_role && to_role
          edge_issues << "chain edge #{edge['id']} references unknown role records"
        end
        if from_role && from_role["status"] != "resolved"
          edge_issues << "chain edge #{edge['id']} source role #{edge['from']} is unresolved"
        end
        if to_role && to_role["status"] != "resolved"
          edge_issues << "chain edge #{edge['id']} target role #{edge['to']} is unresolved"
        end

        extra = {}
        if from_role && to_role && edge_issues.empty?
          from_evidence = evidence_by_id[from_role["evidence_id"]]
          from_data = from_evidence && from_evidence["data"].is_a?(Hash) ? from_evidence["data"] : {}
          case edge["relation"]
          when "route_target"
            route_parts = edge["target"].to_s.split("#", 2)
            derived_controller = "#{route_parts[0].to_s.split('_').map(&:capitalize).join}Controller"
            action_name = edge["action"].to_s
            unless route_parts.length == 2 && route_parts[1] == action_name &&
                   derived_controller == edge["controller"] &&
                   "#{route_parts[0]}##{action_name}" == edge["target"]
              edge_issues << "chain edge #{edge['id']} route target #{edge['target'].inspect} does not match #{edge['controller']}##{action_name}"
            end
            unless from_data["target"] == edge["target"] && from_data["controller"] == route_parts[0] &&
                   from_data["action"] == action_name
              edge_issues << "chain edge #{edge['id']} route evidence data does not match target #{edge['target'].inspect}"
            end
            to_line = to_role.dig("span", "line_text").to_s
            unless to_role["symbol"] == "#{edge['controller']}##{action_name}" &&
                   to_line.match?(/\bdef\s+#{Regexp.escape(action_name)}\b/)
              edge_issues << "chain edge #{edge['id']} controller evidence does not define #{edge['controller']}##{action_name}"
            end
            extra["route_target"] = {
              "target" => from_data["target"], "controller" => edge["controller"], "action" => action_name
            }
          when "source_reference"
            reference = edge["reference"].to_s
            ref_span, ref_issues = locate_source_span(root, from_role["path"], Regexp.escape(reference))
            edge_issues.concat(ref_issues.map { |entry| "chain edge #{edge['id']}: #{entry}" })
            if ref_span && from_role.dig("span", "line") && ref_span["line"] < from_role.dig("span", "line")
              edge_issues << "chain edge #{edge['id']} reference #{reference} appears before the source span"
            end
            verify_span_inventory(ref_span, inventory_by_path, hash_mismatch_paths, edge_issues, "chain edge #{edge['id']}")
            unless to_role["symbol"] == reference
              edge_issues << "chain edge #{edge['id']} reference #{reference} does not match target role symbol #{to_role['symbol']}"
            end
            extra["reference_span"] = ref_span
          when "model_table"
            reference = edge["reference"].to_s
            table = edge["table"].to_s
            ref_span, ref_issues = locate_source_span(root, from_role["path"], Regexp.escape(reference))
            edge_issues.concat(ref_issues.map { |entry| "chain edge #{edge['id']}: #{entry}" })
            verify_span_inventory(ref_span, inventory_by_path, hash_mismatch_paths, edge_issues, "chain edge #{edge['id']}")
            table_span, table_issues = locate_source_span(root, from_role["path"], Regexp.escape(table))
            edge_issues.concat(table_issues.map { |entry| "chain edge #{edge['id']}: #{entry}" })
            verify_span_inventory(table_span, inventory_by_path, hash_mismatch_paths, edge_issues, "chain edge #{edge['id']}")
            model_span, model_issues = locate_source_span(root, edge["model_path"], Regexp.new(edge["model_pattern"].to_s))
            edge_issues.concat(model_issues.map { |entry| "chain edge #{edge['id']}: #{entry}" })
            verify_span_inventory(model_span, inventory_by_path, hash_mismatch_paths, edge_issues, "chain edge #{edge['id']}")
            if model_span && !model_span["line_text"].include?(table)
              edge_issues << "chain edge #{edge['id']} model span does not bind table #{table}"
            end
            to_data = evidence_by_id[to_role["evidence_id"]]&.fetch("data", {}) || {}
            unless to_role["symbol"] == table && to_data["table"] == table
              edge_issues << "chain edge #{edge['id']} database role does not resolve table #{table}"
            end
            extra["reference_span"] = ref_span
            extra["policy_table_span"] = table_span
            extra["model_span"] = model_span
            extra["table"] = table
          end
        end

        records << {
          "id" => edge["id"],
          "from" => edge["from"],
          "to" => edge["to"],
          "relation" => edge["relation"],
          "status" => edge_issues.empty? ? "verified" : "unverified",
          "reason" => edge_issues.empty? ? nil : edge_issues.join("; "),
          "evidence" => extra
        }
        issues.concat(edge_issues)
      end
      [records, issues]
    end

    def verify_helpers(references, document:, root:, inventory_by_path:, repository_commit:, hash_mismatch_paths:)
      records = []
      issues = []
      evidence = document.fetch("evidence")
      coverage_by_path = document.fetch("coverage").to_h { |row| [normalize_path(row["source"].to_s), row] }
      references.each do |reference|
        ref_issues = []
        caller_spec = reference.fetch("caller")
        helper_spec = reference.fetch("helper")
        caller_span, caller_issues = locate_source_span(root, caller_spec.fetch("path"), Regexp.new(caller_spec.fetch("pattern").to_s))
        ref_issues.concat(caller_issues.map { |entry| "helper reference #{reference['id']} caller: #{entry}" })
        verify_span_inventory(caller_span, inventory_by_path, hash_mismatch_paths, ref_issues, "helper reference #{reference['id']} caller")

        module_span, module_issues = locate_source_span(root, helper_spec.fetch("path"), Regexp.new(helper_spec.fetch("module_pattern").to_s))
        method_span, method_issues = locate_source_span(root, helper_spec.fetch("path"), Regexp.new(helper_spec.fetch("method_pattern").to_s))
        ref_issues.concat(module_issues.map { |entry| "helper reference #{reference['id']} module: #{entry}" })
        ref_issues.concat(method_issues.map { |entry| "helper reference #{reference['id']} method: #{entry}" })
        verify_span_inventory(module_span, inventory_by_path, hash_mismatch_paths, ref_issues, "helper reference #{reference['id']} module")
        verify_span_inventory(method_span, inventory_by_path, hash_mismatch_paths, ref_issues, "helper reference #{reference['id']} method")

        helper_path = normalize_path(helper_spec.fetch("path"))
        method_name = helper_spec.fetch("method")
        module_name = helper_spec.fetch("module")
        module_evidence =
          if module_span
            evidence.find do |item|
              normalize_path(item.dig("source", "path").to_s) == helper_path &&
                item["kind"] == "helper_module" &&
                item.dig("data", "name") == module_name &&
                item.dig("source", "line") == module_span["line"]
            end
          end
        method_evidence =
          if method_span
            evidence.find do |item|
              normalize_path(item.dig("source", "path").to_s) == helper_path &&
                item["kind"] == "method_source" &&
                item.dig("data", "name") == method_name &&
                item.dig("source", "line") == method_span["line"]
            end
          end
        if module_evidence.nil?
          ref_issues << "helper reference #{reference['id']} module #{module_name} evidence is missing at #{helper_path}:#{module_span && module_span['line']}"
        else
          validate_evidence_binding(
            module_evidence, module_span, repository_commit, document.fetch("extractor_version"),
            "helper reference #{reference['id']} module", ref_issues, hash_mismatch_paths, inventory_by_path
          )
        end
        if method_evidence.nil?
          ref_issues << "helper reference #{reference['id']} method #{method_name} evidence is missing at #{helper_path}:#{method_span && method_span['line']}"
        else
          validate_evidence_binding(
            method_evidence, method_span, repository_commit, document.fetch("extractor_version"),
            "helper reference #{reference['id']} method", ref_issues, hash_mismatch_paths, inventory_by_path
          )
        end

        coverage_row = coverage_by_path[helper_path]
        semantic_status =
          if coverage_row && coverage_row["status"] == "supported" && coverage_row["disposition"] == "extracted"
            "extracted_not_proven"
          else
            "uninterpreted_or_unsupported"
          end
        status = ref_issues.empty? && caller_span && module_span && method_span &&
                 module_evidence && method_evidence ? "resolved" : "unresolved"
        if status == "unresolved"
          summary = "unresolved helper reference #{reference['id']}: #{ref_issues.empty? ? 'binding incomplete' : ref_issues.join('; ')}"
          issues << summary
        end
        ref_issues.each { |issue| issues << issue unless issue.include?("unresolved helper reference") }
        records << {
          "id" => reference["id"],
          "status" => status,
          "caller_span" => caller_span && caller_span.merge("commit" => repository_commit),
          "helper_module_span" => module_span && module_span.merge("commit" => repository_commit),
          "helper_method_span" => method_span && method_span.merge("commit" => repository_commit),
          "helper_module" => module_name,
          "helper_method" => method_name,
          "helper_module_evidence_id" => module_evidence && module_evidence["id"],
          "helper_method_evidence_id" => method_evidence && method_evidence["id"],
          "semantic_status" => semantic_status,
          "coverage_status" => coverage_row && coverage_row["status"],
          "coverage_disposition" => coverage_row && coverage_row["disposition"],
          "reason" => status == "resolved" ? nil : ref_issues.join("; ")
        }
      end
      [records, issues]
    end

    def verify_span_inventory(span, inventory_by_path, hash_mismatch_paths, issues, label)
      return unless span

      normalized = normalize_path(span["path"])
      inv_entry = inventory_by_path[normalized]
      if inv_entry.nil?
        issues << "#{label}: #{normalized} is missing from the independent source inventory"
      elsif inv_entry["sha256"] != span["sha256"]
        hash_mismatch_paths[normalized] = true
        issues << "#{label}: #{normalized} hash differs from independent inventory (altered hash)"
      end
    end

    def validate_evidence_binding(item, span, repository_commit, extractor_version, label, issues, hash_mismatch_paths, inventory_by_path)
      source = item.fetch("source")
      if span
        if normalize_path(source["path"].to_s) != normalize_path(span["path"])
          issues << "#{label}: evidence source path does not match its source span"
        end
        if source["line"] != span["line"]
          issues << "#{label}: evidence line #{source['line']} does not match independent line #{span['line']}"
        end
        if source.key?("column") && !span["column"].nil? && source["column"] != span["column"]
          issues << "#{label}: evidence column #{source['column']} does not match independent column #{span['column']}"
        end
        if source["sha256"] != span["sha256"]
          hash_mismatch_paths[normalize_path(span["path"])] = true
          issues << "#{label}: evidence source hash does not match independent source (altered hash)"
        end
        verify_span_inventory(span, inventory_by_path, hash_mismatch_paths, issues, label)
      end
      if source["commit"].to_s.strip.empty?
        issues << "#{label}: evidence source commit is missing"
      elsif source["commit"] != repository_commit
        issues << "#{label}: evidence source commit does not match repository commit"
      end
      extractor = item.fetch("extractor", {})
      if extractor["name"] != "rails_formal"
        issues << "#{label}: evidence extractor name is invalid"
      end
      if extractor["version"].to_s.strip.empty?
        issues << "#{label}: evidence extractor version is missing"
      elsif extractor["version"] != extractor_version
        issues << "#{label}: evidence extractor version does not match the bundle"
      end
    end
  end
end
