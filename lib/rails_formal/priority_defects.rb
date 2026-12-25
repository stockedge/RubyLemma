# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "rbconfig"
require "time"
require "timeout"
require_relative "validation"
require_relative "trusted_approval"
require_relative "defect_registry"

module RailsFormal
  # W-RF02.2 priority defect classification and independent test catalog.
  #
  # The catalog binds each priority defect class to a feature, a human-approved
  # normative requirement (signed through TrustedApproval), and an independent
  # neutral test file whose content digest is checked. Normative approvals are
  # bound only to requirement content and target properties, never to the fixed
  # implementation source, so a spec cannot silently follow a code change.
  module PriorityDefects
    class InvalidCatalog < ArgumentError; end

    SCHEMA_NAME = "priority-defect-catalog"
    DEFAULT_CATALOG = "rails_formal/defects/priority_classes.json"
    DEFAULT_REVIEWER_KEYS = "test/fixtures/priority_defects/reviewer_keys.json"

    REQUIRED_CLASSES = %w[
      authorization_omission
      tenant_boundary
      scope_null
      boundary_value
      double_approval
      partial_commit_rollback
      retry_duplication
      toctou_race
      callback_job
      cache_invalidation
    ].freeze

    REQUIRED_NEUTRAL_EXAMPLES = {
      "tenant_a_member_updates_tenant_b_record" => "tenant_boundary",
      "concurrent_balance_one_two_requests" => "toctou_race",
      "commit_failure_no_job" => "callback_job",
      "duplicate_idempotency_key_db_update_once" => "retry_duplication"
    }.freeze

    NORMATIVE_PROVENANCE = %w[
      human_requirement stakeholder_requirement regulatory_requirement
    ].freeze
    ALLOWED_PRIORITIES = %w[P0 P1].freeze
    CRITICAL_PRIORITY = "P0"
    MIN_CRITICAL_CLASSES = 6
    IMPLEMENTATION_DERIVED_REASON = /(implementation|fixed code|observed code).{0,80}(deriv|reverse|match|weaken)|to match (the )?(implementation|fixed code)|reverse.?engineer/i

    module_function

    def load_file(path)
      JSON.parse(File.read(path, encoding: "utf-8"))
    rescue JSON::ParserError => error
      raise InvalidCatalog, "invalid priority defect catalog JSON: #{error.message}"
    rescue Errno::ENOENT
      raise InvalidCatalog, "priority defect catalog file not found: #{path}"
    end

    def verify(root:, catalog_path: nil, reviewer_keys_path: nil, reviewer_keys: nil,
               document: nil, now: Time.now.utc, execute: false, command_runner: nil, timeout: 120)
      root = File.expand_path(root)
      document ||= load_file(File.expand_path(catalog_path || DEFAULT_CATALOG, root))
      keys = if reviewer_keys
        reviewer_keys
      else
        key_path = File.expand_path(reviewer_keys_path || DEFAULT_REVIEWER_KEYS, root)
        load_reviewer_keys(key_path)
      end
      verify_document(root: root, document: document, reviewer_keys: keys, now: now,
                      execute: execute, command_runner: command_runner, timeout: timeout)
    end

    def load_reviewer_keys(path)
      JSON.parse(File.read(path, encoding: "utf-8"))
    rescue JSON::ParserError => error
      raise InvalidCatalog, "invalid reviewer keys JSON: #{error.message}"
    rescue Errno::ENOENT
      raise InvalidCatalog, "reviewer keys file not found: #{path}"
    end

    def verify_document(root:, document:, reviewer_keys:, now: Time.now.utc, execute: false,
                        command_runner: nil, timeout: 120)
      root = File.expand_path(root)
      begin
        RailsFormal::Validation.priority_defect_catalog!(document)
      rescue ArgumentError => error
        raise InvalidCatalog, error.message
      end
      raise InvalidCatalog, "timeout must be a positive integer" unless timeout.is_a?(Integer) && timeout.positive?
      raise InvalidCatalog, "reviewer keys must be an object" unless reviewer_keys.is_a?(Hash)
      now = parse_time(now)
      raise InvalidCatalog, "now must be a valid ISO8601 timestamp" unless now

      required = document.fetch("required_defect_classes")
      unless required.sort == REQUIRED_CLASSES.sort
        raise InvalidCatalog,
              "required_defect_classes must list exactly the ten W-RF02.2 classes (got #{required.inspect})"
      end

      ids = {}
      names = {}
      spec_ids = {}
      approval_ids = {}
      test_names = {}
      class_owners = {}
      features_by_id = {}
      entries = document.fetch("features").map do |feature|
        entry = validate_feature!(root, feature, ids: ids, names: names, spec_ids: spec_ids,
                                  approval_ids: approval_ids, test_names: test_names,
                                  class_owners: class_owners, reviewer_keys: reviewer_keys, now: now)
        features_by_id[feature.fetch("id")] = feature
        entry
      end

      missing = REQUIRED_CLASSES - class_owners.keys
      raise InvalidCatalog, "missing required defect classes: #{missing.join(', ')}" unless missing.empty?

      duplicates = class_owners.select { |_klass, owners| owners.length > 1 }
      unless duplicates.empty?
        raise InvalidCatalog,
              "defect classes must be registered by exactly one feature: #{duplicates.keys.join(', ')}"
      end

      critical_classes = entries.select { |entry| entry.fetch("priority") == CRITICAL_PRIORITY }
                                .flat_map { |entry| entry.fetch("defect_classes") }
      if critical_classes.length < MIN_CRITICAL_CLASSES
        raise InvalidCatalog,
              "at least #{MIN_CRITICAL_CLASSES} critical defect classes are required; got #{critical_classes.length}"
      end

      neutral_examples = validate_neutral_examples!(document.fetch("neutral_examples"), features_by_id)
      related_registry = validate_related_registry!(root, features_by_id)

      execution = if execute
        execute_independent_tests!(root, document.fetch("features"), timeout: timeout, command_runner: command_runner)
      else
        { "status" => "not_run",
          "reason" => "catalog verification validates signed normative specs and test bindings; use --execute or the test suite to execute tests" }
      end

      {
        "schema_version" => 1,
        "kind" => "rails_formal_priority_defect_catalog_verification",
        "status" => "validated",
        "catalog_version" => document.fetch("catalog_version"),
        "catalog_sha256" => Digest::SHA256.hexdigest(JSON.generate(document)),
        "source_issue" => document.fetch("source_issue"),
        "task_id" => document.fetch("task_id"),
        "reviewer_key_provenance" => document.fetch("reviewer_key_provenance"),
        "verified_at" => now.utc.iso8601,
        "counts" => {
          "features" => entries.length,
          "defect_classes" => class_owners.length,
          "critical_defect_classes" => critical_classes.length,
          "noncritical_defect_classes" => class_owners.length - critical_classes.length,
          "neutral_examples" => neutral_examples.length,
          "required_neutral_examples" => REQUIRED_NEUTRAL_EXAMPLES.length
        },
        "required_defect_classes" => REQUIRED_CLASSES,
        "critical_defect_classes" => critical_classes.sort,
        "features" => entries,
        "neutral_examples" => neutral_examples,
        "related_defect_registry" => related_registry,
        "independent_test_execution" => execution,
        "limitations" => [
          "Normative approval authentication uses a neutral test-only reviewer key fixture; it records the W-RF02.2 approved specification and is not a production stakeholder signature.",
          "Catalog tests are independent neutral feature tests derived from approved normative requirements; they are not buggy/fixed real-Rails reproductions yet (W-RF02.3).",
          "Feature entries are neutral artificial classifications and are never counted as real OSS defects; real/synthetic/unverified defect entries remain in rails_formal/defects/registry.json."
        ]
      }
    end

    def validate_feature!(root, feature, ids:, names:, spec_ids:, approval_ids:, test_names:,
                          class_owners:, reviewer_keys:, now:)
      id = feature.fetch("id")
      raise InvalidCatalog, "duplicate feature id #{id}" if ids[id]
      ids[id] = true

      name = feature.fetch("name")
      raise InvalidCatalog, "duplicate feature name #{name}" if names[name]
      names[name] = true

      priority = feature.fetch("priority")
      raise InvalidCatalog, "#{id}: unknown priority #{priority.inspect}" unless ALLOWED_PRIORITIES.include?(priority)
      critical = feature.fetch("critical")
      expected_critical = priority == CRITICAL_PRIORITY
      unless critical == expected_critical
        raise InvalidCatalog, "#{id}: critical flag #{critical.inspect} disagrees with priority #{priority.inspect}"
      end

      classes = feature.fetch("defect_classes")
      classes.each do |klass|
        (class_owners[klass] ||= []) << id
      end

      validate_normative_spec!(feature, spec_ids: spec_ids, approval_ids: approval_ids,
                               reviewer_keys: reviewer_keys, now: now)
      test = validate_independent_test!(root, id, feature.fetch("independent_test"))
      test_name = test.fetch("test_name")
      raise InvalidCatalog, "#{id}: duplicate independent test name #{test_name}" if test_names[test_name]
      test_names[test_name] = true

      evidence = feature.fetch("defect_evidence")
      unless evidence["real_defect_counted"] == false
        raise InvalidCatalog, "#{id}: neutral catalog entries cannot count as real defects"
      end

      {
        "id" => id,
        "name" => name,
        "title" => feature.fetch("title"),
        "priority" => priority,
        "critical" => critical,
        "defect_classes" => classes,
        "target_property" => feature.fetch("target_property"),
        "normative_spec" => {
          "id" => feature.dig("normative_spec", "id"),
          "version" => feature.dig("normative_spec", "version"),
          "provenance_kind" => feature.dig("normative_spec", "provenance", "kind"),
          "approval_status" => feature.dig("normative_spec", "approval", "status"),
          "approval_id" => feature.dig("normative_spec", "approval", "approval_id"),
          "approval_signature_verified" => true
        },
        "independent_test" => {
          "path" => test.fetch("path"),
          "test_name" => test_name,
          "file_sha256" => test.fetch("file_sha256"),
          "fixture_files_verified" => test.fetch("fixture_files").map { |row| row.fetch("path") }
        },
        "defect_evidence" => evidence,
        "related_defect_ids" => feature.fetch("related_defect_ids")
      }
    end

    def validate_normative_spec!(feature, spec_ids:, approval_ids:, reviewer_keys:, now:)
      id = feature.fetch("id")
      spec = feature.fetch("normative_spec")
      spec_id = spec.fetch("id")
      raise InvalidCatalog, "#{id}: duplicate normative requirement id #{spec_id}" if spec_ids[spec_id]
      spec_ids[spec_id] = true

      provenance = spec.fetch("provenance")
      unless NORMATIVE_PROVENANCE.include?(provenance["kind"])
        raise InvalidCatalog, "#{id}: normative provenance must be a human/stakeholder requirement"
      end
      unless provenance["derived_from_implementation"] == false
        raise InvalidCatalog, "#{id}: normative requirement cannot be derived from implementation code"
      end

      ambiguities = spec.fetch("ambiguities")
      ambiguities.each do |ambiguity|
        if ambiguity["resolution"].to_s.strip.empty?
          raise InvalidCatalog, "#{id}: unresolved normative ambiguity #{ambiguity['text'].inspect}"
        end
      end
      open_counterexamples = spec.fetch("counterexamples").select { |item| item["status"] == "open" }
      unless open_counterexamples.empty?
        raise InvalidCatalog, "#{id}: approved normative requirement has open counterexamples"
      end

      approval = spec.fetch("approval")
      unless approval["status"] == "approved"
        raise InvalidCatalog, "#{id}: normative requirement is not approved"
      end
      approval_id = approval.fetch("approval_id")
      raise InvalidCatalog, "#{id}: duplicate approval id #{approval_id}" if approval_ids[approval_id]
      approval_ids[approval_id] = true

      reason = approval["reason"].to_s
      raise InvalidCatalog, "#{id}: normative approval has no rationale" if reason.strip.empty?
      if reason.match?(IMPLEMENTATION_DERIVED_REASON)
        raise InvalidCatalog, "#{id}: normative approval rationale cites implementation behavior instead of requirement provenance"
      end

      expected = {
        "feature_id" => id,
        "requirement_id" => spec_id,
        "requirement_version" => spec.fetch("version"),
        "formal_sha256" => formal_sha256(spec),
        "natural_language_sha256" => natural_language_sha256(spec),
        "target_property_sha256" => target_property_sha256(feature)
      }
      begin
        RailsFormal::TrustedApproval.verify(
          approval,
          reviewer_keys: reviewer_keys,
          now: now,
          expected: expected,
          required_authority: "normative_requirement_approval",
          subject_scope: id
        )
      rescue RailsFormal::TrustedApproval::Invalid => error
        raise InvalidCatalog, "#{id}: normative approval verification failed: #{error.message}"
      end
      expected.each do |field, value|
        unless approval[field] == value
          raise InvalidCatalog, "#{id}: approval #{field} is stale or does not match the requirement"
        end
      end
      true
    end

    def validate_independent_test!(root, id, test)
      test_path = repository_file!(root, test.fetch("path"), "#{id}: independent test path")
      raise InvalidCatalog, "#{id}: independent test file is missing" unless File.file?(test_path)
      actual_sha = file_sha256(test_path)
      unless actual_sha == test.fetch("file_sha256")
        raise InvalidCatalog, "#{id}: independent test file digest changed"
      end
      test_name = test.fetch("test_name")
      source = File.read(test_path, encoding: "utf-8")
      unless source.match?(/^\s*def\s+#{Regexp.escape(test_name)}\b/)
        raise InvalidCatalog, "#{id}: independent test #{test_name.inspect} is not defined in #{test['path']}"
      end

      fixture_rows = test.fetch("fixture_files").map do |fixture|
        fixture_path = repository_file!(root, fixture.fetch("path"), "#{id}: fixture path")
        raise InvalidCatalog, "#{id}: fixture file is missing: #{fixture['path']}" unless File.file?(fixture_path)
        if File.expand_path(fixture_path) == File.expand_path(test_path)
          raise InvalidCatalog, "#{id}: fixture file cannot be the independent test file itself"
        end
        fixture_sha = file_sha256(fixture_path)
        unless fixture_sha == fixture.fetch("sha256")
          raise InvalidCatalog, "#{id}: fixture file digest changed: #{fixture['path']}"
        end
        { "path" => fixture.fetch("path"), "sha256" => fixture_sha }
      end
      {
        "path" => test.fetch("path"),
        "test_name" => test_name,
        "file_sha256" => actual_sha,
        "fixture_files" => fixture_rows
      }
    end

    def validate_neutral_examples!(examples, features_by_id)
      seen = {}
      rows = examples.map do |example|
        id = example.fetch("id")
        raise InvalidCatalog, "duplicate neutral example id #{id}" if seen[id]
        seen[id] = true

        feature_id = example.fetch("feature_id")
        feature = features_by_id[feature_id]
        raise InvalidCatalog, "#{id}: neutral example references unknown feature #{feature_id}" unless feature

        classes = example.fetch("defect_classes")
        unknown = classes - feature.fetch("defect_classes")
        unless unknown.empty?
          raise InvalidCatalog, "#{id}: neutral example classes #{unknown.join(', ')} are not registered by #{feature_id}"
        end
        test_name = example.fetch("test_name")
        unless test_name == feature.dig("independent_test", "test_name")
          raise InvalidCatalog, "#{id}: neutral example test_name does not match #{feature_id} independent_test"
        end
        {
          "id" => id,
          "feature_id" => feature_id,
          "defect_classes" => classes,
          "expected_outcome" => example.fetch("expected_outcome"),
          "test_name" => test_name
        }
      end

      REQUIRED_NEUTRAL_EXAMPLES.each do |example_id, required_class|
        example = rows.find { |row| row["id"] == example_id }
        raise InvalidCatalog, "missing required neutral example #{example_id}" unless example
        unless example.fetch("defect_classes").include?(required_class)
          raise InvalidCatalog, "#{example_id}: neutral example must register #{required_class}"
        end
      end

      features_by_id.each_value do |feature|
        example_id = feature.fetch("neutral_example_id")
        example = rows.find { |row| row["id"] == example_id }
        unless example && example.fetch("feature_id") == feature.fetch("id")
          raise InvalidCatalog,
                "#{feature['id']}: neutral_example_id #{example_id.inspect} does not reference its own neutral example"
        end
      end
      rows
    end

    def validate_related_registry!(root, features_by_id)
      registry_path = File.join(root, DefectRegistry::DEFAULT_REGISTRY)
      referenced = features_by_id.values.flat_map { |feature| feature.fetch("related_defect_ids") }.uniq
      unless File.file?(registry_path)
        return { "status" => "not_run", "reason" => "defect registry file not found", "referenced_ids" => referenced }
      end
      registry = DefectRegistry.load_file(registry_path)
      defects = registry.fetch("defects").to_h { |defect| [defect.fetch("id"), defect] }
      unknown = referenced - defects.keys
      raise InvalidCatalog, "unknown related defect ids: #{unknown.join(', ')}" unless unknown.empty?

      {
        "status" => "validated",
        "registry_path" => DefectRegistry::DEFAULT_REGISTRY,
        "registry_sha256" => Digest::SHA256.file(registry_path).hexdigest,
        "referenced_ids" => referenced,
        "referenced_real_defect_ids" => referenced.select { |id| defects.fetch(id)["classification"] == "real_defect" },
        "referenced_synthetic_mutation_ids" => referenced.select { |id| defects.fetch(id)["classification"] == "synthetic_mutation" },
        "referenced_unverified_ids" => referenced.select { |id| defects.fetch(id)["classification"] == "unverified" },
        "note" => "Feature entries in this catalog are neutral artificial classifications; real/synthetic/unverified defect counts remain in rails_formal/defects/registry.json."
      }
    end

    def execute_independent_tests!(root, features, timeout:, command_runner:)
      ruby = RbConfig.ruby
      rows = features.map do |feature|
        test = feature.fetch("independent_test")
        test_path = repository_file!(root, test.fetch("path"), "#{feature['id']}: independent test path")
        test_name = test.fetch("test_name")
        name_filter = "/^#{Regexp.escape(test_name)}$/"
        command = [ruby, "-w", test_path, "--name", name_filter]
        stdout, stderr, status = begin
          if command_runner
            command_runner.call(command, root, timeout)
          else
            Timeout.timeout(timeout) { Open3.capture3(*command, chdir: root) }
          end
        rescue Timeout::Error
          raise InvalidCatalog, "#{feature['id']}: independent test #{test_name} timed out after #{timeout} seconds"
        end
        unless status && status.success?
          detail = stderr.to_s.strip
          detail = stdout.to_s.strip if detail.empty?
          raise InvalidCatalog, "#{feature['id']}: independent test #{test_name} failed with exit #{status && status.exitstatus}: #{detail}"
        end

        combined = "#{stdout}\n#{stderr}"
        summary = combined.match(/(\d+) runs, (\d+) assertions, (\d+) failures, (\d+) errors, (\d+) skips/)
        unless summary && summary[1] == "1" && summary[2].to_i >= 1 &&
               summary[3] == "0" && summary[4] == "0" && summary[5] == "0"
          raise InvalidCatalog,
                "#{feature['id']}: independent test #{test_name} did not report exactly 1 passing test run (#{summary && summary[0].inspect})"
        end

        {
          "feature_id" => feature.fetch("id"),
          "test_name" => test_name,
          "path" => test.fetch("path"),
          "command" => ["ruby", "-w", test.fetch("path"), "--name", name_filter],
          "status" => "passed",
          "exit_status" => status.exitstatus,
          "runs" => 1,
          "assertions" => summary[2].to_i,
          "failures" => 0,
          "errors" => 0,
          "skips" => 0,
          "stdout_sha256" => Digest::SHA256.hexdigest(stdout.to_s),
          "stderr_sha256" => Digest::SHA256.hexdigest(stderr.to_s)
        }
      end
      {
        "status" => "executed",
        "passed" => rows.length,
        "failed" => 0,
        "tests" => rows
      }
    end

    def formal_sha256(spec)
      Digest::SHA256.hexdigest(JSON.generate(spec.fetch("formal")))
    end

    def natural_language_sha256(spec)
      Digest::SHA256.hexdigest(spec.fetch("natural_language").to_s)
    end

    def target_property_sha256(feature)
      Digest::SHA256.hexdigest(JSON.generate(feature.fetch("target_property")))
    end

    def file_sha256(path)
      Digest::SHA256.hexdigest(File.binread(path).gsub("\r\n", "\n"))
    end

    def repository_file!(root, path, label)
      unless path.is_a?(String) && !path.strip.empty?
        raise InvalidCatalog, "#{label} must be a nonempty string"
      end

      normalized = path.tr("\\", "/")
      if normalized.start_with?("/") || normalized.match?(/\A[A-Za-z]:\//) || normalized.split("/").include?("..")
        raise InvalidCatalog, "#{label} must be repository-relative"
      end
      root_path = File.expand_path(root).tr("\\", "/")
      abs_path = File.expand_path(path, root).tr("\\", "/")
      raise InvalidCatalog, "#{label} escapes repository root" unless abs_path.start_with?("#{root_path}/")
      abs_path
    end

    def parse_time(value)
      return value.utc if value.is_a?(Time)

      Time.iso8601(value.to_s)
    rescue ArgumentError
      nil
    end
  end
end
