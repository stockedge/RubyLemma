# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "time"
require "timeout"
require "tmpdir"
require_relative "validation"
require_relative "../../tools/rails_ruby_bin"

module RailsFormal
  # Issue #37 RF37.W3: save neutral minimized counterexamples (seed, action
  # sequence, initial SQLite database rows, expected actual observations, and
  # execution commands) in the Issue #199 defect portfolio, replay them through
  # an independent RSpec regression, and emit a fail-closed evidence report
  # that binds RF37.W1/W2/W3 to #84/#95 and related issues.
  module CounterexampleRegression
    class InvalidCatalog < ArgumentError; end

    DEFAULT_CATALOG = "rails_formal/defects/rf37_w3_regressions.json"
    DEFAULT_SCHEMA = "rails_formal/schemas/counterexample-regression.schema.json"
    SCHEMA_NAME = "counterexample-regression"
    KIND = "rails_formal_counterexample_regression_catalog"
    PRIORITY_CATALOG = "rails_formal/defects/priority_classes.json"
    W2_EXPECTED = "test/fixtures/rf37_w2/expected.json"
    W2_VALIDATOR = "test/fixtures/rf37_w2/validator.rb"
    RSPEC_PATH = "test/fixtures/rf37_w3/spec/regression_spec.rb"
    RSPEC_OPTIONS_PATH = "test/fixtures/rf37_w3/rspec.options"
    RSPEC_OUTPUT_PLACEHOLDER = "<REPORT_JSON>"
    REPLAY_CLI_PATH = "test/fixtures/rf37_w3/replay_cli.rb"
    REQUIRED_RELATED_ISSUES = %w[#84 #95 #199 #37].freeze
    SCENARIO_FEATURES = {
      "two_tenant_authorization" => ["RF-FEAT-002", "tenant_boundary"],
      "double_approval" => ["RF-FEAT-005", "double_approval"],
      "toctou" => ["RF-FEAT-008", "toctou_race"]
    }.freeze
    REQUIRED_REGRESSION_TASKS = %w[RF37.W1 RF37.W2].freeze
    RSPEC_EXAMPLES_PER_RECORD = 2

    module_function

    def file_sha256(path)
      Digest::SHA256.file(path).hexdigest
    end

    def relative_path?(path)
      path.is_a?(String) && !path.empty? && !path.start_with?("/", "\\") &&
        !path.match?(/\A[A-Za-z]:/) && !path.split(/[\\\/]/).include?("..")
    end

    def repository_file!(root, path, label)
      raise InvalidCatalog, "#{label} must be a repository-relative path: #{path.inspect}" unless relative_path?(path)

      absolute = File.expand_path(path, root)
      prefix = "#{File.expand_path(root)}#{File::SEPARATOR}"
      raise InvalidCatalog, "#{label} escapes the repository: #{path}" unless absolute.start_with?(prefix)

      absolute
    end

    def git_head(root)
      stdout, status = Open3.capture2("git", "rev-parse", "HEAD", chdir: root)
      status.success? ? stdout.strip : nil
    rescue Errno::ENOENT
      nil
    end

    def load_document(path)
      JSON.parse(File.binread(path).force_encoding("UTF-8"))
    rescue JSON::ParserError => error
      raise InvalidCatalog, "counterexample regression catalog JSON is invalid: #{error.message}"
    rescue Errno::ENOENT, Errno::EACCES => error
      raise InvalidCatalog, "counterexample regression catalog cannot be read: #{error.class}"
    end

    def verify(root:, catalog_path: nil, document: nil, execute: false, timeout_seconds: 120,
               command_runner: nil, now: Time.now.utc)
      raise InvalidCatalog, "timeout_seconds must be a positive integer" unless
        timeout_seconds.is_a?(Integer) && timeout_seconds.positive?
      raise InvalidCatalog, "document cannot be combined with --execute" if document && execute

      expanded_root = File.expand_path(root.to_s)
      raise InvalidCatalog, "repository root does not exist: #{expanded_root}" unless File.directory?(expanded_root)

      catalog_abs = if catalog_path
        absolute = File.absolute_path?(catalog_path.to_s) ? File.expand_path(catalog_path.to_s) : File.expand_path(catalog_path.to_s, expanded_root)
        absolute
      else
        File.expand_path(DEFAULT_CATALOG, expanded_root)
      end
      document_provided = !document.nil?
      document ||= load_document(catalog_abs)
      document = JSON.parse(JSON.generate(document))
      validate_catalog!(expanded_root, document)

      catalog_digest = if document_provided || !File.file?(catalog_abs)
        Digest::SHA256.hexdigest(JSON.generate(document))
      else
        file_sha256(catalog_abs)
      end
      schema_abs = repository_file!(expanded_root, DEFAULT_SCHEMA, "catalog schema")
      raise InvalidCatalog, "catalog schema is missing" unless File.file?(schema_abs)

      bindings = build_bindings(expanded_root, document, catalog_abs, catalog_digest)
      input_hashes = input_artifact_hashes(expanded_root, document, catalog_abs, catalog_digest, schema_abs)
      planned_commands = planned_commands(document)
      proof = proof_boundary

      report = {
        "schema_version" => 1,
        "kind" => "rails_formal_counterexample_regression_verification",
        "status" => execute ? "verified" : "validated",
        "reason" => execute ? "all saved counterexamples, independent RSpec records, and RF37.W1/W2 regressions executed without failures or skips" : "catalog and digest validation only; execution not run",
        "verified_at" => now.utc.iso8601,
        "issue_id" => 37,
        "source_issue" => 199,
        "criterion_id" => "RF.37.C1",
        "task_id" => "RF37.W3",
        "feature_id" => "RF.37.C1",
        "language" => "ruby",
        "profile" => "rails_focus_neutral_fixture",
        "commit" => git_head(expanded_root),
        "related_issues" => document.fetch("related_issues"),
        "bindings" => bindings,
        "input_artifact_hashes" => input_hashes,
        "output_artifact_hashes" => [],
        "commands" => planned_commands,
        "tool_versions" => {},
        "test_counts" => zero_test_counts,
        "native_observations" => [],
        "counterexamples" => [],
        "proof_name_and_type" => { "name" => nil, "type" => nil, "status" => "not_proved" },
        "axioms" => proof.fetch("axioms"),
        "assumptions" => proof.fetch("assumptions"),
        "TCB" => proof.fetch("tcb"),
        "proof" => proof,
        "unmet" => proof.fetch("unmet"),
        "limitations" => document.fetch("limitations"),
        "claims" => {
          "proof_of_all_states" => false,
          "exhaustive_state_space" => false,
          "native_replay_executed" => false,
          "independent_rspec_executed" => false,
          "issue_close_eligible" => false
        }
      }
      return report unless execute

      execution = execute_checks!(
        root: expanded_root, document: document, catalog_abs: catalog_abs,
        timeout_seconds: timeout_seconds, command_runner: command_runner
      )
      report.merge!(
        "commands" => execution.fetch("commands"),
        "output_artifact_hashes" => execution.fetch("output_artifact_hashes"),
        "tool_versions" => execution.fetch("tool_versions"),
        "test_counts" => execution.fetch("test_counts"),
        "native_observations" => execution.fetch("native_observations"),
        "counterexamples" => execution.fetch("counterexamples"),
        "claims" => report.fetch("claims").merge(
          "native_replay_executed" => true,
          "independent_rspec_executed" => true
        )
      )
      report
    end

    def validate_catalog!(root, document)
      begin
        RailsFormal::Validation.counterexample_regression!(document)
      rescue ArgumentError => error
        raise InvalidCatalog, error.message
      end

      unless document["source_issue"] == 199 && document["linked_issue"] == 37
        raise InvalidCatalog, "catalog must bind source_issue=199 and linked_issue=37"
      end
      unless document["task_id"] == "RF37.W3" && document["criterion_id"] == "RF.37.C1"
        raise InvalidCatalog, "catalog task_id/criterion_id must be RF37.W3 / RF.37.C1"
      end
      missing_issues = REQUIRED_RELATED_ISSUES - document.fetch("related_issues")
      raise InvalidCatalog, "catalog related_issues is missing #{missing_issues.join(', ')}" unless missing_issues.empty?

      fixture_paths = {}
      document.fetch("fixture_files").each do |entry|
        path = entry.fetch("path")
        raise InvalidCatalog, "duplicate fixture file #{path}" if fixture_paths[path]

        absolute = repository_file!(root, path, "fixture file")
        raise InvalidCatalog, "fixture file is missing: #{path}" unless File.file?(absolute)
        unless file_sha256(absolute) == entry.fetch("sha256")
          raise InvalidCatalog, "fixture file digest changed: #{path}"
        end
        fixture_paths[path] = absolute
      end
      [PRIORITY_CATALOG, W2_EXPECTED, W2_VALIDATOR, RSPEC_PATH, RSPEC_OPTIONS_PATH, REPLAY_CLI_PATH].each do |required|
        raise InvalidCatalog, "fixture_files must bind #{required}" unless fixture_paths.key?(required)
      end

      validate_environment!(root, document)
      priority_features = load_priority_features(fixture_paths.fetch(PRIORITY_CATALOG))
      w2_expected = load_json_file(fixture_paths.fetch(W2_EXPECTED), "RF37.W2 expected fixture")
      validate_regression_targets!(root, document)
      validate_regressions!(root, document, priority_features, w2_expected, fixture_paths)
      true
    end

    def load_json_file(path, label)
      JSON.parse(File.binread(path).force_encoding("UTF-8"))
    rescue JSON::ParserError => error
      raise InvalidCatalog, "#{label} JSON is invalid: #{error.message}"
    end

    def load_priority_features(path)
      document = load_json_file(path, "priority defect catalog")
      features = document.fetch("features").to_h { |feature| [feature.fetch("id"), feature] }
      raise InvalidCatalog, "priority defect catalog has no features" if features.empty?

      features
    rescue KeyError => error
      raise InvalidCatalog, "priority defect catalog is missing #{error.message}"
    end

    def validate_environment!(root, document)
      environment = document.fetch("environment")
      lock = environment.fetch("lockfile")
      raise InvalidCatalog, "environment lockfile must be rails_example/Gemfile.lock" unless lock["path"] == "rails_example/Gemfile.lock"

      lock_abs = repository_file!(root, lock.fetch("path"), "environment lockfile")
      raise InvalidCatalog, "environment lockfile is missing" unless File.file?(lock_abs)
      unless file_sha256(lock_abs) == lock.fetch("sha256")
        raise InvalidCatalog, "environment lockfile digest changed"
      end
      content = File.read(lock_abs, encoding: "utf-8")
      ruby_match = content.match(/^RUBY VERSION\s+ruby\s+(\S+)/)
      bundler_match = content.match(/^BUNDLED WITH\s+(\S+)/)
      locked_ruby = ruby_match && ruby_match[1].sub(/p[0-9]+\z/, "")
      unless locked_ruby == environment.dig("runtime", "version")
        raise InvalidCatalog, "environment ruby version does not match Gemfile.lock"
      end
      unless bundler_match && bundler_match[1] == environment.dig("bundler", "version")
        raise InvalidCatalog, "environment bundler version does not match Gemfile.lock"
      end
      environment.fetch("dependencies").each do |dependency|
        name = dependency.fetch("name")
        version = dependency.fetch("version")
        unless content.match?(/^    #{Regexp.escape(name)} \(#{Regexp.escape(version)}\)\s*$/)
          raise InvalidCatalog, "dependency #{name} #{version} is not pinned in Gemfile.lock"
        end
      end
      unless environment.dig("database", "adapter") == "sqlite3" && environment.dig("database", "mode") == "in_memory"
        raise InvalidCatalog, "environment database must be sqlite3 in_memory"
      end
      true
    end

    def validate_regression_targets!(root, document)
      targets = document.fetch("regression_targets")
      task_ids = targets.map { |row| row.fetch("task_id") }
      missing = REQUIRED_REGRESSION_TASKS - task_ids
      raise InvalidCatalog, "regression_targets is missing #{missing.join(', ')}" unless missing.empty?
      raise InvalidCatalog, "regression_targets must not duplicate task_id" unless task_ids.uniq == task_ids

      targets.each do |target|
        path = target.fetch("path")
        absolute = repository_file!(root, path, "#{target['task_id']} target")
        raise InvalidCatalog, "regression target is missing: #{path}" unless File.file?(absolute)
        unless file_sha256(absolute) == target.fetch("sha256")
          raise InvalidCatalog, "regression target digest changed: #{path}"
        end
        command = target.fetch("command")
        unless command.is_a?(Array) && command.include?(path)
          raise InvalidCatalog, "#{target['task_id']} command must execute #{path}"
        end
        validate_command_paths!(command, "#{target['task_id']} command")
      end
    end

    def validate_regressions!(root, document, priority_features, w2_expected, _fixture_paths)
      require_relative "../../test/fixtures/rf37_w2/validator" unless defined?(RF37Validator)
      records = document.fetch("regressions")
      raise InvalidCatalog, "duplicate regression ids" unless records.map { |row| row.fetch("id") }.uniq.length == records.length
      scenarios = records.map { |row| row.fetch("scenario") }
      expected_scenarios = SCENARIO_FEATURES.keys.sort
      unless scenarios.sort == expected_scenarios && scenarios.uniq.length == scenarios.length
        raise InvalidCatalog, "regressions must cover exactly #{expected_scenarios.join(', ')}"
      end

      records.each do |record|
        id = record.fetch("id")
        scenario = record.fetch("scenario")
        expected_feature, expected_defect_class = SCENARIO_FEATURES.fetch(scenario)
        unless record["priority_feature_id"] == expected_feature && record["priority_defect_class"] == expected_defect_class
          raise InvalidCatalog, "#{id}: priority feature/defect linkage must be #{expected_feature}/#{expected_defect_class}"
        end
        feature = priority_features[expected_feature]
        raise InvalidCatalog, "#{id}: unknown priority feature #{expected_feature}" unless feature
        unless Array(feature["defect_classes"]).include?(expected_defect_class)
          raise InvalidCatalog, "#{id}: priority feature #{expected_feature} does not register #{expected_defect_class}"
        end

        unless Digest::SHA256.hexdigest(record.fetch("property_text")) == record.fetch("property_sha256")
          raise InvalidCatalog, "#{id}: property_sha256 does not match property_text"
        end
        unless Digest::SHA256.hexdigest(JSON.generate(record.fetch("actions"))) == record.fetch("actions_sha256")
          raise InvalidCatalog, "#{id}: actions_sha256 does not match actions"
        end
        validate_domain!(record, id)
        unless RF37Validator.valid_candidate?(scenario: scenario, actions: record.fetch("actions"), values: record.fetch("values"))
          raise InvalidCatalog, "#{id}: actions/values violate the independent RF37.W2 domain validator"
        end

        w2 = w2_expected.fetch("scenarios")[scenario]
        raise InvalidCatalog, "#{id}: scenario missing from RF37.W2 expected fixture" unless w2
        unless w2.fetch("property_text") == record.fetch("property_text") &&
               w2.fetch("expected_violation_signature") == record.fetch("violation_signature") &&
               w2.fetch("expected_minimized_actions") == record.fetch("actions") &&
               w2.fetch("expected_minimized_values") == record.fetch("values")
          raise InvalidCatalog, "#{id}: record disagrees with the independent RF37.W2 expected fixture"
        end

        expected_actual = record.fetch("expected_actual")
        buggy = expected_actual.fetch("buggy")
        fixed = expected_actual.fetch("fixed")
        unless buggy.fetch("status") == "violation" && buggy.fetch("violation_signature") == record.fetch("violation_signature")
          raise InvalidCatalog, "#{id}: buggy expected_actual must record the configured violation signature"
        end
        unless fixed.fetch("status") == "safe" && fixed["violation_signature"].nil?
          raise InvalidCatalog, "#{id}: fixed expected_actual must be safe with a null signature"
        end
        buggy_state = buggy.fetch("state")
        unless buggy_state.except("database") == w2.fetch("expected_buggy_state")
          raise InvalidCatalog, "#{id}: buggy expected state disagrees with the independent RF37.W2 fixture"
        end
        validate_initial_database!(record, id)
        validate_expected_state!(buggy_state, id, "buggy")
        validate_expected_state!(fixed.fetch("state"), id, "fixed")
        validate_execution_commands!(record, id)
      end
      true
    rescue KeyError => error
      raise InvalidCatalog, "catalog is missing #{error.message}"
    end

    def validate_domain!(record, id)
      domain = record.fetch("domain")
      values = record.fetch("values")
      raise InvalidCatalog, "#{id}: domain must be nonempty" unless domain.is_a?(Hash) && !domain.empty?
      raise InvalidCatalog, "#{id}: domain keys must match values keys" unless domain.keys.sort == values.keys.sort

      domain.each do |key, bounds|
        unless bounds.is_a?(Hash)
          raise InvalidCatalog, "#{id}: domain.#{key} must be an object"
        end
        minimum = bounds["min"]
        maximum = bounds["max"]
        unless minimum.is_a?(Integer) && maximum.is_a?(Integer) && minimum <= maximum
          raise InvalidCatalog, "#{id}: domain.#{key} must have integer min <= max"
        end
        value = values.fetch(key)
        unless value.is_a?(Integer) && value.between?(minimum, maximum)
          raise InvalidCatalog, "#{id}: value #{key}=#{value.inspect} is outside its nonempty domain"
        end
      end
    end

    def validate_initial_database!(record, id)
      database = record.fetch("initial_database")
      accounts = database.fetch("accounts")
      account = accounts.find { |row| row["id"] == 1 }
      raise InvalidCatalog, "#{id}: initial_database must contain account id 1" unless account
      unless account["total"] == record.fetch("values").fetch("total") && account["total"].is_a?(Integer) && account["total"].positive?
        raise InvalidCatalog, "#{id}: initial_database account total must match values.total"
      end
      unless account["used"].is_a?(Integer) && account["used"] >= 0
        raise InvalidCatalog, "#{id}: initial_database account used must be a nonnegative integer"
      end
      employees = database.fetch("employees")
      raise InvalidCatalog, "#{id}: initial_database.employees must be nonempty" unless employees.is_a?(Array) && !employees.empty?
    end

    def validate_expected_state!(state, id, mode)
      raise InvalidCatalog, "#{id}: #{mode} expected state must be an object" unless state.is_a?(Hash)
      database = state.fetch("database")
      %w[employees accounts leave_requests approval_logs pending_reads].each do |key|
        raise InvalidCatalog, "#{id}: #{mode} expected database.#{key} must be an array" unless database[key].is_a?(Array)
      end
      raise InvalidCatalog, "#{id}: #{mode} expected database.employees must be nonempty" if database.fetch("employees").empty?
      raise InvalidCatalog, "#{id}: #{mode} expected database.accounts must be nonempty" if database.fetch("accounts").empty?
      raise InvalidCatalog, "#{id}: #{mode} expected requests must be nonempty" unless state.fetch("requests").is_a?(Hash) && !state.fetch("requests").empty?
    end

    def validate_execution_commands!(record, id)
      execution = record.fetch("execution")
      raise InvalidCatalog, "#{id}: execution.cwd must be ." unless execution["cwd"] == "."
      environment = execution.fetch("environment")
      unless environment["BUNDLE_GEMFILE"] == "rails_example/Gemfile"
        raise InvalidCatalog, "#{id}: execution.environment must set BUNDLE_GEMFILE=rails_example/Gemfile"
      end

      rspec_command = execution.fetch("rspec_command")
      validate_command_paths!(rspec_command, "#{id} rspec_command")
      unless rspec_command.include?("-O") && rspec_command.include?(RSPEC_OPTIONS_PATH)
        raise InvalidCatalog, "#{id}: rspec_command must isolate root .rspec via -O #{RSPEC_OPTIONS_PATH}"
      end
      unless rspec_command.include?("--format") && rspec_command.include?("json") &&
             rspec_command.include?("--out") && rspec_command.include?(RSPEC_OUTPUT_PLACEHOLDER)
        raise InvalidCatalog, "#{id}: rspec_command must write JSON to the isolated #{RSPEC_OUTPUT_PLACEHOLDER} file"
      end
      unless rspec_command.include?(RSPEC_PATH) && rspec_command.include?("--example") &&
             rspec_command[rspec_command.index("--example") + 1] == id
        raise InvalidCatalog, "#{id}: rspec_command must select the saved record via --example #{id}"
      end
      replay_commands = execution.fetch("replay_commands")
      %w[buggy fixed].each do |mode|
        command = replay_commands.fetch(mode)
        validate_command_paths!(command, "#{id} replay_command #{mode}")
        unless command.include?(REPLAY_CLI_PATH) && command.include?("--id") && command.include?("--mode") &&
               command[command.index("--id") + 1] == id && command[command.index("--mode") + 1] == mode
          raise InvalidCatalog, "#{id}: replay command #{mode} must select record #{id} in mode #{mode}"
        end
      end
    end

    def validate_command_paths!(command, label)
      raise InvalidCatalog, "#{label} must be a nonempty argv array" unless
        command.is_a?(Array) && !command.empty? && command.all? { |arg| arg.is_a?(String) && !arg.empty? }
      raise InvalidCatalog, "#{label} must start with ruby" unless command.first == "ruby"

      command.each do |arg|
        next if arg.start_with?("-")

        if arg.match?(/\A(?:[A-Za-z]:[\\\/]|[\\\/])/) || arg.split(/[\\\/]/).include?("..")
          raise InvalidCatalog, "#{label} contains an absolute or escaping path: #{arg}"
        end
      end
    end

    def build_bindings(root, document, catalog_abs, catalog_digest)
      targets = document.fetch("regression_targets").to_h do |target|
        [target.fetch("task_id"), {
          "target_path" => target.fetch("path"),
          "target_sha256" => target.fetch("sha256"),
          "command" => target.fetch("command")
        }]
      end
      schema_abs = File.expand_path(DEFAULT_SCHEMA, root)
      {
        "RF37.W1" => targets.fetch("RF37.W1"),
        "RF37.W2" => targets.fetch("RF37.W2"),
        "RF37.W3" => {
          "catalog_path" => relative_from(root, catalog_abs),
          "catalog_sha256" => catalog_digest,
          "schema_path" => DEFAULT_SCHEMA,
          "schema_sha256" => file_sha256(schema_abs),
          "record_ids" => document.fetch("regressions").map { |row| row.fetch("id") }
        },
        "#199" => {
          "catalog_path" => relative_from(root, catalog_abs),
          "catalog_sha256" => catalog_digest,
          "priority_catalog_path" => PRIORITY_CATALOG,
          "priority_catalog_sha256" => file_sha256(File.join(root, PRIORITY_CATALOG)),
          "record_count" => document.fetch("regressions").length
        },
        "#84" => {
          "sync_gate" => "rails_formal/assurance/sync_gate.md",
          "criterion_id" => "RF.37.C1",
          "binding_status" => "evidence_reported_not_close_eligible",
          "note" => "The report exposes machine-readable criterion evidence for #84; it does not update the GitHub ledger or claim close eligibility."
        },
        "#95" => {
          "protocol" => "issue_95_common_work_protocol",
          "task_id" => "RF37.W3",
          "required_evidence_fields" => %w[
            issue_id criterion_id task_id feature_id language profile commit commands
            tool_versions input_artifact_hashes output_artifact_hashes proof_name_and_type
            axioms assumptions TCB test_counts native_observations counterexamples status reason
          ],
          "privacy" => "neutral_fixture_only_no_customer_or_proprietary_data"
        }
      }
    end

    def relative_from(root, path)
      expanded = File.expand_path(path)
      prefix = "#{File.expand_path(root)}#{File::SEPARATOR}"
      expanded.start_with?(prefix) ? expanded[prefix.length..].tr("\\", "/") : path.to_s.tr("\\", "/")
    end

    def input_artifact_hashes(root, document, catalog_abs, catalog_digest, schema_abs)
      rows = document.fetch("fixture_files").map do |entry|
        { "path" => entry.fetch("path"), "sha256" => entry.fetch("sha256"), "role" => "fixture_dependency" }
      end
      document.fetch("regression_targets").each do |target|
        rows << { "path" => target.fetch("path"), "sha256" => target.fetch("sha256"), "role" => "regression_target" }
      end
      rows << { "path" => relative_from(root, schema_abs), "sha256" => file_sha256(schema_abs), "role" => "schema" }
      rows << { "path" => relative_from(root, catalog_abs), "sha256" => catalog_digest, "role" => "catalog" }
      rows.uniq { |row| [row["role"], row["path"]] }
    end

    def planned_commands(document)
      commands = document.fetch("regression_targets").map do |target|
        command_entry(target.fetch("task_id"), "#{target['task_id'].downcase.tr('.', '-')}-regression", target.fetch("command"),
                       {}, "not_run")
      end
      document.fetch("regressions").each do |record|
        id = record.fetch("id")
        execution = record.fetch("execution")
        commands << command_entry("RF37.W3", "#{id}-rspec", execution.fetch("rspec_command"),
                                  execution.fetch("environment"), "not_run")
        %w[buggy fixed].each do |mode|
          commands << command_entry("RF37.W3", "#{id}-replay-#{mode}", execution.dig("replay_commands", mode),
                                    execution.fetch("environment"), "not_run")
        end
      end
      commands
    end

    def command_entry(task_id, id, argv, environment, status)
      {
        "id" => id,
        "task_id" => task_id,
        "argv" => argv,
        "cwd" => ".",
        "environment" => environment,
        "exit_code" => nil,
        "timed_out" => false,
        "duration_seconds" => nil,
        "stdout_sha256" => nil,
        "stderr_sha256" => nil,
        "status" => status,
        "parsed_counts" => nil
      }
    end

    def zero_test_counts
      {
        "minitest_runs" => 0,
        "minitest_assertions" => 0,
        "minitest_failures" => 0,
        "minitest_errors" => 0,
        "minitest_skips" => 0,
        "rspec_examples" => 0,
        "rspec_failures" => 0,
        "rspec_pending" => 0,
        "executed_commands" => 0,
        "skipped_commands" => 0,
        "total_runs" => 0,
        "total_failures" => 0,
        "total_skips" => 0
      }
    end

    def proof_boundary
      {
        "status" => "not_proved",
        "name" => nil,
        "type" => nil,
        "theorems" => [],
        "axioms" => [],
        "assumptions" => [
          "All recorded counterexamples are neutral repository fixtures; they are not real customer or OSS defect claims.",
          "The replay runtime is ActiveRecord 8.0.5.2 with SQLite in-memory seeded from the saved initial_database rows.",
          "The saved minimized traces reproduce individual violations; they are not claimed to be globally minimal or exhaustive.",
          "The RSpec and subprocess replay execute the same deterministic fixture in separate processes."
        ],
        "tcb" => [
          "ruby 3.4.13 (locked by rails_example/Gemfile.lock)",
          "bundler 2.4.19",
          "rails/activerecord 8.0.5.2",
          "sqlite3 gem 2.6.0 with SQLite in-memory",
          "rspec-rails 8.0.5 / rspec 3.13",
          "minitest runner for RF37.W1 and RF37.W2 regressions"
        ],
        "unmet" => [
          "No Lean kernel proof or theorem over these neutral fixtures was produced.",
          "No exhaustive state-space coverage or bounded-search completeness claim is made for the saved traces.",
          "PostgreSQL, multi-process scheduling, HTTP/controller stacks, and general Rails/Ruby refinement are not covered.",
          "Hosted CI execution, independent human review (#84 G4), and GitHub ledger/close synchronization are not performed by this command."
        ]
      }
    end

    def execute_checks!(root:, document:, catalog_abs:, timeout_seconds:, command_runner:)
      rails_ruby = RailsRubyBin.resolve(root)
      commands = []
      output_hashes = []
      tool_versions = {}
      observations = []
      counterexamples = []
      counts = zero_test_counts

      document.fetch("regression_targets").each do |target|
        command = target.fetch("command")
        env = { "RAILS_REPLAY_RUBY_BIN" => rails_ruby }
        result = execute_command(command, root: root, env: env, timeout_seconds: timeout_seconds,
                                         command_runner: command_runner, rails_ruby: rails_ruby, id: target.fetch("task_id"))
        parsed = parse_minitest_output(result.fetch("stdout"))
        command_record = build_command_result(
          task_id: target.fetch("task_id"),
          id: "#{target['task_id'].downcase.tr('.', '-')}-regression",
          command: command, environment: {},
          result: result, parsed_counts: parsed, status: derive_minitest_status(result, parsed)
        )
        unless command_record["status"] == "passed"
          raise InvalidCatalog, "#{target['task_id']} regression did not pass: #{command_record['status']} (#{parsed.inspect})"
        end
        if parsed["runs"].to_i <= 0 || parsed["failures"].to_i.positive? ||
           parsed["errors"].to_i.positive? || parsed["skips"].to_i.positive?
          raise InvalidCatalog, "#{target['task_id']} regression counts are not a clean nonzero run: #{parsed.inspect}"
        end

        commands << command_record
        output_hashes.concat(output_hashes_for(command_record))
        counts["minitest_runs"] += parsed["runs"]
        counts["minitest_assertions"] += parsed["assertions"]
        counts["minitest_failures"] += parsed["failures"]
        counts["minitest_errors"] += parsed["errors"]
        counts["minitest_skips"] += parsed["skips"]
        counts["executed_commands"] += 1
      end

      document.fetch("regressions").each do |record|
        id = record.fetch("id")
        execution = record.fetch("execution")
        env = execution.fetch("environment")
        expected_actual = record.fetch("expected_actual")

        modes = {}
        %w[buggy fixed].each do |mode|
          command = execution.dig("replay_commands", mode)
          result = execute_command(command, root: root, env: env, timeout_seconds: timeout_seconds,
                                           command_runner: command_runner, rails_ruby: rails_ruby, id: "#{id}-replay-#{mode}")
          if result["timed_out"]
            raise InvalidCatalog, "#{id} replay #{mode} timed out"
          end
          unless result["exit_code"] == 0
            raise InvalidCatalog, "#{id} replay #{mode} failed with exit #{result['exit_code'].inspect}"
          end
          payload = parse_json_output(result.fetch("stdout"), "#{id} replay #{mode}")
          verify_replay_payload!(payload, record, mode, expected_actual.fetch(mode))
          command_record = build_command_result(
            task_id: "RF37.W3", id: "#{id}-replay-#{mode}", command: command, environment: env,
            result: result, parsed_counts: {
              "status" => payload.fetch("status"),
              "violation_signature" => payload["violation_signature"],
              "state_sha256" => payload.fetch("state_sha256"),
              "actions_sha256" => payload.fetch("actions_sha256")
            }, status: "passed"
          )
          commands << command_record
          output_hashes.concat(output_hashes_for(command_record))
          counts["executed_commands"] += 1
          tool_versions = payload.fetch("runtime") if mode == "buggy"
          modes[mode] = {
            "status" => payload.fetch("status"),
            "violation_signature" => payload["violation_signature"],
            "state_sha256" => payload.fetch("state_sha256"),
            "actions_sha256" => payload.fetch("actions_sha256"),
            "expected_state_sha256" => Digest::SHA256.hexdigest(JSON.generate(expected_actual.fetch(mode).fetch("state"))),
            "expected_match" => true,
            "exit_code" => result["exit_code"]
          }
          observations << {
            "record_id" => id,
            "task_id" => "RF37.W3",
            "scenario" => record.fetch("scenario"),
            "mode" => mode,
            "seed" => record.fetch("seed"),
            "status" => payload.fetch("status"),
            "violation_signature" => payload["violation_signature"],
            "state_sha256" => payload.fetch("state_sha256"),
            "actions_sha256" => payload.fetch("actions_sha256"),
            "independent_expected_sha256" => Digest::SHA256.hexdigest(JSON.generate(expected_actual.fetch(mode))),
            "expected_match" => true,
            "runtime" => payload.fetch("runtime"),
            "evidence" => "independent_subprocess_sqlite_replay"
          }
        end

        rspec_command = execution.fetch("rspec_command")
        rspec_result = execute_rspec_command(rspec_command, root: root, env: env, timeout_seconds: timeout_seconds,
                                                          command_runner: command_runner, rails_ruby: rails_ruby, id: "#{id}-rspec")
        if rspec_result["timed_out"]
          raise InvalidCatalog, "#{id} RSpec replay timed out"
        end
        unless rspec_result["exit_code"] == 0
          raise InvalidCatalog, "#{id} RSpec replay failed with exit #{rspec_result['exit_code'].inspect}"
        end
        rspec_json = parse_json_output(rspec_result.fetch("stdout"), "#{id} RSpec replay")
        rspec_counts = validate_rspec_payload!(rspec_json, id)
        command_record = build_command_result(
          task_id: "RF37.W3", id: "#{id}-rspec", command: rspec_command, environment: env,
          result: rspec_result, parsed_counts: rspec_counts, status: "passed"
        )
        commands << command_record
        output_hashes.concat(output_hashes_for(command_record))
        counts["rspec_examples"] += rspec_counts.fetch("examples")
        counts["rspec_failures"] += rspec_counts.fetch("failures")
        counts["rspec_pending"] += rspec_counts.fetch("pending")
        counts["executed_commands"] += 1

        counterexamples << {
          "id" => id,
          "scenario" => record.fetch("scenario"),
          "task_id" => "RF37.W3",
          "criterion_id" => "RF.37.C1",
          "priority_feature_id" => record.fetch("priority_feature_id"),
          "seed" => record.fetch("seed"),
          "actions" => record.fetch("actions"),
          "values" => record.fetch("values"),
          "domain" => record.fetch("domain"),
          "actions_sha256" => record.fetch("actions_sha256"),
          "property_sha256" => record.fetch("property_sha256"),
          "violation_signature" => record.fetch("violation_signature"),
          "initial_database" => record.fetch("initial_database"),
          "expected_actual_sha256" => Digest::SHA256.hexdigest(JSON.generate(expected_actual)),
          "observed" => modes,
          "rspec" => rspec_counts
        }
      end

      counts["total_runs"] = counts["minitest_runs"] + counts["rspec_examples"]
      counts["total_failures"] = counts["minitest_failures"] + counts["minitest_errors"] + counts["rspec_failures"]
      counts["total_skips"] = counts["minitest_skips"] + counts["rspec_pending"]
      counts["skipped_commands"] = commands.count { |row| row["status"] == "not_run" }
      if counts["total_runs"] <= 0 || counts["total_failures"].positive? || counts["total_skips"].positive? || counts["skipped_commands"].positive?
        raise InvalidCatalog, "execution counts are not a clean nonzero run: #{counts.inspect}"
      end

      {
        "commands" => commands,
        "output_artifact_hashes" => output_hashes,
        "tool_versions" => tool_versions,
        "test_counts" => counts,
        "native_observations" => observations,
        "counterexamples" => counterexamples
      }
    end

    def execute_rspec_command(command, root:, env:, timeout_seconds:, command_runner:, rails_ruby:, id:)
      return execute_command(command, root: root, env: env, timeout_seconds: timeout_seconds,
                                      command_runner: command_runner, rails_ruby: rails_ruby, id: id) if command_runner

      Dir.mktmpdir("rf37-w3-rspec-") do |directory|
        report_path = File.join(directory, "rspec-report.json")
        actual = command.map { |arg| arg == RSPEC_OUTPUT_PLACEHOLDER ? report_path : arg }
        result = execute_command(actual, root: root, env: env, timeout_seconds: timeout_seconds,
                                         command_runner: nil, rails_ruby: rails_ruby, id: id)
        if File.file?(report_path)
          result = result.merge("stdout" => File.binread(report_path), "rspec_report_file" => true)
        else
          result = result.merge("stdout" => "", "rspec_report_file" => false)
        end
        result
      end
    end

    def execute_command(command, root:, env:, timeout_seconds:, command_runner:, rails_ruby:, id:)
      if command_runner
        result = command_runner.call(command, env, root, timeout_seconds)
        return normalize_runner_result(result, id)
      end
      actual = command.dup
      actual[0] = rails_ruby if actual.first == "ruby"
      environment = ENV.to_h
      %w[BUNDLE_PATH BUNDLE_APP_CONFIG BUNDLE_FROZEN BUNDLE_FORCE_RUBY_PLATFORM].each { |name| environment.delete(name) }
      environment.delete("BUNDLE_GEMFILE") unless env.key?("BUNDLE_GEMFILE")
      environment.merge!(env)
      ruby_dir = File.dirname(rails_ruby)
      environment["PATH"] = "#{ruby_dir}#{File::PATH_SEPARATOR}#{environment.fetch('PATH', '')}"
      environment["RAILS_REPLAY_RUBY_BIN"] ||= rails_ruby
      started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
      stdout = +""
      stderr = +""
      status = nil
      timed_out = false
      begin
        Open3.popen3(environment, *actual, chdir: root) do |stdin, out, err, wait|
          stdin.close
          readers = [Thread.new { stdout = out.read }, Thread.new { stderr = err.read }]
          begin
            Timeout.timeout(timeout_seconds) { status = wait.value }
            readers.each(&:join)
          rescue Timeout::Error
            timed_out = true
            terminate_process(wait)
            readers.each do |reader|
              reader.join(1)
              reader.kill if reader.alive?
              reader.join
            end
          end
        end
      rescue Errno::ENOENT => error
        return { "stdout" => "", "stderr" => error.message, "exit_code" => nil,
                 "timed_out" => false, "duration_seconds" => 0.0, "error" => error.message }
      end
      {
        "stdout" => stdout,
        "stderr" => stderr,
        "exit_code" => timed_out ? nil : status&.exitstatus,
        "timed_out" => timed_out,
        "duration_seconds" => (Process.clock_gettime(Process::CLOCK_MONOTONIC) - started).round(3)
      }
    end

    def normalize_runner_result(result, id)
      unless result.is_a?(Hash)
        raise InvalidCatalog, "#{id}: injected command runner returned a non-object"
      end
      {
        "stdout" => result.fetch("stdout", result[:stdout]).to_s,
        "stderr" => result.fetch("stderr", result[:stderr]).to_s,
        "exit_code" => result.key?("exit_code") ? result["exit_code"] : result[:exit_code],
        "timed_out" => result.fetch("timed_out", result.fetch(:timed_out, false)) == true,
        "duration_seconds" => result.fetch("duration_seconds", result.fetch(:duration_seconds, 0.0)).to_f,
        "error" => result["error"] || result[:error]
      }
    rescue KeyError
      raise InvalidCatalog, "#{id}: injected command runner returned an incomplete result"
    end

    def terminate_process(wait)
      pid = wait.pid
      Process.kill("KILL", pid)
    rescue StandardError
      nil
    ensure
      begin
        wait.value if wait
      rescue StandardError
        nil
      end
    end

    def build_command_result(task_id:, id:, command:, environment:, result:, parsed_counts:, status:)
      {
        "id" => id,
        "task_id" => task_id,
        "argv" => command,
        "cwd" => ".",
        "environment" => environment,
        "exit_code" => result["exit_code"],
        "timed_out" => result["timed_out"] == true,
        "duration_seconds" => result["duration_seconds"],
        "stdout_sha256" => Digest::SHA256.hexdigest(result.fetch("stdout")),
        "stderr_sha256" => Digest::SHA256.hexdigest(result.fetch("stderr")),
        "status" => status,
        "parsed_counts" => parsed_counts
      }
    end

    def output_hashes_for(command_record)
      [
        { "path" => "command:#{command_record['id']}:stdout", "sha256" => command_record.fetch("stdout_sha256") },
        { "path" => "command:#{command_record['id']}:stderr", "sha256" => command_record.fetch("stderr_sha256") }
      ]
    end

    def parse_minitest_output(stdout)
      match = stdout.match(/(\d+) runs, (\d+) assertions, (\d+) failures, (\d+) errors, (\d+) skips/)
      return { "runs" => 0, "assertions" => 0, "failures" => 0, "errors" => 0, "skips" => 0 } unless match

      {
        "runs" => match[1].to_i,
        "assertions" => match[2].to_i,
        "failures" => match[3].to_i,
        "errors" => match[4].to_i,
        "skips" => match[5].to_i
      }
    end

    def derive_minitest_status(result, parsed)
      return "timeout" if result["timed_out"]
      return "error" if result["exit_code"].nil?
      return "failed" unless result["exit_code"].zero?
      return "passed" if parsed["runs"].to_i.positive? && parsed["failures"].to_i.zero? &&
                         parsed["errors"].to_i.zero? && parsed["skips"].to_i.zero?

      "unverified"
    end

    def parse_json_output(stdout, label)
      JSON.parse(stdout)
    rescue JSON::ParserError => error
      raise InvalidCatalog, "#{label}: output is not valid JSON: #{error.message}"
    end

    def verify_replay_payload!(payload, record, mode, expected)
      unless payload.is_a?(Hash) && payload["kind"] == "rf37_w3_db_replay_observation"
        raise InvalidCatalog, "#{record.fetch('id')} replay #{mode}: unexpected observation kind"
      end
      expected_status = mode == "buggy" ? "violation" : "safe"
      unless payload["record_id"] == record.fetch("id") && payload["scenario"] == record.fetch("scenario") &&
             payload["mode"] == mode && payload["seed"] == record.fetch("seed")
        raise InvalidCatalog, "#{record.fetch('id')} replay #{mode}: observation does not match saved record identity"
      end
      unless payload["actions_sha256"] == record.fetch("actions_sha256")
        raise InvalidCatalog, "#{record.fetch('id')} replay #{mode}: actions digest mismatch"
      end
      unless payload["status"] == expected_status && payload["status"] == expected.fetch("status") &&
             payload["violation_signature"] == expected["violation_signature"]
        raise InvalidCatalog, "#{record.fetch('id')} replay #{mode}: status/signature differs from independent expected actual"
      end
      unless payload["state"] == expected.fetch("state")
        raise InvalidCatalog, "#{record.fetch('id')} replay #{mode}: actual database state differs from independent expected actual"
      end
      computed_digest = Digest::SHA256.hexdigest(JSON.generate(payload.fetch("state")))
      unless payload["state_sha256"] == computed_digest
        raise InvalidCatalog, "#{record.fetch('id')} replay #{mode}: state_sha256 is stale"
      end
      runtime = payload["runtime"]
      unless runtime.is_a?(Hash) && runtime["ruby_version"].is_a?(String) &&
             runtime["activerecord_version"].is_a?(String) && runtime["database"] == "sqlite3:memory:"
        raise InvalidCatalog, "#{record.fetch('id')} replay #{mode}: runtime provenance is incomplete"
      end
      true
    end

    def validate_rspec_payload!(payload, record_id)
      summary = payload["summary"]
      examples = payload["examples"]
      unless summary.is_a?(Hash) && examples.is_a?(Array)
        raise InvalidCatalog, "#{record_id} RSpec payload has no summary/examples"
      end
      count = summary["example_count"].to_i
      failures = summary["failure_count"].to_i
      pending = summary["pending_count"].to_i
      outside = summary["errors_outside_of_examples_count"].to_i
      unless count == RSPEC_EXAMPLES_PER_RECORD && failures.zero? && pending.zero? && outside.zero?
        raise InvalidCatalog, "#{record_id} RSpec counts are not a clean #{RSPEC_EXAMPLES_PER_RECORD}-example run: #{summary.inspect}"
      end
      statuses = examples.map { |example| example["status"] }
      unless statuses.all?("passed")
        raise InvalidCatalog, "#{record_id} RSpec has non-passing examples: #{statuses.inspect}"
      end
      full_descriptions = examples.map { |example| example.fetch("full_description") }
      unless full_descriptions.all? { |description| description.include?(record_id) } &&
             full_descriptions.any? { |description| description.include?("buggy") } &&
             full_descriptions.any? { |description| description.include?("fixed") }
        raise InvalidCatalog, "#{record_id} RSpec did not execute the saved buggy/fixed examples"
      end
      {
        "examples" => count,
        "failures" => failures,
        "pending" => pending,
        "errors_outside_examples" => outside,
        "full_descriptions" => full_descriptions
      }
    end
  end
end
