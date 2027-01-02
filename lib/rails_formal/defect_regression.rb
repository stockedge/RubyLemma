# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "time"
require "timeout"
require "tmpdir"
require_relative "validation"
require_relative "verification_portfolio"

module RailsFormal
  # W-RF02.3 neutral buggy/fixed defect regression pipeline.
  #
  # Each bound pair runs the real ActiveRecord/SQLite runtime in buggy and
  # fixed modes, checks an independent normal control in both modes, minimizes
  # the counterexample through the RF37 minimization contract, re-runs the
  # minimized trace in an independent oracle process, generates a failing
  # RSpec regression, and runs a seeded property test on the fixed behavior.
  module DefectRegression
    class InvalidCatalog < ArgumentError; end

    SCHEMA_NAME = "defect-regression"
    DEFAULT_CATALOG = "rails_formal/defects/regressions.json"
    PRIORITY_CATALOG = "rails_formal/defects/priority_classes.json"
    DEFAULT_ORACLE = "tools/defect_regression_oracle.rb"
    ALLOWED_ACTIONS = %w[
      noop approve_leave update_tenant_record write_request_and_audit
      idempotent_write read_check commit_approve
    ].freeze
    REQUIRED_CLASSES = %w[
      authorization_omission tenant_boundary double_approval
      partial_commit_rollback retry_duplication toctou_race
    ].freeze
    MIN_PAIRS = 6
    MIN_PBT_TRIALS = 100
    RSPEC_GENERATOR = "rails_formal_defect_regression_rspec_v1"

    module_function

    def load_file(path)
      JSON.parse(File.read(path, encoding: "utf-8"))
    rescue JSON::ParserError => error
      raise InvalidCatalog, "invalid defect regression catalog JSON: #{error.message}"
    rescue Errno::ENOENT
      raise InvalidCatalog, "defect regression catalog file not found: #{path}"
    end

    def verify(root:, catalog_path: nil, document: nil, execute: false, command_runner: nil,
               rspec_runner: nil, timeout: 120, pbt_trials: 120, pbt_seed: 20261215,
               minimize: true, max_attempts: 500, rspec_dir: nil, now: Time.now.utc)
      root = File.expand_path(root)
      catalog_abs = File.expand_path(catalog_path || DEFAULT_CATALOG, root)
      document ||= load_file(catalog_abs)
      begin
        RailsFormal::Validation.defect_regression!(document)
      rescue ArgumentError => error
        raise InvalidCatalog, error.message
      end

      raise InvalidCatalog, "timeout must be a positive integer" unless timeout.is_a?(Integer) && timeout.positive?
      unless pbt_trials.is_a?(Integer) && pbt_trials >= MIN_PBT_TRIALS
        raise InvalidCatalog, "pbt_trials must be an integer >= #{MIN_PBT_TRIALS}"
      end
      raise InvalidCatalog, "max_attempts must be a positive integer" unless max_attempts.is_a?(Integer) && max_attempts.positive?
      raise InvalidCatalog, "pbt_seed must be an integer" unless pbt_seed.is_a?(Integer)

      required_classes = document.fetch("required_critical_defect_classes")
      unless required_classes.sort == REQUIRED_CLASSES.sort
        raise InvalidCatalog,
              "required_critical_defect_classes must list exactly the six W-RF02.2 critical classes"
      end

      fixture_files = validate_fixture_files!(root, document)
      oracle_path = validate_digest_file!(root, document.fetch("oracle"), "oracle")
      validate_environment!(root, document)
      features = validate_priority_catalog!(root, document, fixture_files)
      pairs = validate_pairs!(root, document, features)

      report = {
        "schema_version" => 1,
        "kind" => "rails_formal_defect_regression_verification",
        "status" => "validated",
        "catalog_version" => document.fetch("catalog_version"),
        "catalog_sha256" => Digest::SHA256.hexdigest(JSON.generate(document)),
        "source_issue" => document.fetch("source_issue"),
        "task_id" => document.fetch("task_id"),
        "verified_at" => parse_time(now).utc.iso8601,
        "fixture_files" => fixture_files,
        "oracle" => { "path" => document.dig("oracle", "path"), "sha256" => document.dig("oracle", "sha256") },
        "environment" => document.fetch("environment"),
        "evaluation_reuse" => document.fetch("evaluation_reuse"),
        "counts" => {
          "pairs" => pairs.length,
          "critical_defect_classes" => pairs.select { |pair| pair.fetch("critical") }
                                           .map { |pair| pair.fetch("defect_class") }.uniq.length,
          "noncritical_defect_classes" => pairs.reject { |pair| pair.fetch("critical") }
                                               .map { |pair| pair.fetch("defect_class") }.uniq.length,
          "required_critical_defect_classes" => REQUIRED_CLASSES.length,
          "real_oss_defects" => 0,
          "neutral_artificial_pairs" => pairs.length
        },
        "pairs" => pairs.map do |pair|
          {
            "id" => pair.fetch("id"),
            "defect_class" => pair.fetch("defect_class"),
            "feature_id" => pair.fetch("feature_id"),
            "priority" => pair.fetch("priority"),
            "critical" => pair.fetch("critical"),
            "provenance_kind" => pair.dig("provenance", "kind"),
            "real_defect_counted" => pair.dig("provenance", "real_defect_counted"),
            "target_property" => pair.fetch("target_property"),
            "required_methods_by_33" => required_methods_for(pair)
          }
        end,
        "limitations" => document.fetch("limitations"),
        "execution" => execute ? {
          "status" => "not_run"
        } : {
          "status" => "not_run",
          "reason" => "catalog and digest verification ran without --execute"
        }
      }

      if execute
        execution = execute_pipeline!(
          root: root, catalog_abs: catalog_abs, document: document, pairs_raw: document.fetch("pairs"),
          oracle_path: oracle_path, command_runner: command_runner, rspec_runner: rspec_runner,
          timeout: timeout, pbt_trials: pbt_trials, pbt_seed: pbt_seed, minimize: minimize,
          max_attempts: max_attempts, rspec_dir: rspec_dir
        )
        report["execution"] = execution
      end
      report
    end

    def validate_fixture_files!(root, document)
      seen = {}
      rows = document.fetch("fixture_files").map do |entry|
        path = entry.fetch("path")
        raise InvalidCatalog, "duplicate fixture file #{path}" if seen[path]
        seen[path] = true
        abs = validate_digest_file!(root, entry, "fixture file #{path}")
        { "path" => path, "sha256" => entry.fetch("sha256"), "verified" => true, "absolute_path" => abs }
      end
      priority = rows.find { |row| row.fetch("path") == PRIORITY_CATALOG }
      raise InvalidCatalog, "priority catalog #{PRIORITY_CATALOG} must be digest-bound" unless priority

      rows.map { |row| row.reject { |key, _value| key == "absolute_path" } }
    end

    def validate_digest_file!(root, entry, label)
      path = entry.fetch("path")
      abs = repository_file!(root, path, "#{label} path")
      raise InvalidCatalog, "#{label} is missing: #{path}" unless File.file?(abs)
      actual = file_sha256(abs)
      unless actual == entry.fetch("sha256")
        raise InvalidCatalog, "#{label} digest changed: #{path}"
      end
      abs
    end

    def validate_environment!(root, document)
      environment = document.fetch("environment")
      lock = environment.fetch("lockfile")
      lock_abs = validate_digest_file!(root, lock, "environment lockfile")
      content = File.read(lock_abs, encoding: "utf-8")
      ruby_match = content.match(/^RUBY VERSION\s+ruby\s+(\S+)/)
      bundler_match = content.match(/^BUNDLED WITH\s+(\S+)/)
      expected_runtime = environment.dig("runtime", "version")
      expected_bundler = environment.dig("bundler", "version")
      unless ruby_match && ruby_match[1] == expected_runtime
        raise InvalidCatalog, "runtime version #{expected_runtime.inspect} does not match Gemfile.lock"
      end
      unless bundler_match && bundler_match[1] == expected_bundler
        raise InvalidCatalog, "bundler version #{expected_bundler.inspect} does not match Gemfile.lock"
      end
      environment.fetch("dependencies").each do |dependency|
        name = dependency.fetch("name")
        version = dependency.fetch("version")
        pattern = /^    #{Regexp.escape(name)} \(#{Regexp.escape(version)}\)\s*$/
        raise InvalidCatalog, "dependency #{name} #{version} is not pinned in Gemfile.lock" unless content.match?(pattern)
      end
      database = environment.fetch("database")
      raise InvalidCatalog, "environment database adapter must be sqlite3" unless database["adapter"] == "sqlite3"
      raise InvalidCatalog, "environment database mode must be in_memory" unless database["mode"] == "in_memory"
      true
    end

    def validate_priority_catalog!(root, document, fixture_files)
      priority_entry = fixture_files.find { |row| row.fetch("path") == PRIORITY_CATALOG }
      priority_path = File.join(root, PRIORITY_CATALOG)
      priority = JSON.parse(File.read(priority_path, encoding: "utf-8"))
      features = priority.fetch("features").to_h { |feature| [feature.fetch("id"), feature] }
      raise InvalidCatalog, "priority catalog has no features" if features.empty?
      raise InvalidCatalog, "priority catalog digest is not verified" unless priority_entry

      features
    rescue JSON::ParserError => error
      raise InvalidCatalog, "invalid priority catalog JSON: #{error.message}"
    end

    def validate_pairs!(root, document, features)
      raw_pairs = document.fetch("pairs")
      raise InvalidCatalog, "at least #{MIN_PAIRS} defect pairs are required" if raw_pairs.length < MIN_PAIRS

      ids = {}
      classes = {}
      pairs = raw_pairs.map do |pair|
        id = pair.fetch("id")
        raise InvalidCatalog, "duplicate defect pair id #{id}" if ids[id]
        ids[id] = true

        defect_class = pair.fetch("defect_class")
        classes[defect_class] = (classes[defect_class] || 0) + 1
        feature = features[pair.fetch("feature_id")]
        raise InvalidCatalog, "#{id}: unknown priority feature #{pair['feature_id']}" unless feature
        unless Array(feature["defect_classes"]).include?(defect_class)
          raise InvalidCatalog, "#{id}: priority feature #{feature['id']} does not register #{defect_class}"
        end
        expected_critical = pair["priority"] == "P0"
        unless pair["critical"] == expected_critical
          raise InvalidCatalog, "#{id}: critical flag #{pair['critical'].inspect} disagrees with priority #{pair['priority'].inspect}"
        end
        unless feature["priority"] == pair["priority"] && feature["critical"] == pair["critical"]
          raise InvalidCatalog, "#{id}: priority/critical disagrees with priority feature #{feature['id']}"
        end

        provenance = pair.fetch("provenance")
        unless provenance["kind"] == "neutral_artificial" &&
               provenance["real_defect_counted"] == false &&
               provenance["basis"] == "neutral_artificial"
          raise InvalidCatalog, "#{id}: only neutral artificial pairs are allowed and none may count as real defects"
        end

        target = pair.fetch("target_property")
        expected_signature = target.fetch("failure_signature")
        unless expected_signature.start_with?("defect_regression:#{defect_class}:")
          raise InvalidCatalog, "#{id}: failure signature must bind the defect class"
        end
        unless target["expected_buggy_status"] == "violation" && target["expected_fixed_status"] == "safe"
          raise InvalidCatalog, "#{id}: expected buggy/fixed statuses must be violation and safe"
        end

        if pair.dig("buggy_revision", "behavior").to_s.strip == pair.dig("fixed_revision", "behavior").to_s.strip
          raise InvalidCatalog, "#{id}: buggy and fixed behaviors must differ"
        end
        %w[buggy_revision fixed_revision].each do |key|
          revision = pair.fetch(key)
          source_abs = repository_file!(root, revision.fetch("file"), "#{id}: #{key} file")
          raise InvalidCatalog, "#{id}: #{key} source is missing" unless File.file?(source_abs)
          source = File.read(source_abs, encoding: "utf-8")
          symbol = revision.fetch("symbol")
          unless source.match?(/^\s*def\s+#{Regexp.escape(symbol)}\b/)
            raise InvalidCatalog, "#{id}: #{key} symbol #{symbol.inspect} is not defined in #{revision['file']}"
          end
        end

        input_db = pair.dig("input", "db")
        env_db = document.dig("environment", "database")
        unless input_db["engine"] == env_db["adapter"] && input_db["mode"] == env_db["mode"]
          raise InvalidCatalog, "#{id}: input database does not match environment database"
        end

        counter = pair.fetch("counterexample")
        validate_actions!(counter.fetch("actions"), "#{id}: counterexample.actions")
        validate_actions!(pair.dig("normal_control", "actions"), "#{id}: normal_control.actions")
        if pair.dig("normal_control", "expected_observations").to_a.empty?
          raise InvalidCatalog, "#{id}: normal_control.expected_observations must be nonempty"
        end

        required_methods_for(pair)
        pair
      end

      missing_classes = REQUIRED_CLASSES - classes.keys
      raise InvalidCatalog, "missing required critical defect classes: #{missing_classes.join(', ')}" unless missing_classes.empty?
      critical_classes = pairs.select { |pair| pair.fetch("critical") }.map { |pair| pair.fetch("defect_class") }.uniq
      missing_critical = REQUIRED_CLASSES - critical_classes
      unless missing_critical.empty?
        raise InvalidCatalog, "required defect classes must be critical P0 pairs: #{missing_critical.join(', ')}"
      end
      pairs
    end

    def validate_actions!(actions, label)
      raise InvalidCatalog, "#{label} must be a nonempty array" unless actions.is_a?(Array) && !actions.empty?
      actions.each_with_index do |action, index|
        raise InvalidCatalog, "#{label}[#{index}] must be an object" unless action.is_a?(Hash)
        type = action["type"]
        unless ALLOWED_ACTIONS.include?(type)
          raise InvalidCatalog, "#{label}[#{index}] has unsupported action type #{type.inspect}"
        end
      end
      true
    end

    def required_methods_for(pair)
      RailsFormal::VerificationPortfolio.required_methods(pair.fetch("risks"))
    rescue RailsFormal::VerificationPortfolio::InvalidPlan => error
      raise InvalidCatalog, "#{pair['id']}: #33 risk plan is invalid: #{error.message}"
    end

    def execute_pipeline!(root:, catalog_abs:, document:, pairs_raw:, oracle_path:, command_runner:,
                          rspec_runner:, timeout:, pbt_trials:, pbt_seed:, minimize:, max_attempts:,
                          rspec_dir:)
      count = ->(rows, key, value) { rows.count { |row| row.dig(*key) == value } }
      rows = pairs_raw.map do |pair|
        execute_pair!(
          root: root, catalog_abs: catalog_abs, document: document, pair: pair, oracle_path: oracle_path,
          command_runner: command_runner, rspec_runner: rspec_runner, timeout: timeout,
          pbt_trials: pbt_trials, pbt_seed: pbt_seed, minimize: minimize, max_attempts: max_attempts,
          rspec_dir: rspec_dir
        )
      end
      required_followups = rows.flat_map do |row|
        row.fetch("follow_up").filter_map do |method, entry|
          method if entry["required_by_33"] && entry["status"] != "passed"
        end
      end.uniq.sort
      {
        "status" => "executed",
        "regression_status" => "passed",
        "proof_status" => "not_proved",
        "counts" => {
          "pairs" => rows.length,
          "buggy_reproduced" => count.call(rows, %w[buggy_replay status], "violation"),
          "fixed_safe" => count.call(rows, %w[fixed_replay status], "safe"),
          "normal_control_passed_both" => rows.count { |row|
            row.dig("normal_control", "buggy", "passed") == true &&
              row.dig("normal_control", "fixed", "passed") == true
          },
          "minimized" => rows.count { |row| row.dig("minimization", "status") == "minimized" },
          "minimized_buggy_reproduced" => count.call(rows, %w[minimization buggy_replay status], "violation"),
          "minimized_fixed_safe" => count.call(rows, %w[minimization fixed_replay status], "safe"),
          "rspec_failed_buggy" => rows.count { |row| row.dig("rspec", "buggy_run", "classification") == "expected_failure" },
          "rspec_passed_fixed" => rows.count { |row| row.dig("rspec", "fixed_run", "classification") == "passed" },
          "pbt_fixed_passed" => rows.count { |row| row.dig("pbt", "fixed", "failed") == 0 && row.dig("pbt", "fixed", "passed") == pbt_trials },
          "pbt_buggy_detected" => rows.count { |row| row.dig("pbt", "buggy", "failed").to_i.positive? },
          "follow_up_not_run_pairs" => rows.count { |row| row.fetch("follow_up").values.any? { |entry| entry["required_by_33"] && entry["status"] != "passed" } }
        },
        "required_follow_up_methods_not_passed" => required_followups,
        "pairs" => rows
      }
    end

    def execute_pair!(root:, catalog_abs:, document:, pair:, oracle_path:, command_runner:, rspec_runner:,
                      timeout:, pbt_trials:, pbt_seed:, minimize:, max_attempts:, rspec_dir:)
      id = pair.fetch("id")
      scenario = pair.fetch("defect_class")
      expected_signature = pair.dig("target_property", "failure_signature")
      original_actions = pair.dig("counterexample", "actions")
      expected_control = pair.dig("normal_control", "expected_observations")

      buggy_original = run_oracle!(
        root: root, catalog_abs: catalog_abs, oracle_path: oracle_path, pair_id: id, mode: "buggy",
        actions: nil, command_runner: command_runner, timeout: timeout, document: document
      )
      validate_oracle_result!(id, buggy_original, mode: "buggy", expected_status: "violation",
                              expected_signature: expected_signature, actions: original_actions,
                              expected_control: expected_control, label: "buggy original")

      fixed_original = run_oracle!(
        root: root, catalog_abs: catalog_abs, oracle_path: oracle_path, pair_id: id, mode: "fixed",
        actions: nil, command_runner: command_runner, timeout: timeout, document: document
      )
      validate_oracle_result!(id, fixed_original, mode: "fixed", expected_status: "safe",
                              expected_signature: nil, actions: original_actions,
                              expected_control: expected_control, label: "fixed original")

      minimization = if minimize
        minimize_counterexample!(pair, max_attempts)
      else
        {
          "status" => "not_run", "minimized" => false, "actions" => original_actions,
          "minimization" => { "actions_removed" => 0, "values_rewritten" => 0, "reverified" => false },
          "search" => { "executed_attempts" => 0, "bounds" => { "max_attempts" => max_attempts },
                        "termination" => "not_requested", "unexplored" => ["minimization not requested"] }
        }
      end
      minimized_actions = minimization.fetch("actions")
      if minimize
        unless minimization["status"] == "minimized" && minimization["minimized"] == true &&
               minimization.dig("minimization", "reverified") == true &&
               minimization["replay_status"] == "reproduced"
          raise InvalidCatalog, "#{id}: counterexample minimization did not complete with a reverified local minimum"
        end
        raise InvalidCatalog, "#{id}: minimization returned an empty action sequence" if minimized_actions.empty?
        if minimized_actions.length > original_actions.length
          raise InvalidCatalog, "#{id}: minimization increased action count"
        end
      end

      buggy_minimized = run_oracle!(
        root: root, catalog_abs: catalog_abs, oracle_path: oracle_path, pair_id: id, mode: "buggy",
        actions: minimized_actions, command_runner: command_runner, timeout: timeout, document: document
      )
      validate_oracle_result!(id, buggy_minimized, mode: "buggy", expected_status: "violation",
                              expected_signature: expected_signature, actions: minimized_actions,
                              expected_control: expected_control, label: "buggy minimized")

      fixed_minimized = run_oracle!(
        root: root, catalog_abs: catalog_abs, oracle_path: oracle_path, pair_id: id, mode: "fixed",
        actions: minimized_actions, command_runner: command_runner, timeout: timeout, document: document
      )
      validate_oracle_result!(id, fixed_minimized, mode: "fixed", expected_status: "safe",
                              expected_signature: nil, actions: minimized_actions,
                              expected_control: expected_control, label: "fixed minimized")

      spec_source = generate_rspec(pair, minimized_actions)
      spec_path, persistent = write_generated_rspec(root, id, spec_source, rspec_dir)
      begin
        raise InvalidCatalog, "#{id}: changed generated spec" unless File.binread(spec_path) == spec_source.b
        rspec_buggy = run_rspec!(
          root: root, spec_path: spec_path, mode: "buggy", timeout: timeout, runner: rspec_runner
        )
        raise InvalidCatalog, "#{id}: changed generated spec" unless File.binread(spec_path) == spec_source.b
        rspec_fixed = run_rspec!(
          root: root, spec_path: spec_path, mode: "fixed", timeout: timeout, runner: rspec_runner
        )
        raise InvalidCatalog, "#{id}: changed generated spec" unless File.binread(spec_path) == spec_source.b
      ensure
        File.delete(spec_path) if !persistent && File.file?(spec_path)
      end
      unless rspec_buggy["classification"] == "expected_failure" &&
             rspec_buggy["examples"] == 1 && rspec_buggy["failures"] == 1 && rspec_buggy["errors"] == 0
        raise InvalidCatalog, "#{id}: generated RSpec did not fail on buggy mode as expected: #{rspec_buggy.inspect}"
      end
      unless rspec_fixed["classification"] == "passed" &&
             rspec_fixed["examples"] == 1 && rspec_fixed["failures"] == 0 && rspec_fixed["errors"] == 0
        raise InvalidCatalog, "#{id}: generated RSpec did not pass on fixed mode: #{rspec_fixed.inspect}"
      end

      load_fixture_app!
      pbt_fixed = DefectRegressionFixture.run_pbt(
        scenario: scenario, mode: "fixed", seed: pbt_seed, trials: pbt_trials
      )
      pbt_buggy = DefectRegressionFixture.run_pbt(
        scenario: scenario, mode: "buggy", seed: pbt_seed, trials: pbt_trials
      )
      unless pbt_fixed["trials"] == pbt_trials && pbt_fixed["failed"].zero? && pbt_fixed["passed"] == pbt_trials
        raise InvalidCatalog, "#{id}: fixed-mode PBT failed #{pbt_fixed['failed']} of #{pbt_fixed['trials']} trials"
      end

      required = required_methods_for(pair)
      follow_up = build_follow_up(required, id, scenario)

      {
        "id" => id,
        "defect_class" => scenario,
        "feature_id" => pair.fetch("feature_id"),
        "status" => "passed",
        "required_methods_by_33" => required,
        "buggy_replay" => summarize_oracle(buggy_original),
        "fixed_replay" => summarize_oracle(fixed_original),
        "normal_control" => {
          "buggy" => {
            "passed" => true,
            "status" => buggy_original.dig("normal_control", "status"),
            "expected_observations_match" => true,
            "observations" => buggy_original.dig("normal_control", "observations")
          },
          "fixed" => {
            "passed" => true,
            "status" => fixed_original.dig("normal_control", "status"),
            "expected_observations_match" => true,
            "observations" => fixed_original.dig("normal_control", "observations")
          }
        },
        "minimization" => {
          "tool" => "RailsFormal::VerificationPortfolio.minimize_counterexample",
          "status" => minimization["status"],
          "minimized" => minimization["minimized"],
          "actions" => minimized_actions,
          "actions_removed" => minimization.dig("minimization", "actions_removed"),
          "values_rewritten" => minimization.dig("minimization", "values_rewritten"),
          "reverified" => minimization.dig("minimization", "reverified"),
          "attempts" => minimization.dig("search", "executed_attempts"),
          "search" => {
            "bounds" => minimization.dig("search", "bounds"),
            "termination" => minimization.dig("search", "termination"),
            "unexplored" => minimization.dig("search", "unexplored")
          },
          "buggy_replay" => summarize_oracle(buggy_minimized),
          "fixed_replay" => summarize_oracle(fixed_minimized)
        },
        "rspec" => {
          "required_by_33" => required.include?("normal_test"),
          "generator" => RSPEC_GENERATOR,
          "source_sha256" => Digest::SHA256.hexdigest(spec_source),
          "source" => spec_source,
          "persisted_path" => persistent ? relative_to(root, spec_path) : nil,
          "buggy_run" => rspec_buggy,
          "fixed_run" => rspec_fixed
        },
        "pbt" => {
          "required_by_33" => required.include?("pbt"),
          "seed" => pbt_seed,
          "trials" => pbt_trials,
          "fixed" => pbt_fixed,
          "buggy" => pbt_buggy,
          "status" => "passed"
        },
        "follow_up" => follow_up,
        "limitations" => [
          "This pair is a neutral artificial defect, not a real OSS defect.",
          "Runtime evidence is ActiveRecord #{document.dig('environment', 'dependencies').find { |d| d['name'] == 'activerecord' }&.fetch('version')} with SQLite in-memory; PostgreSQL and general Rails controller/HTTP refinement are out of scope."
        ]
      }
    end

    def summarize_oracle(result)
      {
        "status" => result.dig("counterexample", "status"),
        "violation_signature" => result.dig("counterexample", "violation_signature"),
        "executed_steps" => result.dig("counterexample", "executed_steps"),
        "actions_sha256" => result["actions_sha256"],
        "runtime" => result["runtime"],
        "stdout_sha256" => result["stdout_sha256"],
        "stderr_sha256" => result["stderr_sha256"],
        "exit_status" => result["exit_status"]
      }
    end

    def validate_oracle_result!(id, result, mode:, expected_status:, expected_signature:, actions:,
                                expected_control:, label:)
      unless result["kind"] == "rails_formal_defect_regression_oracle_result" &&
             result["mode"] == mode && result["pair_id"] == id
        raise InvalidCatalog, "#{id}: #{label} oracle returned a mismatched document"
      end
      runtime = result.fetch("runtime")
      unless runtime["provenance"] == "rails_active_record_sqlite" && runtime["framework"] == "rails_active_record"
        raise InvalidCatalog, "#{id}: #{label} did not report ActiveRecord/SQLite runtime provenance"
      end
      counter = result.fetch("counterexample")
      unless counter["status"] == expected_status && counter["violation_signature"] == expected_signature
        raise InvalidCatalog,
              "#{id}: #{label} expected #{expected_status}/#{expected_signature.inspect} got #{counter['status']}/#{counter['violation_signature'].inspect}"
      end
      unless counter["executed_steps"].is_a?(Integer) && counter["executed_steps"].positive? &&
             counter["executed_steps"] <= actions.length && counter["actions"] == actions
        raise InvalidCatalog, "#{id}: #{label} did not execute the recorded actions"
      end
      unless counter["abnormal"].nil?
        raise InvalidCatalog, "#{id}: #{label} ended abnormally: #{counter['abnormal'].inspect}"
      end

      control = result.fetch("normal_control")
      unless control["status"] == "safe" && control["violation_signature"].nil?
        raise InvalidCatalog, "#{id}: #{label} normal control did not remain safe"
      end
      unless observations_match?(control.fetch("observations"), expected_control)
        raise InvalidCatalog,
              "#{id}: #{label} normal control observations differ from independent expectations: #{control['observations'].inspect}"
      end
      true
    end

    def observations_match?(observed, expected)
      return false unless observed.is_a?(Hash) && expected.is_a?(Hash)

      expected.all? do |key, value|
        observed.key?(key) &&
          (value.is_a?(Hash) ? observations_match?(observed[key], value) : observed[key] == value)
      end
    end

    def run_oracle!(root:, catalog_abs:, oracle_path:, pair_id:, mode:, actions:, command_runner:, timeout:,
                    document:)
      Dir.mktmpdir("defect-regression-actions-") do |directory|
        command = [
          RbConfig.ruby, oracle_path,
          "--root", root,
          "--catalog", catalog_abs,
          "--pair-id", pair_id,
          "--mode", mode
        ]
        if actions
          actions_path = File.join(directory, "actions.json")
          File.write(actions_path, JSON.generate(actions))
          command += ["--actions-file", actions_path]
        end
        stdout, stderr, status = execute_command(command, root, timeout, {}, command_runner, label: "oracle #{pair_id} #{mode}")
        unless status && status.success?
          detail = stderr.to_s.strip
          detail = stdout.to_s.strip if detail.empty?
          raise InvalidCatalog, "#{pair_id}: #{mode} oracle failed with exit #{status && status.exitstatus}: #{detail}"
        end
        parsed = begin
          JSON.parse(stdout.to_s)
        rescue JSON::ParserError => error
          raise InvalidCatalog, "#{pair_id}: #{mode} oracle output is not JSON: #{error.message}"
        end
        raise InvalidCatalog, "#{pair_id}: #{mode} oracle output must be an object" unless parsed.is_a?(Hash)

        runtime = parsed.fetch("runtime")
        expected_rails = document.dig("environment", "dependencies").find { |row| row["name"] == "rails" }&.fetch("version")
        expected_activerecord = document.dig("environment", "dependencies").find { |row| row["name"] == "activerecord" }&.fetch("version")
        expected_sqlite = document.dig("environment", "dependencies").find { |row| row["name"] == "sqlite3" }&.fetch("version")
        unless runtime["rails_version"] == expected_rails &&
               runtime["activerecord_version"] == expected_activerecord &&
               runtime["sqlite3_gem_version"] == expected_sqlite
          raise InvalidCatalog, "#{pair_id}: #{mode} oracle dependency versions differ from catalog"
        end
        parsed.merge(
          "stdout_sha256" => Digest::SHA256.hexdigest(stdout.to_s),
          "stderr_sha256" => Digest::SHA256.hexdigest(stderr.to_s),
          "exit_status" => status.exitstatus
        )
      end
    rescue Timeout::Error
      raise InvalidCatalog, "#{pair_id}: #{mode} oracle timed out after #{timeout} seconds"
    end

    def execute_command(command, root, timeout, env, command_runner, label:)
      if command_runner
        result = command_runner.call(command, root, timeout, env)
        unless result.is_a?(Array) && result.length == 3
          raise InvalidCatalog, "#{label}: command_runner must return [stdout, stderr, status]"
        end
        result
      else
        Timeout.timeout(timeout) { Open3.capture3(env, *command, chdir: root) }
      end
    end

    def minimize_counterexample!(pair, max_attempts)
      id = pair.fetch("id")
      scenario = pair.fetch("defect_class")
      actions = pair.dig("counterexample", "actions")
      values = pair.dig("counterexample", "values")
      signature = pair.dig("target_property", "failure_signature")
      load_fixture_app!
      replay = lambda do |actions:, values:|
        unless values["scenario"] == scenario
          return { "status" => "invalid_domain", "violation_signature" => "invalid_domain" }
        end
        DefectRegressionFixture.replay(scenario: scenario, actions: actions, mode: "buggy")
      end
      valid_candidate = lambda do |actions:, values:|
        values["scenario"] == scenario && actions.is_a?(Array) && !actions.empty? &&
          actions.all? { |action| action.is_a?(Hash) && ALLOWED_ACTIONS.include?(action["type"]) }
      rescue StandardError
        false
      end
      report = RailsFormal::VerificationPortfolio.minimize_counterexample(
        actions: actions,
        values: values,
        replay: replay,
        seed: 37,
        valid_candidate: valid_candidate,
        property_sha256: Digest::SHA256.hexdigest(JSON.generate(pair.fetch("target_property"))),
        initial_state: { "db" => pair.dig("input", "db"), "schedule" => pair.dig("input", "schedule") },
        preconditions: [
          "db engine sqlite3 in_memory",
          "all action types are declared neutral fixture actions",
          "normal control expected observations are authored independently in the catalog"
        ],
        max_attempts: max_attempts
      )
      unless report["status"] == "minimized" && report.dig("minimization", "signature") == signature
        raise InvalidCatalog, "#{id}: minimization did not retain the expected violation signature"
      end
      report
    rescue RailsFormal::VerificationPortfolio::InvalidExplorationReport => error
      raise InvalidCatalog, "#{id}: counterexample minimization failed: #{error.message}"
    end

    def load_fixture_app!
      return if defined?(DefectRegressionFixture)

      require_relative "../../test/fixtures/defect_regression/neutral_buggy_fixed_app"
    end

    def generate_rspec(pair, actions)
      id = pair.fetch("id")
      scenario = pair.fetch("defect_class")
      property_id = pair.dig("target_property", "id")
      actions_literal = JSON.generate(actions).inspect
      <<~RUBY
        # frozen_string_literal: true
        # Generated by #{RSPEC_GENERATOR} for issue #199 W-RF02.3.
        # The minimized counterexample must be safe only in fixed mode.
        require "json"

        root = File.expand_path(ENV.fetch("DEFECT_REGRESSION_ROOT", Dir.pwd))
        require File.join(root, "test/fixtures/defect_regression/neutral_buggy_fixed_app")

        RSpec.describe "defect regression #{id} (#{scenario})" do
          it "reproduces #{property_id} without violation in fixed mode" do
            mode = ENV.fetch("DEFECT_REGRESSION_MODE")
            actions = JSON.parse(#{actions_literal})
            result = DefectRegressionFixture.replay(
              scenario: #{scenario.inspect}, actions: actions, mode: mode
            )
            if result["status"] == "violation" && result["violation_signature"] != #{pair.dig("target_property", "failure_signature").inspect}
              raise "unexpected violation signature"
            end
            expect(result["status"]).to eq("safe")
            expect(result["violation_signature"]).to be_nil
          end
        end
      RUBY
    end

    def write_generated_rspec(root, id, source, rspec_dir)
      if rspec_dir
        directory = File.expand_path(rspec_dir, root)
        FileUtils.mkdir_p(directory)
        path = File.join(directory, "#{id}_regression_spec.rb")
        File.binwrite(path, source)
        [path, true]
      else
        directory = Dir.mktmpdir("defect-regression-rspec-")
        path = File.join(directory, "#{id}_regression_spec.rb")
        File.binwrite(path, source)
        [path, false]
      end
    end

    def run_rspec!(root:, spec_path:, mode:, timeout:, runner:)
      env = {
        "DEFECT_REGRESSION_MODE" => mode,
        "DEFECT_REGRESSION_ROOT" => root,
        "BUNDLE_GEMFILE" => File.join(root, "rails_example/Gemfile")
      }
      command = [RbConfig.ruby, rspec_bin, spec_path, "--format", "json", "--no-color"]
      stdout, stderr, status, payload = Dir.mktmpdir("rf02-rspec-output") do |dir|
        path = File.join(dir, "result.json")
        command.concat(["--out", path])
        out, err, code = execute_command(command, root, timeout, env, runner, label: "rspec #{File.basename(spec_path)} #{mode}")
        # Rails logs share stdout. Only the RSpec formatter writes this file.
        bytes = runner ? out : (File.file?(path) ? File.binread(path) : "")
        [out, err, code, bytes]
      end
      begin
        report = JSON.parse(payload)
      rescue JSON::ParserError
        report = nil
      end
      report = {} unless report.is_a?(Hash)
      summary = report["summary"]
      summary = {} unless summary.is_a?(Hash)
      examples, failures, errors, pending = summary.values_at(
        "example_count", "failure_count", "errors_outside_of_examples_count", "pending_count"
      )
      rows = report["examples"]
      row = rows.first if rows.is_a?(Array) && rows.length == 1
      complete = [examples, failures, errors, pending].all? { |count| count.is_a?(Integer) } &&
                 examples == 1 && errors.zero? && pending.zero? && row.is_a?(Hash) &&
                 row["file_path"].is_a?(String) && !row["file_path"].include?("\0") &&
                 File.expand_path(row["file_path"], root) == File.expand_path(spec_path, root)
      classification = "unexpected"
      if complete && status
        exception = row["exception"]
        if status.exitstatus == 0 && failures.zero? && row["status"] == "passed" && exception.nil?
          classification = "passed"
        elsif status.exitstatus == 1 && failures == 1 && row["status"] == "failed" &&
              exception.is_a?(Hash) && exception["class"] == "RSpec::Expectations::ExpectationNotMetError" &&
              exception["message"].to_s.strip.match?(/\Aexpected: "safe"\s+got: "violation"(?:\s|\z)/)
          classification = "expected_failure"
        end
      end

      {
        "mode" => mode,
        "command" => ["ruby", relative_to(root, rspec_bin), relative_to(root, spec_path), "--format", "json", "--no-color", "--out", "<temporary>/result.json"],
        "formatter_sha256" => Digest::SHA256.hexdigest(payload),
        "exit_status" => status && status.exitstatus,
        "classification" => classification,
        "examples" => examples,
        "failures" => failures,
        "errors" => errors,
        "stdout_sha256" => Digest::SHA256.hexdigest(stdout.to_s),
        "stderr_sha256" => Digest::SHA256.hexdigest(stderr.to_s),
        "pending" => pending, "summary_line" => report["summary_line"]
      }
    rescue Timeout::Error
      raise InvalidCatalog, "generated RSpec timed out after #{timeout} seconds"
    end

    def rspec_bin
      @rspec_bin ||= begin
        Gem.bin_path("rspec-core", "rspec")
      rescue Gem::Exception
        "rspec"
      end
    end

    def build_follow_up(required, id, _scenario)
      reasons = {
        "model_check" => "#33 risk matrix requires model_check for this property; Quint/model-check of this neutral fixture was not executed in W-RF02.3 and is not claimed as passed (#{id}).",
        "theorem" => "#33 risk matrix requires a theorem for this property; no Lean theorem for this neutral fixture implementation was proved in W-RF02.3, and existing Rails/Lean proofs cover other models (#{id}).",
        "contract_test" => "#33 risk matrix requires a contract test; not executed for this neutral fixture pair (#{id}).",
        "differential" => "#33 risk matrix requires differential verification; not executed for this neutral fixture pair (#{id})."
      }
      tools = {
        "model_check" => "quint",
        "theorem" => "lean",
        "contract_test" => "contract_test",
        "differential" => "differential"
      }
      {
        "normal_test" => {
          "required_by_33" => required.include?("normal_test"),
          "status" => required.include?("normal_test") ? "passed" : "not_required",
          "evidence" => "generated RSpec fails on buggy and passes on fixed"
        },
        "pbt" => {
          "required_by_33" => required.include?("pbt"),
          "status" => required.include?("pbt") ? "passed" : "not_required",
          "evidence" => "seeded PBT fixed-mode passed all trials"
        },
        "model_check" => {
          "required_by_33" => required.include?("model_check"),
          "tool" => tools.fetch("model_check"),
          "status" => "not_run",
          "reason" => reasons.fetch("model_check")
        },
        "theorem" => {
          "required_by_33" => required.include?("theorem"),
          "tool" => tools.fetch("theorem"),
          "status" => "not_run",
          "reason" => reasons.fetch("theorem")
        },
        "contract_test" => {
          "required_by_33" => required.include?("contract_test"),
          "tool" => tools.fetch("contract_test"),
          "status" => required.include?("contract_test") ? "not_run" : "not_required",
          "reason" => reasons.fetch("contract_test")
        },
        "differential" => {
          "required_by_33" => required.include?("differential"),
          "tool" => tools.fetch("differential"),
          "status" => required.include?("differential") ? "not_run" : "not_required",
          "reason" => reasons.fetch("differential")
        }
      }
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

    def relative_to(root, path)
      path.to_s.tr("\\", "/").sub("#{File.expand_path(root).tr('\\', '/')}/", "")
    end

    def file_sha256(path)
      Digest::SHA256.hexdigest(File.binread(path).gsub("\r\n", "\n"))
    end

    def parse_time(value)
      return value.utc if value.is_a?(Time)
      Time.iso8601(value.to_s)
    rescue ArgumentError
      Time.now.utc
    end
  end
end
