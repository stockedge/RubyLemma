# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "time"
require "tmpdir"

require_relative "semantic_diff"
require_relative "neutral_rails_demo"
require_relative "extraction_candidates"
require_relative "validation"

module RailsFormal
  # RF40.W3 / RF.40.C1: connect the finite-domain semantic diff (W1/W2) to
  # old/new source spans, an actual isolated Rails-style implementation witness
  # (reusing #198 NeutralRailsDemo/NeutralRuntime), #200 extraction candidate
  # spans, explicit allowed-spec-change assessment, unverified scope, and the
  # #84/#95 evidence contract.
  #
  # All observations are produced by executing the two checked-out neutral
  # implementations in separate isolated copies and comparing them with
  # independently authored expectations. Self-reported witness flags, skipped or
  # unexecuted commands, empty domains, stale digests, and expectation
  # mismatches never become a successful report.
  module SemanticDiffEvidence
    VERSION = "1.0.0"
    SCHEMA_VERSION = 1
    KIND = "rails_formal_semantic_diff_evidence"
    PLAN_KIND = "rails_formal_rf40_w3_plan"
    EXPECTATION_KIND = "rails_formal_rf40_w3_witness_expectations"
    SCENARIO_KIND = "rails_formal_rf40_w3_witness_scenarios"
    OBSERVATION_KIND = "rails_formal_rf40_w3_witness_observations"
    DEFAULT_PLAN = "rails_formal/evidence/rf40_w3_plan.json"
    HASH_PATTERN = /\A[0-9a-f]{64}\z/
    STATUSES = %w[valid incomplete rejected].freeze
    REQUIRED_REPORT_FIELDS = %w[
      issue_id criterion_id task_id feature_id language profile commit
      commands tool_versions input_artifact_hashes output_artifact_hashes
      proof_name_and_type axioms assumptions TCB test_counts
      native_observations counterexamples status reason
    ].freeze

    class InvalidPlan < ArgumentError; end

    module_function

    def verify(root:, plan_path: nil, plan: nil, run_regressions: true, now: Time.now.utc)
      root = File.expand_path(root)
      plan_abs = File.expand_path(plan_path || DEFAULT_PLAN, root)
      document = plan || load_json(plan_abs, "RF40.W3 plan")
      validate_plan_shape!(document)

      blockers = []
      gaps = []
      counterexamples = []
      input_hashes = {}
      if plan_path && File.file?(plan_abs)
        input_hashes[relative_path(plan_abs, root)] = Digest::SHA256.file(plan_abs).hexdigest
      end

      base_rel = document.fetch("base_checkout")
      head_rel = document.fetch("head_checkout")
      base_abs = repository_dir!(root, base_rel, "base checkout")
      head_abs = repository_dir!(root, head_rel, "head checkout")
      if same_physical_path?(base_abs, head_abs)
        blockers << "base and head checkouts must be distinct directories"
      end
      walk_checkout_files(root, base_rel, input_hashes, blockers)
      walk_checkout_files(root, head_rel, input_hashes, blockers)

      domains_rel = document.fetch("domains_path")
      expectations_rel = document.fetch("expectations_path")
      scenarios_rel = document.fetch("scenarios_path")
      runner_rel = document.fetch("witness_runner_path")

      domains_abs = add_input_file(root, domains_rel, "domains", input_hashes, blockers)
      expectations_abs = add_input_file(root, expectations_rel, "witness expectations", input_hashes, blockers)
      scenarios_abs = add_input_file(root, scenarios_rel, "witness scenarios", input_hashes, blockers)
      runner_abs = add_input_file(root, runner_rel, "witness runner", input_hashes, blockers)

      check_declared_digest(root, domains_rel, document["domains_sha256"], "domains", blockers)
      check_declared_digest(root, expectations_rel, document["expectations_sha256"], "witness expectations", blockers)
      check_declared_digest(root, scenarios_rel, document["scenarios_sha256"], "witness scenarios", blockers)
      check_declared_digest(root, runner_rel, document["witness_runner_sha256"], "witness runner", blockers)

      domains = load_json(domains_abs, "RF40.W3 domains")
      unless domains.is_a?(Hash) && !domains.empty?
        blockers << "domains must be a nonempty JSON object"
        domains = {}
      end
      expectations = load_expectations(root, expectations_abs, document, input_hashes, blockers)
      scenarios = load_scenarios(scenarios_abs, expectations, blockers)

      source_span_report = RailsFormal::SemanticDiff.resolve_source_spans(
        base_abs, head_abs, document.fetch("source_spans")
      )
      unless source_span_report.fetch("status") == "resolved"
        blockers << "source span resolution is incomplete: #{source_span_report.fetch('problems').join('; ')}"
      end
      source_span_report.fetch("items").each do |item|
        %w[old new].each do |side|
          span = item.fetch(side)
          next unless span.is_a?(Hash) && span["status"] == "resolved"

          rel = "#{side == 'old' ? base_rel : head_rel}/#{span.fetch('path')}"
          input_hashes[normalize_rel(rel)] = span.fetch("sha256")
        end
      end
      changed_span_count = source_span_report.fetch("items").count do |item|
        item.dig("old", "sha256") != item.dig("new", "sha256")
      end
      if changed_span_count.zero?
        blockers << "no changed old/new source span was bound to the diff"
      end

      issue_198 = connect_issue_198(root, document, input_hashes, blockers)
      issue_200, extraction_doc, extraction_command = connect_issue_200(
        root, head_abs, document, input_hashes, source_span_report, blockers
      )
      dependencies = verify_dependencies(root, document, input_hashes, blockers)

      workspace = Dir.mktmpdir("rf40-w3-")
      witness_sides = {}
      begin
        %w[base head].each do |side|
          checkout_abs = side == "base" ? base_abs : head_abs
          witness_sides[side] = run_witness_side(
            root: root, side: side, checkout_abs: checkout_abs,
            runner_abs: runner_abs, runner_rel: runner_rel,
            scenarios_abs: scenarios_abs, scenarios: scenarios,
            expectations: expectations, workspace: workspace,
            timeout: document.fetch("timeout_seconds")
          )
        end
        regression_records, regression_counts, regression_scope = run_regressions(
          root: root, document: document, workspace: workspace,
          run_regressions: run_regressions, input_hashes: input_hashes,
          blockers: blockers
        )
      ensure
        FileUtils.rm_rf(workspace)
      end

      witness_problems = []
      witness_sides.each do |side, result|
        witness_problems.concat(result.fetch("problems"))
        counterexamples.concat(result.fetch("counterexamples"))
      end
      blockers.concat(witness_problems)
      blockers = blockers.uniq
      witness_clean = witness_problems.empty?

      observations_by_side = witness_sides.transform_values { |result| result.fetch("observations_by_id") }
      witness_doc = build_witness_document(
        root: root, document: document, scenarios: scenarios, expectations: expectations,
        witness_sides: witness_sides, observations_by_side: observations_by_side,
        clean: witness_clean
      )
      witness_input = witness_clean ? LiveReplay.new(witness_doc) : witness_doc
      witness_doc = RailsFormal::SemanticDiff.normalize_rails_witness(witness_input)
      blockers << "rails witness did not verify: #{witness_doc.fetch('problems').join('; ')}" unless witness_doc["verified"] == true

      pr_report = RailsFormal::SemanticDiff.checkouts(
        base_checkout: base_abs, head_checkout: head_abs,
        contract_path: document.fetch("contract_path"), domains: domains,
        smt: false, pr_report: true, dependencies: dependencies,
        replay: nil, rails_witness: witness_input,
        source_spans: document.fetch("source_spans"),
        allowed_spec_change: document.fetch("spec_change"),
        unverified_scope: document.fetch("unverified_scope"),
        assumptions: document.fetch("assumptions"),
        required_checks: { "replay" => true, "rails_witness" => true, "source_spans" => true }
      )
      check_pr_expectations(document, pr_report, blockers)
      pr_markdown = RailsFormal::SemanticDiff.to_markdown(pr_report)

      unverified_scope = Array(pr_report["unverified_scope"]).map { |entry| entry.dup }
      unverified_scope.concat(regression_scope)
      unverified_scope << {
        "kind" => "proof",
        "reason" => "No Lean theorem or kernel proof is asserted for RF40.W3; this is finite-domain model diff plus empirical Rails witness evidence."
      }
      unverified_scope << {
        "kind" => "issue_84",
        "reason" => "Requirement synchronization and Close eligibility remain delegated to #84 AssuranceSync/ReviewRequirementGate and were not evaluated by this task."
      }
      unverified_scope << {
        "kind" => "extraction_candidates",
        "reason" => "#200 extraction candidates are static proposals without a normative independent contract; they are not specifications or proofs."
      }
      unverified_scope = unverified_scope.uniq

      blockers = blockers.uniq
      gaps = gaps.uniq
      status = if blockers.any?
        "rejected"
      elsif gaps.any?
        "incomplete"
      else
        "valid"
      end
      reason = if status == "valid"
        "source spans resolved, base/head semantic diff matched independent expectations, real isolated Rails witness confirmed all reported differences, explicit spec-change assessment and unverified scope were preserved, #198/#200/#84/#95 bindings were checked, and existing regressions executed"
      elsif status == "rejected"
        blockers.join("; ")
      else
        gaps.join("; ")
      end

      witness_commands = witness_sides.values.map { |result| result.fetch("command_record") }
      commands = witness_commands + [extraction_command] + regression_records
      tool_versions = {
        "ruby" => RUBY_VERSION,
        "ruby_description" => RUBY_DESCRIPTION,
        "prism" => (Prism::VERSION rescue "unknown"),
        "git" => git_version,
        "semantic_diff_evidence" => VERSION,
        "json_schema" => (Gem.loaded_specs["json-schema"]&.version&.to_s || "unknown")
      }
      pr_json_digest = Digest::SHA256.hexdigest(JSON.pretty_generate(pr_report) + "\n")
      pr_markdown_digest = Digest::SHA256.hexdigest(pr_markdown + "\n")
      output_hashes = {
        "pr_report_markdown_sha256" => pr_markdown_digest,
        "pr_report_json_sha256" => pr_json_digest,
        "rails_witness_sha256" => Digest::SHA256.hexdigest(JSON.generate(witness_doc)),
        "source_spans_sha256" => Digest::SHA256.hexdigest(JSON.generate(source_span_report)),
        "extraction_candidates_sha256" => Digest::SHA256.hexdigest(JSON.generate(extraction_doc || {})),
        "regression_observations_sha256" => Digest::SHA256.hexdigest(JSON.generate(regression_records))
      }

      all_tests = aggregate_test_counts(regression_counts, witness_sides, scenarios.length)
      report = {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "status" => status,
        "reason" => reason,
        "blockers" => blockers,
        "gaps" => gaps,
        "issue_id" => document.fetch("issue_id"),
        "criterion_id" => document.fetch("criterion_id"),
        "criteria" => Array(document["criteria"]),
        "task_id" => document.fetch("task_id"),
        "feature_id" => document.fetch("feature_id"),
        "language" => document.fetch("language"),
        "profile" => document.fetch("profile"),
        "commit" => current_commit(root),
        "generated_at" => parse_time(now).utc.iso8601,
        "seed" => document.fetch("seed"),
        "commands" => commands,
        "tool_versions" => tool_versions,
        "input_artifact_hashes" => input_hashes.sort.to_h,
        "output_artifact_hashes" => output_hashes,
        "proof_name_and_type" => {
          "status" => "not_applicable",
          "theorems" => [],
          "kernel_checked" => false,
          "reason" => "RF40.W3 connects finite-domain semantic diff, source spans, a real isolated Rails witness, and #84/#95 evidence. No new Lean theorem or kernel proof is asserted; implementation replay is empirical."
        },
        "axioms" => [],
        "assumptions" => [
          "Only checked-in neutral/public fixtures are executed; no customer or private source is read.",
          "SemanticDiff results are bounded by the declared finite domains and supported contract fields; outside-domain behavior is unverified.",
          "The real Rails witness executes the neutral app in an isolated checkout copy via the #198 NeutralRuntime ActionController shim, not a full production Rails server.",
          "Witness expected values are independently authored in checked-in JSON and are not derived from either implementation or from SemanticDiff.",
          "Source spans bind old/new files by relative path, line, and SHA-256; #200 extraction candidates are static proposals only.",
          "No network access is permitted; isolation is enforced by Ruby socket denial, sanitized environment, and an isolated file-backed store."
        ],
        "TCB" => [
          { "component" => "ruby", "version" => RUBY_VERSION, "role" => "executes semantic diff, witness runner, and regression tests" },
          { "component" => "RailsFormal::NeutralRuntime", "version" => "1.0.0", "role" => "#198 isolated ActionController/ActiveRecord shim, network denial, file-backed transactional store" },
          { "component" => "RailsFormal::NeutralRailsDemo", "version" => RailsFormal::NeutralRailsDemo::VERSION, "role" => "isolated checkout copy, sanitized environment, process execution, tree hashing" },
          { "component" => "RailsFormal::ExtractionCandidates", "version" => RailsFormal::ExtractionCandidates::VERSION, "role" => "static #200 candidate/span generation" },
          { "component" => "RailsFormal::SemanticDiffEvidence", "version" => VERSION, "role" => "evidence assembly and fail-closed checks" }
        ],
        "unmodeled" => [
          "Whole-program behavior outside the supplied contract sections and finite domains is not analyzed.",
          "A full Rails server, production database adapters, background jobs, and OS-level network firewalls are outside this run.",
          "Callbacks, transactions, effects, and exception differences beyond the modeled fields are not proven equivalent.",
          "No Lean kernel proof, satisfaction proof, or universal equivalence claim is made for this W3 slice."
        ],
        "unverified_scope" => unverified_scope,
        "test_counts" => all_tests,
        "native_observations" => {
          "witness" => {
            "status" => witness_doc.fetch("status"),
            "verified" => witness_doc.fetch("verified"),
            "scenarios" => scenarios.map { |scenario| scenario.fetch("id") },
            "base" => witness_sides.dig("base", "public"),
            "head" => witness_sides.dig("head", "public"),
            "commands" => witness_commands,
            "isolation" => witness_doc["isolation"],
            "trace_sha256" => witness_doc.dig("integrity", "trace_sha256")
          },
          "source_spans" => source_span_report,
          "extraction_candidates" => issue_200,
          "regressions" => regression_records,
          "allowed_spec_change" => pr_report.fetch("spec_change"),
          "assumption_changes" => pr_report.fetch("assumption_changes")
        },
        "counterexamples" => counterexamples,
        "spec_change" => pr_report.fetch("spec_change"),
        "allowed_spec_change" => pr_report.fetch("allowed_spec_change"),
        "source_spans" => source_span_report,
        "rails_witness" => witness_doc,
        "pr_report" => pr_report,
        "pr_markdown" => pr_markdown,
        "artifacts" => {
          "pr_report_json_sha256" => pr_json_digest,
          "pr_report_markdown_sha256" => pr_markdown_digest
        },
        "connections" => {
          "issue_40" => {
            "issue" => 40,
            "task_id" => "RF40.W3",
            "feature_id" => "RF.40.C1",
            "criteria" => Array(document["criteria"]),
            "related_issues" => ["#198", "#200", "#84", "#95", "#52"],
            "w1_baseline" => ["tools/semantic_diff.rb", "test/semantic_diff_test.rb", "test/semantic_diff_incomparable_test.rb", "test/semantic_diff_transition_review_test.rb"],
            "w2_baseline" => ["test/rf40_semantic_diff_w2_test.rb", "test/fixtures/spec_views/rf40_w2"]
          },
          "issue_84" => {
            "issue" => 84,
            "sync_module" => document.dig("assurance", "issue_84", "sync_module"),
            "close_eligibility" => "not_evaluated_by_this_task",
            "status" => "delegated",
            "note" => "Requirement sync and Close eligibility remain delegated to #84 AssuranceSync/ReviewRequirementGate; this artifact does not close #40."
          },
          "issue_95" => {
            "issue" => 95,
            "protocol" => document.dig("assurance", "issue_95", "protocol"),
            "required_fields" => REQUIRED_REPORT_FIELDS,
            "required_fields_present" => true,
            "native_execution" => witness_doc["verified"] == true,
            "regression_tests" => Array(document["related_regression_tests"]),
            "status" => "connected"
          },
          "issue_198" => issue_198,
          "issue_200" => issue_200
        },
        "limitations" => [
          "This report connects a neutral semantic-diff fixture and a neutral Rails-style app; it does not prove arbitrary Rails applications.",
          "The witness uses #198 NeutralRuntime shims in isolated copies, not a production Rails stack.",
          "Model findings remain bounded by the declared finite domains; SMT and Quint remain not_run in this run and are listed in unverified_scope.",
          "Skipped existing tests are recorded explicitly and are not counted as passed; hosted CI and independent review remain pending.",
          "#84 Close eligibility is not established by this artifact; #40 stays open until the full Close gate and review complete."
        ]
      }
      report["connections"]["issue_95"]["required_fields_present"] =
        (REQUIRED_REPORT_FIELDS - report.keys).empty?
      RailsFormal::Validation.semantic_diff_evidence!(report) if RailsFormal::Validation.respond_to?(:semantic_diff_evidence!)
      report
    end

    # ------------------------------------------------------------------
    # Plan / input loading and validation
    # ------------------------------------------------------------------

    def load_json(path, label)
      raise InvalidPlan, "#{label} file not found: #{path}" unless path && File.file?(path)

      JSON.parse(File.read(path, encoding: "utf-8"))
    rescue JSON::ParserError => error
      raise InvalidPlan, "invalid #{label} JSON: #{error.message}"
    end

    def validate_plan_shape!(document)
      raise InvalidPlan, "plan must be an object" unless document.is_a?(Hash)
      raise InvalidPlan, "plan schema_version must be 1" unless document["schema_version"] == 1
      raise InvalidPlan, "plan kind must be #{PLAN_KIND}" unless document["kind"] == PLAN_KIND
      required = %w[
        issue_id criterion_id task_id feature_id criteria seed language profile
        base_checkout head_checkout contract_path domains_path expectations_path
        scenarios_path witness_runner_path source_spans spec_change dependencies
        assumptions replay_bindings pr_expectations connections assurance
        related_regression_tests timeout_seconds
      ]
      missing = required - document.keys
      raise InvalidPlan, "plan is missing #{missing.join(', ')}" unless missing.empty?
      raise InvalidPlan, "issue_id must be 40" unless document["issue_id"] == 40
      raise InvalidPlan, "task_id must be RF40.W3" unless document["task_id"] == "RF40.W3"
      raise InvalidPlan, "feature_id must be RF.40.C1" unless document["feature_id"] == "RF.40.C1"
      raise InvalidPlan, "source_spans must be a nonempty array" unless document["source_spans"].is_a?(Array) && !document["source_spans"].empty?
      raise InvalidPlan, "spec_change must be an object" unless document["spec_change"].is_a?(Hash)
      raise InvalidPlan, "replay_bindings must be a nonempty array" unless document["replay_bindings"].is_a?(Array) && !document["replay_bindings"].empty?
      raise InvalidPlan, "pr_expectations must be an object" unless document["pr_expectations"].is_a?(Hash)
      raise InvalidPlan, "dependencies must be an array" unless document["dependencies"].is_a?(Array)
      raise InvalidPlan, "related_regression_tests must be a nonempty array" unless document["related_regression_tests"].is_a?(Array) && !document["related_regression_tests"].empty?
      timeout = document["timeout_seconds"]
      raise InvalidPlan, "timeout_seconds must be a positive integer" unless timeout.is_a?(Integer) && timeout.positive?
      document
    end

    def load_expectations(root, path, document, input_hashes, blockers)
      return nil if path.nil?

      parsed = load_json(path, "witness expectations")
      unless parsed.is_a?(Hash) && parsed["schema_version"] == 1 && parsed["kind"] == EXPECTATION_KIND
        raise InvalidPlan, "witness expectations kind/schema_version is invalid"
      end
      expected = parsed["expected"]
      raise InvalidPlan, "witness expectations must define expected scenarios" unless expected.is_a?(Hash) && !expected.empty?

      parsed
    rescue InvalidPlan => error
      blockers << error.message
      nil
    end

    def load_scenarios(path, expectations, blockers)
      return [] if path.nil?

      parsed = load_json(path, "witness scenarios")
      unless parsed.is_a?(Hash) && parsed["schema_version"] == 1 && parsed["kind"] == SCENARIO_KIND
        raise InvalidPlan, "witness scenarios kind/schema_version is invalid"
      end
      scenarios = parsed["scenarios"]
      raise InvalidPlan, "witness scenarios must be a nonempty array" unless scenarios.is_a?(Array) && !scenarios.empty?

      ids = scenarios.map { |row| row["id"] }
      raise InvalidPlan, "witness scenario ids must be unique" unless ids.uniq == ids
      if expectations
        expected_ids = expectations.fetch("expected").keys
        if ids.sort != expected_ids.sort
          blockers << "witness scenario ids do not match independent expectations"
        end
        scenarios.each do |scenario|
          exp = expectations.dig("expected", scenario["id"])
          next unless exp.is_a?(Hash)
          blockers << "witness scenario #{scenario['id']} operation does not match expectations" unless exp["operation"] == scenario["operation"]
          model_env = exp["model_environment"]
          if model_env.is_a?(Hash)
            model_env.each do |key, value|
              if !scenario.dig("input").is_a?(Hash) || !scenario.fetch("input").key?(key) || scenario.fetch("input")[key] != value
                blockers << "witness scenario #{scenario['id']} input does not cover model_environment #{key}"
              end
            end
          end
        end
      end
      scenarios
    rescue InvalidPlan => error
      blockers << error.message
      []
    end

    # ------------------------------------------------------------------
    # Witness execution
    # ------------------------------------------------------------------

    def run_witness_side(root:, side:, checkout_abs:, runner_abs:, runner_rel:, scenarios_abs:, scenarios:, expectations:, workspace:, timeout:)
      before_tree = RailsFormal::NeutralRailsDemo.tree_state(checkout_abs)
      run_root = File.join(workspace, side)
      isolated = File.join(run_root, "checkout")
      db_dir = File.join(run_root, "db")
      FileUtils.mkdir_p(isolated)
      FileUtils.mkdir_p(db_dir)
      RailsFormal::NeutralRailsDemo.copy_checkout!(checkout_abs, isolated)
      database_path = File.join(db_dir, "neutral_witness.json")
      output_path = File.join(run_root, "observations.json")
      stdout_path = File.join(run_root, "stdout.log")
      stderr_path = File.join(run_root, "stderr.log")
      env = RailsFormal::NeutralRailsDemo.sanitized_environment(run_root, isolated, database_path)
      env["RF40_WITNESS_DB"] = RailsFormal::NeutralRailsDemo.normalize_path(database_path)
      command = [RbConfig.ruby, runner_abs, scenarios_abs, output_path]
      result = RailsFormal::NeutralRailsDemo.run_command(
        command, env: env, chdir: isolated,
        stdout_path: stdout_path, stderr_path: stderr_path, timeout: timeout
      )
      after_tree = RailsFormal::NeutralRailsDemo.tree_state(checkout_abs)
      mutated = before_tree != after_tree
      portable_command = [RbConfig.ruby, runner_rel, "<scenarios.json>", "<observations.json>"]
      command_record = {
        "role" => "rails_witness_#{side}",
        "side" => side,
        "command" => portable_command,
        "exit_status" => result["exit_status"],
        "timed_out" => result["timed_out"],
        "spawn_error" => result["spawn_error"],
        "stdout_sha256" => result["stdout_sha256"],
        "stderr_sha256" => result["stderr_sha256"],
        "stdout_bytes" => result["stdout_bytes"],
        "stderr_bytes" => result["stderr_bytes"]
      }
      problems = []
      counterexamples = []
      problems << "rails witness #{side} timed out" if result["timed_out"]
      problems << "rails witness #{side} could not start: #{result['spawn_error']}" if result["spawn_error"]
      problems << "rails witness #{side} exited with status #{result['exit_status'].inspect}" unless result["exit_status"] == 0
      problems << "rails witness #{side} modified the original checkout" if mutated

      public_observation = nil
      observations_by_id = {}
      network_probe_blocked = false
      if result["exit_status"] == 0 && !result["timed_out"] && File.file?(output_path)
        begin
          parsed = JSON.parse(File.read(output_path, encoding: "utf-8"))
          unless parsed.is_a?(Hash) && parsed["schema_version"] == 1 && parsed["kind"] == OBSERVATION_KIND
            problems << "rails witness #{side} observations have invalid kind/schema_version"
          else
            network_probe = parsed.dig("runtime", "network_probe")
            network_probe_blocked = network_probe.is_a?(Hash) && network_probe["blocked"] == true
            problems << "rails witness #{side} network probe was not blocked" unless network_probe_blocked
            problems << "rails witness #{side} recorded network attempts" unless parsed.dig("runtime", "network_attempts_after_probe").to_i.zero?
            Array(parsed["checkout_files"]).each do |relative, digest|
              unless relative.to_s.match?(/\A(?!\/)(?!.*\.\.).+/) && File.file?(File.join(checkout_abs, relative))
                problems << "rails witness #{side} reported unknown checkout file #{relative.inspect}"
                next
              end
              actual = Digest::SHA256.file(File.join(checkout_abs, relative)).hexdigest
              problems << "rails witness #{side} checkout file digest mismatch for #{relative}" unless actual == digest
            end
            rows = Array(parsed["scenarios"])
            observations_by_id = rows.to_h { |row| [row.fetch("id"), row] }
            scenarios.each do |scenario|
              id = scenario.fetch("id")
              observed = observations_by_id[id]
              exp = expectations&.dig("expected", id, side)
              unless observed.is_a?(Hash) && exp.is_a?(Hash)
                problems << "rails witness #{side} is missing scenario #{id}"
                next
              end
              problems << "rails witness #{side} scenario #{id} was not executed" unless observed["executed"] == true
              exp.each do |field, expected_value|
                observed_value = observed[field]
                next if expected_match?(expected_value, observed_value)

                mismatch = {
                  "field" => field, "expected" => expected_value, "observed" => observed_value
                }
                problems << "rails witness #{side} scenario #{id} field #{field} mismatch"
                counterexamples << {
                  "id" => "witness-#{side}-#{id}-#{field}",
                  "kind" => "real_rails_witness_expectation_mismatch",
                  "side" => side,
                  "scenario" => id,
                  "mismatch" => mismatch
                }
              end
            end
            public_observation = {
              "runtime" => parsed["runtime"],
              "checkout_files" => parsed["checkout_files"],
              "scenarios" => rows.map { |row| public_scenario_observation(row) }
            }
          end
        rescue JSON::ParserError => error
          problems << "rails witness #{side} output JSON is invalid: #{error.message}"
        end
      else
        problems << "rails witness #{side} produced no observations file"
      end

      context = {
        "side" => side,
        "checkout_abs" => checkout_abs,
        "result" => result,
        "command_record" => command_record,
        "observations_by_id" => observations_by_id,
        "problems" => problems,
        "counterexamples" => counterexamples,
        "public" => public_observation,
        "before_tree" => before_tree,
        "after_tree" => after_tree,
        "mutated" => mutated,
        "network_probe_blocked" => network_probe_blocked
      }
      context
    end

    def public_scenario_observation(row)
      {
        "id" => row["id"], "operation" => row["operation"], "input" => row["input"],
        "executed" => row["executed"], "http_status" => row["http_status"], "body" => row["body"],
        "value" => row["value"], "exception_class" => row["exception_class"],
        "rescued_exception_class" => row["rescued_exception_class"],
        "network_attempted" => row["network_attempted"], "db_delta" => row["db_delta"],
        "effects" => row["effects"], "state" => row["state"]
      }
    end

    def expected_match?(expected, observed)
      case expected
      when Hash
        observed.is_a?(Hash) && expected.all? { |key, value| observed.key?(key) && expected_match?(value, observed[key]) }
      when Array
        observed.is_a?(Array) && expected.length == observed.length &&
          expected.each_with_index.all? { |value, index| expected_match?(value, observed[index]) }
      else
        expected == observed
      end
    end

    def build_witness_document(root:, document:, scenarios:, expectations:, witness_sides:, observations_by_side:, clean:)
      scenarios_by_id = scenarios.to_h { |scenario| [scenario.fetch("id"), scenario] }
      base_tree = witness_sides.dig("base", "before_tree") || {}
      head_tree = witness_sides.dig("head", "before_tree") || {}
      commands = witness_sides.values.map { |result| result.fetch("command_record") }
      diffs = if clean
        build_witness_diffs(document.fetch("replay_bindings"), scenarios_by_id, expectations, observations_by_side)
      else
        []
      end
      sequence = scenarios.flat_map { |scenario| Array(scenario["sequence"]) }.uniq
      isolation = {
        "mode" => "temporary_checkout_copy",
        "isolated_copy" => true,
        "original_checkout_modified" => witness_sides.values.any? { |result| result.fetch("mutated") },
        "network" => "denied_by_default",
        "network_probe_blocked" => witness_sides.values.all? { |result| result.fetch("network_probe_blocked") },
        "base_tree_sha256_before" => base_tree["tree_sha256"],
        "base_tree_sha256_after" => witness_sides.dig("base", "after_tree", "tree_sha256"),
        "head_tree_sha256_before" => head_tree["tree_sha256"],
        "head_tree_sha256_after" => witness_sides.dig("head", "after_tree", "tree_sha256")
      }
      trace_payload = {
        "base" => witness_sides.dig("base", "public"),
        "head" => witness_sides.dig("head", "public"),
        "commands" => commands,
        "sequence" => sequence
      }
      {
        "performed" => clean,
        "status" => clean ? "reproduced" : "unverified",
        "provenance" => "rails_replay",
        "implementation_commit" => checkout_identity(witness_sides.dig("head", "checkout_abs"), head_tree["tree_sha256"], root),
        "base_checkout_identity" => checkout_identity(witness_sides.dig("base", "checkout_abs"), base_tree["tree_sha256"], root),
        "head_checkout_identity" => checkout_identity(witness_sides.dig("head", "checkout_abs"), head_tree["tree_sha256"], root),
        "model_commit" => current_commit(root),
        "trace_sha256" => Digest::SHA256.hexdigest(JSON.generate(trace_payload)),
        "commands" => commands,
        "isolation" => isolation,
        "sequence" => sequence,
        "runner" => document.fetch("witness_runner_path"),
        "diffs" => diffs
      }
    end

    def build_witness_diffs(bindings, scenarios_by_id, expectations, observations_by_side)
      bindings.filter_map do |binding|
        scenario = scenarios_by_id[binding.fetch("scenario")]
        next unless scenario

        expected_row = expectations&.dig("expected", scenario.fetch("id"))
        next unless expected_row.is_a?(Hash)

        environment = dig_path(expected_row, binding.fetch("environment_key").to_s.split("."))
        expected_value = dig_path(expected_row, [binding.fetch("expected_side"), *Array(binding.fetch("expected_path"))])
        actual_value = dig_path(
          observations_by_side.fetch(binding.fetch("actual_side")),
          [scenario.fetch("id"), *Array(binding.fetch("actual_path"))]
        )
        row = {
          "change" => binding.fetch("change"),
          "environment" => environment,
          "expected" => expected_value,
          "actual" => actual_value,
          "input" => scenario.fetch("input"),
          "sequence" => Array(scenario["sequence"]),
          "scenario" => scenario.fetch("id")
        }
        if binding["kind"] == "expression"
          row["expression"] = binding.fetch("expression")
          row["operation"] = binding["operation"] if binding["operation"]
        else
          row["action"] = binding.fetch("action")
          row["operation"] = binding["operation"] if binding["operation"]
        end
        row
      end
    end

    def dig_path(value, path)
      path.reduce(value) do |current, key|
        break nil unless current.is_a?(Hash) || current.is_a?(Array)

        current.is_a?(Hash) ? current[key.to_s] : current[key.to_i]
      end
    end

    # ------------------------------------------------------------------
    # #198 / #200 / dependencies / PR expectations
    # ------------------------------------------------------------------

    def connect_issue_198(root, document, input_hashes, blockers)
      entry = document.dig("connections", "issue_198") || {}
      rel = entry["expectations_path"] || "rails_formal/assurance/neutral_rails_demo_expectations.json"
      path = add_input_file(root, rel, "#198 expectations", input_hashes, blockers)
      actual_sha = path ? Digest::SHA256.file(path).hexdigest : nil
      declared = entry["expectations_sha256"]
      if declared && declared != actual_sha
        blockers << "#198 neutral demo expectations digest mismatch"
      end
      if path && File.file?(path)
        parsed = JSON.parse(File.read(path, encoding: "utf-8"))
        unless parsed["schema_version"] == 1 && parsed["kind"] == "rails_formal_neutral_demo_expectations"
          blockers << "#198 neutral demo expectations have invalid kind/schema_version"
        end
      end
      {
        "issue" => 198,
        "module" => entry["module"] || "RailsFormal::NeutralRailsDemo",
        "runtime_module" => entry["runtime_module"] || "RailsFormal::NeutralRuntime",
        "expectations_path" => rel,
        "expectations_sha256" => actual_sha,
        "witness_runner" => document["witness_runner_path"],
        "used_helpers" => ["copy_checkout!", "sanitized_environment", "run_command", "tree_state"],
        "status" => blockers.none? { |line| line.include?("#198") } ? "connected" : "unverified"
      }
    rescue JSON::ParserError => error
      blockers << "#198 neutral demo expectations JSON is invalid: #{error.message}"
      { "issue" => 198, "status" => "unverified", "error" => error.message }
    end

    def connect_issue_200(root, head_abs, document, input_hashes, source_span_report, blockers)
      entry = document.dig("connections", "issue_200") || {}
      rules_rel = entry["rules_path"] || "rails_formal/rules/catalog.json"
      rules_abs = add_input_file(root, rules_rel, "#200 rule catalog", input_hashes, blockers)
      actual_catalog_sha = rules_abs ? Digest::SHA256.file(rules_abs).hexdigest : nil
      if entry["rules_sha256"] && entry["rules_sha256"] != actual_catalog_sha
        blockers << "#200 rule catalog digest mismatch"
      end
      extraction_doc = nil
      error_message = nil
      begin
        extraction_doc = RailsFormal::ExtractionCandidates.generate(
          root: head_abs, rules_path: rules_abs,
          repository: "rf40_w3_head", timeout: document.fetch("timeout_seconds")
        )
        RailsFormal::Validation.extraction_candidates!(extraction_doc)
      rescue StandardError => error
        error_message = "#{error.class}: #{error.message}"
        blockers << "#200 extraction candidate generation failed: #{error_message}"
      end
      site_rows = []
      problems = []
      linked_span_ids = []
      if extraction_doc
        candidates = Array(extraction_doc["candidates"])
        min_candidates = entry.fetch("min_candidates", 1).to_i
        problems << "#200 produced #{candidates.length} candidates; expected at least #{min_candidates}" if candidates.length < min_candidates
        candidates.each do |candidate|
          Array(candidate["sites"]).each do |site|
            source = site.fetch("source")
            path = source.fetch("path")
            absolute = File.join(head_abs, path)
            unless File.file?(absolute)
              problems << "#200 candidate site file is missing: #{path}"
              next
            end
            actual_sha = Digest::SHA256.file(absolute).hexdigest
            problems << "#200 candidate site digest mismatch for #{path}" unless actual_sha == source["sha256"]
            line_count = File.read(absolute, encoding: "utf-8").lines.length
            if !source["line"].is_a?(Integer) || source["line"] < 1 || source["line"] > line_count
              problems << "#200 candidate site line is outside file for #{path}"
            end
            site_rows << {
              "candidate" => candidate["name"], "path" => path,
              "line" => source["line"], "end_line" => source["end_line"],
              "sha256" => source["sha256"]
            }
            source_span_report.fetch("items").each do |item|
              new_span = item["new"]
              next unless new_span.is_a?(Hash) && new_span["path"] == path && new_span["sha256"] == source["sha256"]
              start_line = new_span["start_line"] || new_span["line"]
              end_line = new_span["end_line"] || start_line
              next unless source["line"].is_a?(Integer) && source["line"] >= start_line && source["line"] <= end_line

              linked_span_ids << item["id"]
            end
          end
        end
        if entry.fetch("require_source_span_link", true) && linked_span_ids.empty?
          problems << "#200 candidate spans did not link to any W3 old/new source span"
        end
        blockers.concat(problems)
      end
      connected = error_message.nil? && problems.empty?
      connection = {
        "issue" => 200,
        "module" => entry["module"] || "RailsFormal::ExtractionCandidates",
        "rules_path" => rules_rel,
        "rules_sha256" => actual_catalog_sha,
        "status" => connected ? "connected" : "unverified",
        "extraction_status" => extraction_doc && extraction_doc["status"],
        "candidate_count" => extraction_doc ? Array(extraction_doc["candidates"]).length : 0,
        "candidate_names" => extraction_doc ? Array(extraction_doc["candidates"]).map { |row| row["name"] } : [],
        "candidate_statuses" => extraction_doc ? Array(extraction_doc["candidates"]).map { |row| row["status"] } : [],
        "site_spans" => site_rows,
        "linked_source_span_ids" => linked_span_ids.uniq.sort,
        "problems" => problems,
        "error" => error_message,
        "note" => "Static candidate proposals only; no independent contract was supplied for this neutral W3 fixture, so candidates are not normative specifications or proofs."
      }
      extraction_command = {
        "role" => "extraction_candidates_generation",
        "command" => ["in_process", "RailsFormal::ExtractionCandidates.generate"],
        "exit_status" => error_message.nil? ? 0 : 1,
        "timed_out" => false,
        "stdout_sha256" => Digest::SHA256.hexdigest(JSON.generate(extraction_doc || {})),
        "stderr_sha256" => Digest::SHA256.hexdigest(error_message.to_s)
      }
      [connection, extraction_doc, extraction_command]
    end

    def verify_dependencies(root, document, input_hashes, blockers)
      Array(document["dependencies"]).map do |dependency|
        row = dependency.is_a?(Hash) ? dependency.dup : { "id" => dependency.to_s }
        path = row["path"]
        row["verified"] = false
        next row unless path.is_a?(String) && !path.empty?

        abs = add_input_file(root, path, "dependency #{row['id']}", input_hashes, blockers)
        next row unless abs

        actual_sha = Digest::SHA256.file(abs).hexdigest
        digest_ok = row["sha256"].to_s.empty? || row["sha256"] == actual_sha
        declared = dependency["verified"] == true
        row["verified"] = declared && digest_ok
        blockers << "dependency #{row['id']} digest mismatch" unless digest_ok
        blockers << "dependency #{row['id']} declares verified without a digest" if declared && row["sha256"].to_s.empty?
        row["sha256"] = actual_sha
        row
      end
    end

    def check_pr_expectations(document, pr_report, blockers)
      expected = document.fetch("pr_expectations")
      checks = {
        "status" => pr_report["status"],
        "merge_recommendation" => pr_report["merge_recommendation"],
        "safe_merge_recommended" => pr_report["safe_merge_recommended"],
        "allowed_spec_change" => pr_report["allowed_spec_change"],
        "source_spans_status" => pr_report.dig("source_spans", "status"),
        "rails_witness_status" => pr_report.dig("rails_witness", "status")
      }
      checks.each do |key, actual|
        next unless expected.key?(key)
        next if expected[key] == actual

        blockers << "PR report expectation mismatch for #{key}: expected #{expected[key].inspect} observed #{actual.inspect}"
      end
      if expected.key?("model_only_difference_count")
        actual = Array(pr_report["model_only_differences"]).length
        if actual != expected["model_only_difference_count"]
          blockers << "PR report expectation mismatch for model_only_difference_count: expected #{expected['model_only_difference_count']} observed #{actual}"
        end
      end
      if expected.key?("min_implementation_confirmed_differences")
        actual = Array(pr_report["implementation_confirmed_differences"]).length
        minimum = expected["min_implementation_confirmed_differences"]
        if actual < minimum
          blockers << "PR report has #{actual} implementation-confirmed differences; expected at least #{minimum}"
        end
      end
      if expected.key?("assumption_changes")
        actual = pr_report.dig("checks", "assumption_changes") == true
        if actual != expected["assumption_changes"]
          blockers << "PR report assumption_changes expectation mismatch"
        end
      end
    end

    # ------------------------------------------------------------------
    # Existing regression execution
    # ------------------------------------------------------------------

    def run_regressions(root:, document:, workspace:, run_regressions:, input_hashes:, blockers:)
      records = []
      counts = { "runs" => 0, "assertions" => 0, "passed" => 0, "failures" => 0, "errors" => 0, "skips" => 0 }
      scope = []
      unless run_regressions
        blockers << "existing regression tests were not executed"
        return [records, counts, scope]
      end
      timeout = document.fetch("regression_timeout_seconds", document.fetch("timeout_seconds"))
      log_dir = File.join(workspace, "regressions")
      FileUtils.mkdir_p(log_dir)
      Array(document["related_regression_tests"]).each_with_index do |rel, index|
        abs = add_input_file(root, rel, "regression test", input_hashes, blockers)
        next unless abs

        stdout_path = File.join(log_dir, "#{index}.stdout.log")
        stderr_path = File.join(log_dir, "#{index}.stderr.log")
        command = [RbConfig.ruby, "-w", rel]
        result = RailsFormal::NeutralRailsDemo.run_command(
          command, env: {}, chdir: root,
          stdout_path: stdout_path, stderr_path: stderr_path, timeout: timeout
        )
        stdout = File.file?(stdout_path) ? File.read(stdout_path, encoding: "utf-8") : ""
        stderr = File.file?(stderr_path) ? File.read(stderr_path, encoding: "utf-8") : ""
        output = "#{stdout}\n#{stderr}"
        match = output.scan(/(\d+) runs, (\d+) assertions, (\d+) failures, (\d+) errors, (\d+) skips/).last
        file_counts = if match
          runs, assertions, failures, errors, skips = match.map(&:to_i)
          passed = runs - failures - errors - skips
          { "runs" => runs, "assertions" => assertions, "failures" => failures, "errors" => errors,
            "skips" => skips, "passed" => passed }
        end
        problems = []
        problems << "regression #{rel} timed out" if result["timed_out"]
        problems << "regression #{rel} exited with status #{result['exit_status'].inspect}" unless result["exit_status"] == 0
        problems << "regression #{rel} did not report minitest counts" unless file_counts
        if file_counts
          problems << "regression #{rel} had failures/errors" if file_counts["failures"].positive? || file_counts["errors"].positive?
          problems << "regression #{rel} ran zero tests" if file_counts["runs"] <= 0
          problems << "regression #{rel} had no passed tests (skip-only is not success)" if file_counts["passed"] <= 0
          if file_counts["skips"].positive?
            scope << {
              "kind" => "regression_skip",
              "path" => rel,
              "count" => file_counts["skips"],
              "reason" => "skipped tests were not counted as passed; environment-limited skips remain unverified"
            }
          end
          counts.keys.each { |key| counts[key] += file_counts[key] }
        end
        blockers.concat(problems)
        records << {
          "role" => "existing_regression",
          "path" => rel,
          "command" => ["ruby", "-w", rel],
          "exit_status" => result["exit_status"],
          "timed_out" => result["timed_out"],
          "stdout_sha256" => result["stdout_sha256"],
          "stderr_sha256" => result["stderr_sha256"],
          "test_counts" => file_counts,
          "status" => problems.empty? ? "passed" : "failed"
        }
      end
      [records, counts, scope]
    end

    def aggregate_test_counts(regression_counts, witness_sides, scenario_count)
      executed_sides = witness_sides.count { |_side, result| result.fetch("result")["exit_status"] == 0 }
      {
        "runs" => regression_counts["runs"],
        "assertions" => regression_counts["assertions"],
        "passed" => regression_counts["passed"],
        "failures" => regression_counts["failures"],
        "errors" => regression_counts["errors"],
        "skips" => regression_counts["skips"],
        "witness_sides_executed" => executed_sides,
        "witness_scenarios" => scenario_count
      }
    end

    # ------------------------------------------------------------------
    # Generic helpers
    # ------------------------------------------------------------------

    def repository_dir!(root, rel, label)
      raise InvalidPlan, "#{label} path must be relative" unless relative_path_safe?(rel.to_s)
      abs = File.expand_path(rel.to_s, root)
      raise InvalidPlan, "#{label} does not exist: #{rel}" unless File.exist?(abs)
      raise InvalidPlan, "#{label} must be a directory: #{rel}" unless File.directory?(abs)
      raise InvalidPlan, "#{label} must not be a symlink" if File.lstat(abs).symlink?

      File.realpath(abs)
    end

    def add_input_file(root, rel, label, input_hashes, blockers)
      raw = rel.to_s
      unless relative_path_safe?(raw)
        blockers << "#{label} path must be repository relative: #{raw.inspect}"
        return nil
      end
      abs = File.expand_path(raw, root)
      unless File.file?(abs)
        blockers << "#{label} file is missing: #{raw}"
        return nil
      end
      if File.lstat(abs).symlink?
        blockers << "#{label} must not be a symlink: #{raw}"
        return nil
      end
      input_hashes[normalize_rel(raw)] = Digest::SHA256.file(abs).hexdigest
      abs
    end

    def walk_checkout_files(root, rel, input_hashes, blockers)
      abs = File.expand_path(rel, root)
      return unless File.directory?(abs)

      Dir.glob("**/*", File::FNM_DOTMATCH, base: abs).sort.each do |entry|
        next if entry == "." || entry == ".." || entry.start_with?(".git/") || entry.include?("/.git/")
        next if File.basename(entry) == ".git"

        path = File.join(abs, entry)
        next unless File.file?(path)

        if File.lstat(path).symlink?
          blockers << "checkout file must not be a symlink: #{rel}/#{entry}"
          next
        end
        repo_rel = normalize_rel("#{rel}/#{entry}")
        input_hashes[repo_rel] = Digest::SHA256.file(path).hexdigest
      end
    end

    def check_declared_digest(root, rel, declared, label, blockers)
      return if declared.nil?

      unless declared.to_s.match?(HASH_PATTERN)
        blockers << "#{label} declared digest is malformed"
        return
      end
      abs = File.expand_path(rel, root)
      unless File.file?(abs)
        blockers << "#{label} file is missing for digest check: #{rel}"
        return
      end
      actual = Digest::SHA256.file(abs).hexdigest
      blockers << "#{label} digest mismatch for #{rel}" unless actual == declared
    end

    def relative_path_safe?(path)
      text = path.to_s.tr("\\", "/")
      !text.empty? && !text.start_with?("/") && !text.match?(%r{\A[A-Za-z]:/}) &&
        !text.split("/").include?("..")
    end

    def normalize_rel(path)
      path.to_s.tr("\\", "/").sub(%r{\A\./}, "")
    end

    def relative_path(path, root)
      expanded = File.expand_path(path)
      prefix = File.expand_path(root)
      normalized = normalize_rel(expanded)
      normalized_root = normalize_rel(prefix)
      if normalized.downcase.start_with?("#{normalized_root.downcase}/")
        normalized[normalized_root.length + 1..]
      else
        File.basename(expanded)
      end
    end

    def same_physical_path?(left, right)
      return false if left.nil? || right.nil?

      normalize_rel(File.realpath(left)).downcase == normalize_rel(File.realpath(right)).downcase
    rescue SystemCallError
      false
    end

    def current_commit(root)
      output, _error, status = Open3.capture3("git", "-C", root, "rev-parse", "HEAD")
      status.success? ? output.strip : "unknown"
    rescue SystemCallError
      "unknown"
    end

    def checkout_identity(checkout_abs, tree_sha, root)
      return "unknown" if checkout_abs.nil?

      revision = current_commit(checkout_abs)
      revision == "unknown" ? "tree:#{tree_sha}" : "#{revision}:#{tree_sha}"
    end

    def git_version
      output, _error, status = Open3.capture3("git", "--version")
      status.success? ? output.strip : "unknown"
    rescue SystemCallError
      "unknown"
    end

    def parse_time(value)
      value.is_a?(Time) ? value : Time.parse(value.to_s)
    end

    def canonical_sha256(value)
      Digest::SHA256.hexdigest(JSON.generate(value))
    end
  end
end
