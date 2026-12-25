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
require_relative "defect_regression"
require_relative "defect_registry"
require_relative "verification_portfolio"

module RailsFormal
  # W-RF02.4 independent evaluation for the neutral Rails defect corpus.
  #
  # Fixed defects (the W-RF02.3 buggy/fixed pairs) and unknown holdout defects
  # (a separate neutral fixture/catalog) are kept in distinct cohorts. Each
  # applicable detection method runs in its own process and returns raw
  # observations; this module independently classifies detections, false
  # positives, and unknown/timeout/crash outcomes, computes recall and
  # recurrence prevention, and exports artifacts to #47 and #185.
  module DefectEvaluation
    class InvalidPlan < ArgumentError; end

    KIND = "rails_formal_defect_evaluation"
    PLAN_KIND = "rails_formal_rf02_w4_plan"
    DEFAULT_PLAN = "rails_formal/evidence/rf02_w4_plan.json"
    COHORTS = %w[fixed_defects unknown_holdout].freeze
    STATUSES = %w[validated valid incomplete rejected].freeze
    REQUIRED_REPORT_FIELDS = %w[
      issue_id criterion_id task_id feature_id language profile commit
      commands tool_versions input_artifact_hashes output_artifact_hashes
      proof_name_and_type axioms assumptions TCB test_counts
      native_observations counterexamples status reason
    ].freeze
    ISSUE_47_METHODS = %w[normal pbt model theorem].freeze
    REQUIRED_APPLICABLE_METHODS = %w[normal pbt].freeze
    HASH_PATTERN = /\A[0-9a-f]{64}\z/
    HOLDOUT_PREFIX = "defect_evaluation_holdout:"
    FIXED_PREFIX = "defect_regression:"

    module_function

    def load_json(path, label)
      raise InvalidPlan, "#{label} file not found: #{path}" unless File.file?(path)

      JSON.parse(File.read(path, encoding: "utf-8"))
    rescue JSON::ParserError => error
      raise InvalidPlan, "invalid #{label} JSON: #{error.message}"
    end

    def verify(root:, plan_path: nil, plan: nil, execute: false, timeout: 120, seed: nil,
               trials: nil, command_runner: nil, rspec_runner: nil, output_path: nil,
               now: Time.now.utc)
      root = File.expand_path(root)
      raise InvalidPlan, "timeout must be a positive integer" unless timeout.is_a?(Integer) && timeout.positive?

      plan_abs = File.expand_path(plan_path || DEFAULT_PLAN, root)
      document = plan || load_json(plan_abs, "W-RF02.4 plan")
      validate_plan_shape!(document)

      requested_seed = seed.nil? ? document.fetch("seed") : seed
      requested_trials = trials.nil? ? document.fetch("pbt_trials") : trials
      raise InvalidPlan, "seed must be an integer" unless requested_seed.is_a?(Integer)
      unless requested_trials.is_a?(Integer) && requested_trials >= 100
        raise InvalidPlan, "trials must be an integer >= 100"
      end

      input_hashes = {}
      if File.file?(plan_abs)
        input_hashes[relative_path(plan_abs, root)] = file_sha256(plan_abs)
      end
      context = validate_bindings!(root: root, document: document, input_hashes: input_hashes)
      validate_methods!(root: root, document: document, input_hashes: input_hashes)

      plan_sha = canonical_sha256(document)
      report = base_report(
        root: root, document: document, input_hashes: input_hashes,
        plan_sha: plan_sha, now: now
      )

      unless execute
        report["status"] = "validated"
        report["reason"] = "W-RF02.4 plan, catalog digests, cohort separation, method independence, and #47/#185 bindings validated; execution was not requested"
        report["execution"] = { "status" => "not_run", "reason" => "verify ran without --execute" }
        report["metrics"] = { "status" => "not_run" }
        report["test_counts"] = { "defects" => 0, "method_executions" => 0, "detected" => 0 }
        report["counterexamples"] = []
        report["output_artifact_hashes"] = { "plan_sha256" => plan_sha }
        report["connections"] = base_connections(
          root: root, document: document, context: context, input_hashes: input_hashes,
          report: report, executed: false
        )
        report["connections"]["issue_95"]["required_fields_present"] =
          (REQUIRED_REPORT_FIELDS - report.keys).empty?
        RailsFormal::Validation.defect_evaluation!(report)
        return report
      end

      blockers = []
      gaps = []
      method_runs = execute_methods!(
        root: root, document: document, input_hashes: input_hashes, context: context,
        seed: requested_seed, trials: requested_trials, timeout: timeout,
        command_runner: command_runner, blockers: blockers, gaps: gaps
      )
      report["commands"] = method_runs.map { |run| run.reject { |key, _value| key == "parsed" } }

      fixed_ids = context.fetch("fixed_pairs").map { |pair| pair.fetch("id") }
      holdout_ids = context.fetch("holdout_defects").map { |defect| defect.fetch("id") }
      method_names = applicable_methods(document)
      results_by_defect = index_method_results(
        method_runs: method_runs, method_names: method_names, context: context
      )

      rows = []
      counterexamples = []
      fixed_ids.each do |id|
        pair = context.fetch("fixed_pairs").find { |entry| entry["id"] == id }
        row = build_defect_row(
          root: root, defect: pair, cohort: "fixed_defects", method_names: method_names,
          results_by_defect: results_by_defect, blockers: blockers, gaps: gaps,
          counterexamples: counterexamples
        )
        rows << row
      end
      holdout_ids.each do |id|
        defect = context.fetch("holdout_defects").find { |entry| entry["id"] == id }
        row = build_defect_row(
          root: root, defect: defect, cohort: "unknown_holdout", method_names: method_names,
          results_by_defect: results_by_defect, blockers: blockers, gaps: gaps,
          counterexamples: counterexamples
        )
        rows << row
      end

      recurrence = execute_recurrence!(
        root: root, fixed_pairs: context.fetch("fixed_pairs"), timeout: timeout,
        rspec_runner: rspec_runner, rows: rows, blockers: blockers, gaps: gaps
      )
      recurrence_rows = recurrence.fetch("defects")
      rows.each do |row|
        entry = recurrence_rows[row["defect_id"]]
        if entry
          row["recurrence_prevention"] = entry
          row["recurrence_prevented"] = entry["prevented"]
        else
          row["recurrence_prevention"] = {
            "status" => "not_applicable",
            "prevented" => nil,
            "reason" => "unknown holdout defect has no generating regression test in the fixed catalog"
          }
          row["recurrence_prevented"] = nil
        end
        row["detection_methods"] = method_names.select { |name| row.dig("methods", name, "detected") == true }
        row["detected_by_any"] = !row["detection_methods"].empty?
        row["defect_status"] = row_defect_status(row, method_names)
      end

      metrics = compute_metrics(rows: rows, method_names: method_names, method_runs: method_runs,
                                document: document, trials: requested_trials)
      counts = metrics.fetch("counts")
      if blockers.empty? && gaps.uniq.empty? && counts.fetch("detected").zero?
        gaps << "zero_acceptable_detections"
      end

      status = if blockers.any?
        "rejected"
      elsif gaps.any?
        "incomplete"
      else
        "valid"
      end
      reason = if status == "valid"
        "fixed and unknown holdout cohorts were separated, both independent methods executed real runtime checks with no baseline anomaly or unknown outcome, recurrence prevention and fix time were measured, and #47/#185 exports were bound"
      elsif status == "rejected"
        blockers.uniq.join("; ")
      else
        gaps.uniq.join("; ")
      end

      detection_matrix = method_names.to_h do |name|
        [name, rows.to_h { |row| [row["defect_id"], row.dig("methods", name, "status")] }]
      end
      output_hashes = {
        "detection_matrix_sha256" => canonical_sha256(detection_matrix),
        "defect_rows_sha256" => canonical_sha256(rows),
        "cohort_metrics_sha256" => canonical_sha256(metrics.fetch("cohorts")),
        "method_metrics_sha256" => canonical_sha256(metrics.fetch("methods")),
        "counterexamples_sha256" => canonical_sha256(counterexamples),
        "recurrence_prevention_sha256" => canonical_sha256(recurrence.fetch("defects"))
      }

      report["status"] = status
      report["reason"] = reason
      report["blockers"] = blockers.uniq
      report["gaps"] = gaps.uniq
      report["accepted_evaluation"] = status == "valid"
      report["execution"] = {
        "status" => "executed",
        "seed" => requested_seed,
        "pbt_trials" => requested_trials,
        "method_processes" => method_runs.length,
        "cohorts_separated" => true
      }
      report["metrics"] = metrics
      report["defects"] = rows
      report["recurrence_prevention"] = {
        "status" => recurrence.fetch("status"),
        "defect_ids" => recurrence_rows.keys,
        "defects" => recurrence_rows,
        "counts" => recurrence.fetch("counts")
      }
      report["detection_matrix"] = detection_matrix
      report["test_counts"] = counts.merge(
        "method_processes" => method_runs.length,
        "commands_recorded" => nil
      )
      report["counterexamples"] = counterexamples
      report["native_observations"] = {
        "method_runs" => method_runs.map { |run| run.reject { |key, _value| key == "parsed" } },
        "registry_basis" => context.fetch("registry_basis"),
        "recurrence_commands" => recurrence.fetch("command_records")
      }
      report["commands"] = report.fetch("commands") + recurrence.fetch("command_records")
      report["output_artifact_hashes"] = output_hashes
      report["connections"] = base_connections(
        root: root, document: document, context: context, input_hashes: input_hashes,
        report: report, executed: true
      )
      issue_47 = report.fetch("connections").fetch("issue_47")
      issue_185 = report.fetch("connections").fetch("issue_185")
      output_hashes["issue_47_export_sha256"] = issue_47.dig("artifact", "sha256")
      output_hashes["issue_185_export_sha256"] = issue_185.dig("artifact", "sha256")
      report["test_counts"]["commands_recorded"] = report.fetch("commands").length
      report["connections"]["issue_95"]["required_fields_present"] =
        (REQUIRED_REPORT_FIELDS - report.keys).empty?

      RailsFormal::Validation.defect_evaluation!(report)
      if output_path
        abs_output = File.expand_path(output_path, root)
        FileUtils.mkdir_p(File.dirname(abs_output))
        File.write(abs_output, JSON.pretty_generate(report) + "\n")
      end
      report
    rescue InvalidPlan
      raise
    end

    # ------------------------------------------------------------------
    # Plan validation and digests
    # ------------------------------------------------------------------

    def validate_plan_shape!(document)
      raise InvalidPlan, "plan must be an object" unless document.is_a?(Hash)
      raise InvalidPlan, "plan schema_version must be 1" unless document["schema_version"] == 1
      raise InvalidPlan, "plan kind must be #{PLAN_KIND}" unless document["kind"] == PLAN_KIND
      raise InvalidPlan, "issue_id must be 199" unless document["issue_id"] == 199
      raise InvalidPlan, "task_id must be W-RF02.4" unless document["task_id"] == "W-RF02.4"
      required = %w[feature_id criterion_id criteria seed pbt_trials language profile fixed_defects unknown_holdout
                    registry_basis methods recurrence_prevention expectation_provenance connections limitations]
      missing = required - document.keys
      raise InvalidPlan, "plan is missing #{missing.join(', ')}" unless missing.empty?
      raise InvalidPlan, "plan criteria must include W-RF02.4" unless Array(document["criteria"]).include?("W-RF02.4")
      raise InvalidPlan, "plan expectation_provenance must not derive from implementation" unless
        document.dig("expectation_provenance", "derived_from_implementation") == false
      true
    end

    def validate_bindings!(root:, document:, input_hashes:)
      fixed_spec = document.fetch("fixed_defects")
      holdout_spec = document.fetch("unknown_holdout")
      %w[fixed_defects unknown_holdout].each do |cohort|
        spec = document.fetch(cohort)
        check_declared_hash!(root, spec.fetch("catalog_path"), spec.fetch("catalog_sha256"), input_hashes,
                             "#{cohort} catalog")
        check_declared_hash!(root, spec.fetch("fixture_path"), spec.fetch("fixture_sha256"), input_hashes,
                             "#{cohort} fixture")
      end
      priority_rel = fixed_spec.fetch("priority_catalog_path")
      check_declared_hash!(root, priority_rel, fixed_spec.fetch("priority_catalog_sha256"), input_hashes,
                           "fixed priority catalog")
      registry_spec = document.fetch("registry_basis")
      check_declared_hash!(root, registry_spec.fetch("path"), registry_spec.fetch("sha256"), input_hashes,
                           "registry basis")
      connection_47 = document.dig("connections", "issue_47")
      check_declared_hash!(root, connection_47.fetch("plan_path"), connection_47.fetch("plan_sha256"),
                           input_hashes, "#47 neutral plan")

      begin
        regression_verification = DefectRegression.verify(
          root: root, catalog_path: fixed_spec.fetch("catalog_path")
        )
      rescue DefectRegression::InvalidCatalog => error
        raise InvalidPlan, "fixed defect catalog verification failed: #{error.message}"
      end
      fixed_catalog = load_json(repository_file!(root, fixed_spec.fetch("catalog_path"), "fixed catalog"),
                                "fixed defect catalog")
      fixed_pairs = fixed_catalog.fetch("pairs")
      fixed_ids = fixed_pairs.map { |pair| pair.fetch("id") }
      unless fixed_ids.sort == Array(fixed_spec["defect_ids"]).sort
        raise InvalidPlan, "fixed defect ids do not match the W-RF02.4 plan"
      end

      holdout_catalog = load_json(repository_file!(root, holdout_spec.fetch("catalog_path"), "holdout catalog"),
                                  "holdout defect catalog")
      validate_holdout_catalog!(holdout_catalog)
      holdout_defects = holdout_catalog.fetch("defects")
      holdout_ids = holdout_defects.map { |defect| defect.fetch("id") }
      unless holdout_ids.sort == Array(holdout_spec["defect_ids"]).sort
        raise InvalidPlan, "unknown holdout defect ids do not match the W-RF02.4 plan"
      end
      overlap = fixed_ids & holdout_ids
      raise InvalidPlan, "fixed and unknown holdout ids overlap: #{overlap.join(', ')}" unless overlap.empty?
      if File.expand_path(fixed_spec.fetch("fixture_path"), root) ==
         File.expand_path(holdout_spec.fetch("fixture_path"), root)
        raise InvalidPlan, "fixed and unknown holdout fixtures must be separate files"
      end
      if fixed_spec.fetch("catalog_path") == holdout_spec.fetch("catalog_path")
        raise InvalidPlan, "fixed and unknown holdout catalogs must be separate files"
      end
      fixed_signatures = fixed_pairs.map { |pair| pair.dig("target_property", "failure_signature") }
      holdout_signatures = holdout_defects.map { |defect| defect.dig("target_property", "failure_signature") }
      duplicate_signatures = (fixed_signatures & holdout_signatures)
      unless duplicate_signatures.empty?
        raise InvalidPlan, "fixed and holdout target signatures overlap: #{duplicate_signatures.join(', ')}"
      end

      begin
        registry_verification = DefectRegistry.verify(root: root)
      rescue DefectRegistry::InvalidRegistry => error
        raise InvalidPlan, "defect registry basis verification failed: #{error.message}"
      end
      registry_ids = registry_verification.fetch("defects").map { |entry| entry.fetch("id") }
      unless registry_ids.sort == Array(registry_spec["expected_defect_ids"]).sort
        raise InvalidPlan, "registry basis ids do not match the W-RF02.4 plan"
      end

      plan_47 = load_json(repository_file!(root, connection_47.fetch("plan_path"), "#47 neutral plan"),
                          "#47 neutral plan")
      unless Array(plan_47["apps"]).any? { |app| app["id"] == connection_47["app_id"] }
        raise InvalidPlan, "#47 neutral plan does not contain app #{connection_47['app_id'].inspect}"
      end

      recurrence = document.fetch("recurrence_prevention")
      recurrence_path = recurrence.fetch("source")
      record_hash!(root, recurrence_path, input_hashes, "recurrence source")

      {
        "fixed_catalog_path" => fixed_spec.fetch("catalog_path"),
        "fixed_catalog_sha256" => file_sha256(repository_file!(root, fixed_spec.fetch("catalog_path"), "fixed catalog")),
        "holdout_catalog_path" => holdout_spec.fetch("catalog_path"),
        "holdout_catalog_sha256" => file_sha256(repository_file!(root, holdout_spec.fetch("catalog_path"), "holdout catalog")),
        "fixed_fixture_path" => fixed_spec.fetch("fixture_path"),
        "holdout_fixture_path" => holdout_spec.fetch("fixture_path"),
        "fixed_pairs" => fixed_pairs,
        "holdout_defects" => holdout_defects,
        "regression_verification" => regression_verification,
        "registry_basis" => {
          "path" => registry_spec.fetch("path"),
          "sha256" => registry_spec.fetch("sha256"),
          "verification_status" => registry_verification.fetch("status"),
          "counts" => registry_verification.fetch("counts"),
          "real_defect_ids" => registry_verification.fetch("real_defect_ids"),
          "synthetic_mutation_ids" => registry_verification.fetch("synthetic_mutation_ids"),
          "unverified_ids" => registry_verification.fetch("unverified_ids"),
          "note" => registry_spec["notes"]
        },
        "issue_47_plan" => {
          "path" => connection_47.fetch("plan_path"),
          "sha256" => connection_47.fetch("plan_sha256"),
          "app_id" => connection_47.fetch("app_id")
        }
      }
    end

    def validate_holdout_catalog!(document)
      raise InvalidPlan, "holdout catalog must be an object" unless document.is_a?(Hash)
      raise InvalidPlan, "holdout schema_version must be 1" unless document["schema_version"] == 1
      unless document["kind"] == "rails_formal_defect_evaluation_holdout"
        raise InvalidPlan, "holdout catalog kind is invalid"
      end
      raise InvalidPlan, "holdout issue must be 199" unless document["issue_id"] || document["source_issue"] == 199
      provenance = document["expectation_provenance"]
      unless provenance.is_a?(Hash) && provenance["derived_from_implementation"] == false &&
             provenance["derived_from_fixed_regression_catalog"] == false
        raise InvalidPlan, "holdout expectation must be independent of implementation and fixed catalog"
      end
      defects = document["defects"]
      raise InvalidPlan, "holdout catalog must contain at least six defects" unless defects.is_a?(Array) && defects.length >= 6
      ids = defects.map { |defect| defect["id"] }
      unless ids.all? { |id| id.is_a?(String) && !id.strip.empty? } && ids.uniq == ids
        raise InvalidPlan, "holdout defect ids must be unique nonempty strings"
      end
      defects.each do |defect|
        id = defect.fetch("id")
        unless defect.dig("provenance", "kind") == "neutral_artificial" &&
               defect.dig("provenance", "real_defect_counted") == false
          raise InvalidPlan, "#{id}: holdout defects must be neutral artificial and never counted as real defects"
        end
        target = defect["target_property"]
        unless target.is_a?(Hash) && target["failure_signature"].to_s.start_with?(HOLDOUT_PREFIX) &&
               target["expected_buggy_status"] == "violation" && target["expected_fixed_status"] == "safe"
          raise InvalidPlan, "#{id}: holdout target property is invalid"
        end
        counter = defect["counterexample"]
        unless counter.is_a?(Hash) && counter["actions"].is_a?(Array) && !counter["actions"].empty?
          raise InvalidPlan, "#{id}: holdout counterexample actions are missing"
        end
        control = defect["normal_control"]
        unless control.is_a?(Hash) && control["actions"].is_a?(Array) && !control["actions"].empty? &&
               control["expected_observations"].is_a?(Hash) && !control["expected_observations"].empty?
          raise InvalidPlan, "#{id}: holdout normal control is missing"
        end
        unless defect["scenario"].is_a?(String) && !defect["scenario"].strip.empty?
          raise InvalidPlan, "#{id}: holdout scenario is missing"
        end
      end
      true
    end

    def validate_methods!(root:, document:, input_hashes:)
      methods = document.fetch("methods")
      raise InvalidPlan, "plan methods must be an object" unless methods.is_a?(Hash)
      unless methods.keys.sort == ISSUE_47_METHODS.sort
        raise InvalidPlan, "plan methods must declare exactly #{ISSUE_47_METHODS.join(', ')}"
      end
      REQUIRED_APPLICABLE_METHODS.each do |name|
        raise InvalidPlan, "method #{name} must be applicable" unless methods.dig(name, "applicable") == true
      end
      methods.each do |name, spec|
        unless spec.is_a?(Hash) && spec["issue_47_method"].is_a?(String)
          raise InvalidPlan, "method #{name} must declare issue_47_method"
        end
        if spec["applicable"] != true
          raise InvalidPlan, "not-applicable method #{name} must include a reason" if spec["reason"].to_s.strip.empty?
          next
        end
        command = Array(spec["command"])
        unless !command.empty? && command.all? { |arg| arg.is_a?(String) && !arg.empty? }
          raise InvalidPlan, "method #{name} command must be a nonempty argv array"
        end
        implementation = spec["oracle_implementation"]
        unless implementation.is_a?(Hash) && implementation["id"].to_s.strip != "" &&
               implementation["files"].is_a?(Array) && !implementation["files"].empty?
          raise InvalidPlan, "method #{name} must declare an oracle_implementation id and files"
        end
        implementation.fetch("files").each { |rel| record_hash!(root, rel, input_hashes, "method #{name} oracle") }
        Array(spec.dig("provenance", "files")).each do |rel|
          record_hash!(root, rel, input_hashes, "method #{name} provenance")
        end
        if arbiter_file?(implementation.fetch("files").first, root)
          raise InvalidPlan, "method #{name} cannot authorize external command execution"
        end
      end

      applicable = methods.select { |_name, spec| spec["applicable"] == true }
      ids = applicable.values.map { |spec| spec.dig("oracle_implementation", "id") }
      raise InvalidPlan, "applicable methods must use distinct oracle_implementation ids" unless ids.uniq == ids
      commands = applicable.values.map { |spec| resolved_command(Array(spec["command"])).join("\u0000") }
      raise InvalidPlan, "applicable methods must use distinct commands" unless commands.uniq == commands
      files = applicable.values.flat_map { |spec| Array(spec.dig("oracle_implementation", "files")) }
      raise InvalidPlan, "applicable methods must not share oracle implementation files" unless files.uniq == files
      true
    end

    def arbiter_file?(_path, _root)
      false
    end

    def check_declared_hash!(root, rel, expected, input_hashes, label)
      abs = repository_file!(root, rel, label)
      raise InvalidPlan, "#{label} file is missing: #{rel}" unless File.file?(abs)

      actual = file_sha256(abs)
      input_hashes[rel] = actual
      raise InvalidPlan, "#{label} digest mismatch for #{rel}" unless expected.is_a?(String) && actual == expected
      actual
    end

    def record_hash!(root, rel, input_hashes, label)
      abs = repository_file!(root, rel, label)
      raise InvalidPlan, "#{label} file is missing: #{rel}" unless File.file?(abs)

      input_hashes[rel] = file_sha256(abs)
    end

    # ------------------------------------------------------------------
    # Method execution and independent classification
    # ------------------------------------------------------------------

    def execute_methods!(root:, document:, input_hashes:, context:, seed:, trials:, timeout:,
                         command_runner:, blockers:, gaps:)
      methods = document.fetch("methods")
      runs = []
      applicable_methods(document).each do |method_name|
        spec = methods.fetch(method_name)
        COHORTS.each do |cohort|
          command = resolved_command(Array(spec.fetch("command"))) + [
            "--root", root, "--cohort", cohort, "--seed", seed.to_s, "--trials", trials.to_s
          ]
          result = run_capture(command, root: root, timeout: timeout, command_runner: command_runner)
          record = {
            "role" => "detection_method",
            "method" => method_name,
            "cohort" => cohort,
            "adapter" => spec.fetch("adapter"),
            "issue_47_method" => spec.fetch("issue_47_method"),
            "command" => display_command(Array(spec.fetch("command")), root, cohort, seed, trials),
            "resolved_command" => command,
            "exit_status" => result["exit_status"],
            "timed_out" => result["timed_out"],
            "duration_seconds" => result["duration_seconds"],
            "stdout_sha256" => result["stdout_sha256"],
            "stderr_sha256" => result["stderr_sha256"],
            "success" => result["success"]
          }
          parsed = nil
          if result["timed_out"]
            record["classification"] = "timeout"
            gaps << "non_detection_timeout: method #{method_name} cohort #{cohort}"
          elsif result["spawn_error"]
            record["classification"] = "tool_crash"
            gaps << "non_detection_tool_crash: method #{method_name} cohort #{cohort}"
          elsif !result["success"]
            record["classification"] = "tool_failure"
            gaps << "non_detection_tool_failure: method #{method_name} cohort #{cohort} exit=#{result['exit_status']}"
          else
            begin
              parsed = JSON.parse(result["stdout"].to_s)
              validate_method_output!(parsed, method_name: method_name, cohort: cohort,
                                      document: document, context: context, trials: trials, seed: seed)
              record["classification"] = "executed"
            rescue JSON::ParserError, InvalidPlan => error
              record["classification"] = "unknown"
              record["error"] = error.message
              gaps << "non_detection_unknown: method #{method_name} cohort #{cohort}: #{error.message}"
              parsed = nil
            end
          end
          record["parsed"] = parsed
          runs << record
        end
      end
      runs
    end

    def validate_method_output!(parsed, method_name:, cohort:, document:, context:, trials:, seed:)
      raise InvalidPlan, "method output must be a JSON object" unless parsed.is_a?(Hash)
      unless parsed["kind"] == "rails_formal_defect_evaluation_method_result"
        raise InvalidPlan, "method output kind is invalid"
      end
      raise InvalidPlan, "method output method mismatch" unless parsed["method"] == method_name
      raise InvalidPlan, "method output cohort mismatch" unless parsed["cohort"] == cohort

      expected_catalog = cohort == "fixed_defects" ? context.fetch("fixed_catalog_sha256") :
        context.fetch("holdout_catalog_sha256")
      if parsed["catalog_sha256"] != expected_catalog
        raise InvalidPlan, "method output catalog digest mismatch"
      end
      if method_name == "pbt"
        raise InvalidPlan, "pbt output seed mismatch" unless parsed["seed"] == seed
        raise InvalidPlan, "pbt output trials mismatch" unless parsed["trials"] == trials
      end
      expected_ids = cohort == "fixed_defects" ?
        context.fetch("fixed_pairs").map { |pair| pair["id"] } :
        context.fetch("holdout_defects").map { |defect| defect["id"] }
      defects = parsed["defects"]
      raise InvalidPlan, "method output defects must be an array" unless defects.is_a?(Array)
      unless defects.map { |row| row["id"] }.sort == expected_ids.sort
        raise InvalidPlan, "method output defect ids do not match cohort"
      end
      true
    end

    def index_method_results(method_runs:, method_names:, context:)
      index = {}
      method_runs.each do |run|
        cohort_defects = run["cohort"] == "fixed_defects" ? context.fetch("fixed_pairs") :
          context.fetch("holdout_defects")
        ids = cohort_defects.map { |entry| entry["id"] }
        ids.each { |id| (index[id] ||= {})[run["method"]] = nil }
        parsed = run["parsed"]
        next unless parsed
        parsed.fetch("defects").each do |entry|
          (index[entry.fetch("id")] ||= {})[run["method"]] = entry
        end
      end
      index
    end

    def build_defect_row(root:, defect:, cohort:, method_names:, results_by_defect:, blockers:, gaps:,
                         counterexamples:)
      id = defect.fetch("id")
      methods = {}
      method_names.each do |method_name|
        raw = results_by_defect.dig(id, method_name)
        classification = if raw.nil?
          unknown_classification("method did not produce a result for #{id}/#{method_name}")
        elsif method_name == "pbt"
          classify_pbt(raw, defect_id: id)
        else
          classify_normal(raw, defect_id: id)
        end
        if classification["baseline_anomaly"]
          blockers << "baseline_anomaly_#{id}/#{method_name}: #{classification['reason']}"
        end
        if classification["unknown"]
          gaps << "non_detection_unknown: #{id}/#{method_name}: #{classification['reason']}"
        end
        if classification["false_positive"]
          blockers << "false_positive_control: #{id}/#{method_name}: #{classification['reason']}"
        end
        methods[method_name] = classification
        if classification["detected"] && method_name == "normal"
          digest_payload = {
            "defect_id" => id, "method" => method_name,
            "failures" => classification.fetch("failures", [])
          }
          counterexamples << {
            "id" => "#{id}:normal",
            "defect_id" => id,
            "cohort" => cohort,
            "method" => "normal",
            "kind" => "single_assertion_failure",
            "failures" => classification.fetch("failures", []),
            "minimality" => "single_failure_not_input_minimized",
            "reproduced" => true,
            "digest" => canonical_sha256(digest_payload)
          }
        elsif classification["detected"] && method_name == "pbt"
          witness = raw_buggy_failures(results_by_defect.dig(id, method_name))
          unless witness.empty?
            digest_payload = { "defect_id" => id, "method" => method_name, "witness" => witness.first }
            counterexamples << {
              "id" => "#{id}:pbt:#{witness.first['index']}",
              "defect_id" => id,
              "cohort" => cohort,
              "method" => "pbt",
              "kind" => "property_counterexample",
              "input" => witness.first["input"],
              "failure" => witness.first["failure"],
              "minimality" => "seeded_random_trial_not_minimized",
              "reproduced" => true,
              "digest" => canonical_sha256(digest_payload)
            }
          end
        end
      end
      normal_duration = begin
        raw = results_by_defect.dig(id, "normal") || {}
        raw.dig("buggy", "duration_seconds").to_f + raw.dig("fixed", "duration_seconds").to_f
      rescue StandardError
        0.0
      end
      target = defect.fetch("target_property")
      {
        "defect_id" => id,
        "cohort" => cohort,
        "defect_class" => defect.fetch("defect_class"),
        "feature_id" => defect["feature_id"],
        "priority" => defect["priority"],
        "provenance_kind" => defect.dig("provenance", "kind"),
        "real_defect_counted" => defect.dig("provenance", "real_defect_counted"),
        "target_property" => {
          "id" => target.fetch("id"),
          "failure_signature" => target.fetch("failure_signature"),
          "expected_buggy_status" => target.fetch("expected_buggy_status"),
          "expected_fixed_status" => target.fetch("expected_fixed_status")
        },
        "methods" => methods,
        "fix_time_seconds" => normal_duration.round(6),
        "fix_time_basis" => "normal_method_buggy_and_fixed_runtime_wall_time"
      }
    end

    def raw_buggy_failures(entry)
      return [] unless entry.is_a?(Hash)

      Array(entry.dig("buggy", "failures")).select { |row| row.is_a?(Hash) }
    end

    def unknown_classification(reason)
      {
        "status" => "unknown",
        "detected" => false,
        "false_positive" => false,
        "unknown" => true,
        "missed" => false,
        "baseline_anomaly" => false,
        "reason" => reason,
        "buggy_status" => "missing",
        "fixed_status" => "missing",
        "failure_count" => 0,
        "duration_seconds" => 0.0
      }
    end

    def classify_normal(entry, defect_id:)
      return unknown_classification("malformed method entry") unless entry.is_a?(Hash)

      buggy = entry["buggy"]
      fixed = entry["fixed"]
      unless buggy.is_a?(Hash) && fixed.is_a?(Hash)
        return unknown_classification("missing buggy or fixed observation")
      end
      control_ok = entry.dig("control_buggy", "passed") == true &&
        entry.dig("control_fixed", "passed") == true
      buggy_status = buggy["status"]
      fixed_status = fixed["status"]
      duration = buggy["duration_seconds"].to_f + fixed["duration_seconds"].to_f
      base = {
        "status" => "unknown",
        "detected" => false,
        "false_positive" => false,
        "unknown" => false,
        "missed" => false,
        "baseline_anomaly" => !control_ok,
        "buggy_status" => buggy_status,
        "fixed_status" => fixed_status,
        "failure_count" => Array(buggy["failures"]).length,
        "duration_seconds" => duration.round(6)
      }
      unless control_ok
        return base.merge(
          "status" => "unknown",
          "unknown" => true,
          "reason" => "normal control baseline mismatch for #{defect_id}"
        )
      end
      if %w[error unknown].include?(buggy_status.to_s) || %w[error unknown].include?(fixed_status.to_s)
        return base.merge(
          "status" => "unknown",
          "unknown" => true,
          "reason" => "normal method runtime error (#{buggy_status}/#{fixed_status})"
        )
      end
      if fixed_status == "assertion_failed"
        return base.merge(
          "status" => "false_positive",
          "false_positive" => true,
          "baseline_anomaly" => true,
          "reason" => "fixed control failed deterministic normative assertion"
        )
      end
      unless %w[passed assertion_failed].include?(buggy_status) && fixed_status == "passed"
        return base.merge(
          "status" => "unknown",
          "unknown" => true,
          "reason" => "unrecognized normal method statuses"
        )
      end
      if buggy_status == "assertion_failed"
        failures = Array(buggy["failures"])
        if failures.empty?
          return base.merge(
            "status" => "unknown",
            "unknown" => true,
            "reason" => "buggy assertion failed without structured failure detail"
          )
        end
        return base.merge(
          "status" => "detected",
          "detected" => true,
          "failures" => failures,
          "reason" => "buggy failed deterministic assertion while fixed control passed"
        )
      end
      base.merge(
        "status" => "missed",
        "missed" => true,
        "reason" => "deterministic assertion passed in both buggy and fixed modes"
      )
    end

    def classify_pbt(entry, defect_id:)
      return unknown_classification("malformed pbt method entry") unless entry.is_a?(Hash)

      buggy = entry["buggy"]
      fixed = entry["fixed"]
      unless buggy.is_a?(Hash) && fixed.is_a?(Hash)
        return unknown_classification("missing pbt buggy or fixed observation")
      end
      trials = entry["trials"]
      seed = entry["seed"]
      base = {
        "status" => "unknown",
        "detected" => false,
        "false_positive" => false,
        "unknown" => false,
        "missed" => false,
        "baseline_anomaly" => false,
        "buggy_status" => buggy["status"],
        "fixed_status" => fixed["status"],
        "trials" => trials,
        "seed" => seed,
        "buggy_failed" => buggy["failed"],
        "fixed_failed" => fixed["failed"],
        "failure_count" => Array(buggy["failures"]).length,
        "duration_seconds" => (buggy["duration_seconds"].to_f + fixed["duration_seconds"].to_f).round(6)
      }
      unless trials.is_a?(Integer) && trials >= 100 && seed.is_a?(Integer)
        return base.merge("status" => "unknown", "unknown" => true,
                          "reason" => "pbt metadata lacks valid seed/trials")
      end
      if fixed["status"] == "error" || buggy["status"] == "error"
        return base.merge("status" => "unknown", "unknown" => true,
                          "reason" => "pbt runtime error in buggy or fixed mode")
      end
      fixed_clean = fixed["status"] == "passed" && fixed["failed"].to_i.zero? &&
        fixed["passed"].to_i == trials && fixed["errors_count"].to_i.zero?
      if !fixed_clean && (fixed["status"] == "assertion_failed" || fixed["failed"].to_i.positive?)
        return base.merge(
          "status" => "false_positive",
          "false_positive" => true,
          "baseline_anomaly" => true,
          "reason" => "fixed control failed #{fixed['failed']} of #{trials} PBT trials"
        )
      end
      unless fixed_clean
        return base.merge("status" => "unknown", "unknown" => true,
                          "reason" => "fixed control PBT counts are inconsistent")
      end
      if buggy["status"] == "passed" && buggy["failed"].to_i.zero?
        return base.merge("status" => "missed", "missed" => true,
                          "reason" => "pbt passed all buggy trials")
      end
      unless buggy["status"] == "assertion_failed" && buggy["failed"].to_i.positive?
        return base.merge("status" => "unknown", "unknown" => true,
                          "reason" => "buggy PBT status is inconsistent")
      end
      failures = Array(buggy["failures"])
      if failures.empty? || failures.none? { |row| row.is_a?(Hash) && row["failure"].is_a?(String) && !row["failure"].empty? }
        return base.merge("status" => "unknown", "unknown" => true,
                          "reason" => "buggy PBT failed without structured failure witness")
      end
      base.merge(
        "status" => "detected",
        "detected" => true,
        "reason" => "buggy failed #{buggy['failed']} seeded property trials while fixed passed all #{trials}"
      )
    end

    # ------------------------------------------------------------------
    # Recurrence prevention (generated RSpec reintroduction check)
    # ------------------------------------------------------------------

    def execute_recurrence!(root:, fixed_pairs:, timeout:, rspec_runner:, rows:, blockers:, gaps:)
      entries = {}
      command_records = []
      generated = fixed_pairs.map do |pair|
        id = pair.fetch("id")
        actions = pair.dig("counterexample", "actions")
        source = DefectRegression.generate_rspec(pair, actions)
        [id, source]
      end
      combined_source = generated.map(&:last).join("\n")
      combined_sha = Digest::SHA256.hexdigest(combined_source)
      directory = Dir.mktmpdir("rf02-w4-rspec-")
      spec_path = File.join(directory, "rf02_w4_recurrence_spec.rb")
      File.write(spec_path, combined_source)
      mode_results = {}
      begin
        %w[buggy fixed].each do |mode|
          env = {
            "DEFECT_REGRESSION_MODE" => mode,
            "DEFECT_REGRESSION_ROOT" => root,
            "BUNDLE_GEMFILE" => File.join(root, "rails_example/Gemfile")
          }
          command = [RbConfig.ruby, DefectRegression.rspec_bin, spec_path, "--format", "json", "--no-color"]
          started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
          stdout = ""
          stderr = ""
          status = nil
          error = nil
          begin
            stdout, stderr, status = DefectRegression.execute_command(
              command, root, timeout, env, rspec_runner, label: "recurrence #{mode}"
            )
          rescue Timeout::Error, StandardError => exc
            error = "#{exc.class}: #{exc.message}"
          end
          duration = Process.clock_gettime(Process::CLOCK_MONOTONIC) - started
          parsed = nil
          if error.nil?
            begin
              parsed = parse_rspec_json(stdout)
            rescue JSON::ParserError => exc
              error = "invalid rspec JSON output: #{exc.message}"
            end
          end
          mode_results[mode] = {
            "mode" => mode,
            "exit_status" => status && status.exitstatus,
            "duration_seconds" => duration.round(6),
            "stdout_sha256" => Digest::SHA256.hexdigest(stdout.to_s),
            "stderr_sha256" => Digest::SHA256.hexdigest(stderr.to_s),
            "parsed" => parsed,
            "error" => error
          }
          command_records << {
            "role" => "recurrence_prevention",
            "mode" => mode,
            "defect_ids" => fixed_pairs.map { |pair| pair.fetch("id") },
            "command" => [
              "ruby", relative_to_root(DefectRegression.rspec_bin, root),
              "<generated:rf02_w4_recurrence_spec.rb>", "--format", "json", "--no-color"
            ],
            "exit_status" => status && status.exitstatus,
            "classification" => error ? "unknown" : "executed",
            "duration_seconds" => duration.round(6),
            "stdout_sha256" => Digest::SHA256.hexdigest(stdout.to_s),
            "stderr_sha256" => Digest::SHA256.hexdigest(stderr.to_s),
            "spec_source_sha256" => combined_sha,
            "error" => error
          }
        end
      ensure
        FileUtils.remove_entry(directory) if directory && File.directory?(directory)
      end

      buggy_examples = rspec_examples_by_defect(mode_results["buggy"], fixed_pairs)
      fixed_examples = rspec_examples_by_defect(mode_results["fixed"], fixed_pairs)
      fixed_pairs.each do |pair|
        id = pair.fetch("id")
        source = generated.find { |row| row.first == id }.last
        buggy_example = buggy_examples[id]
        fixed_example = fixed_examples[id]
        fixed_unknown = mode_results["fixed"]["error"] || fixed_example.nil?
        error = if mode_results["buggy"]["error"]
          "buggy recurrence run: #{mode_results['buggy']['error']}"
        elsif mode_results["fixed"]["error"]
          "fixed recurrence run: #{mode_results['fixed']['error']}"
        elsif buggy_example.nil? || fixed_example.nil?
          "combined RSpec JSON did not contain an example for #{id}"
        end
        if !fixed_unknown && fixed_example["status"] != "passed"
          blockers << "baseline_anomaly_recurrence_fixed: #{id}"
        end
        prevented = error.nil? && buggy_example["status"] == "failed" && fixed_example["status"] == "passed"
        if error
          gaps << "non_detection_unknown: recurrence #{id}: #{error}"
        elsif !prevented
          gaps << "recurrence_not_prevented: #{id}"
        end
        entries[id] = {
          "defect_id" => id,
          "status" => if error
            "unknown"
          elsif prevented
            "prevented"
          else
            "not_prevented"
          end,
          "prevented" => prevented,
          "generator" => DefectRegression::RSPEC_GENERATOR,
          "spec_source_sha256" => Digest::SHA256.hexdigest(source),
          "combined_spec_sha256" => combined_sha,
          "buggy" => summarize_rspec_example(buggy_example, mode_results["buggy"]),
          "fixed" => summarize_rspec_example(fixed_example, mode_results["fixed"]),
          "error" => error
        }
      end
      prevented_count = entries.values.count { |entry| entry["prevented"] == true }
      {
        "status" => prevented_count == fixed_pairs.length ? "passed" : "incomplete",
        "defects" => entries,
        "counts" => {
          "fixed_defects" => fixed_pairs.length,
          "prevented" => prevented_count,
          "not_prevented" => fixed_pairs.length - prevented_count,
          "combined_spec_sha256" => combined_sha
        },
        "command_records" => command_records
      }
    end

    def parse_rspec_json(stdout)
      text = stdout.to_s
      start_index = text.index("{")
      end_index = text.rindex("}")
      raise JSON::ParserError, "no JSON object in RSpec output" if start_index.nil? || end_index.nil? || end_index <= start_index

      parsed = JSON.parse(text[start_index..end_index])
      raise JSON::ParserError, "RSpec JSON output has no examples array" unless parsed.is_a?(Hash) && parsed["examples"].is_a?(Array)

      parsed
    end

    def rspec_examples_by_defect(mode_result, fixed_pairs)
      return {} if mode_result["error"] || !mode_result["parsed"].is_a?(Hash)

      examples = Array(mode_result["parsed"]["examples"])
      fixed_pairs.each_with_object({}) do |pair, out|
        id = pair.fetch("id")
        match = examples.find do |example|
          example["full_description"].to_s.include?(id) ||
            example["file_path"].to_s.include?(id) ||
            example["id"].to_s.include?(id)
        end
        out[id] = match if match
      end
    end

    def summarize_rspec_example(example, mode_result)
      return {
        "classification" => mode_result["error"] ? "unknown" : "missing",
        "duration_seconds" => mode_result["duration_seconds"],
        "exit_status" => mode_result["exit_status"],
        "stdout_sha256" => mode_result["stdout_sha256"],
        "stderr_sha256" => mode_result["stderr_sha256"],
        "error" => mode_result["error"]
      } unless example

      exception = example["exception"] || {}
      {
        "classification" => example["status"],
        "duration_seconds" => example["run_time"],
        "exit_status" => mode_result["exit_status"],
        "stdout_sha256" => mode_result["stdout_sha256"],
        "stderr_sha256" => mode_result["stderr_sha256"],
        "exception_class" => exception["class"],
        "exception_message" => exception["message"],
        "error" => mode_result["error"]
      }
    end

    # ------------------------------------------------------------------
    # Metrics
    # ------------------------------------------------------------------

    def row_defect_status(row, method_names)
      statuses = method_names.map { |name| row.dig("methods", name, "status") }
      return "false_positive" if statuses.include?("false_positive")
      return "unknown" if statuses.include?("unknown") && !statuses.include?("detected")
      return "detected" if statuses.include?("detected")
      "missed"
    end

    def compute_metrics(rows:, method_names:, method_runs:, document:, trials:)
      cohorts = COHORTS.to_h do |cohort|
        cohort_rows = rows.select { |row| row["cohort"] == cohort }
        denominator = cohort_rows.length
        detected = cohort_rows.count { |row| row["detected_by_any"] == true }
        false_positive = cohort_rows.count do |row|
          method_names.any? { |name| row.dig("methods", name, "false_positive") == true }
        end
        unknown = cohort_rows.count do |row|
          method_names.any? { |name| row.dig("methods", name, "unknown") == true }
        end
        missed = cohort_rows.count do |row|
          !row["detected_by_any"] && method_names.all? { |name| row.dig("methods", name, "missed") == true }
        end
        recurrence_applicable = cohort == "fixed_defects"
        prevented = recurrence_applicable ? cohort_rows.count { |row| row["recurrence_prevented"] == true } : nil
        fix_times = cohort_rows.map { |row| row["fix_time_seconds"].to_f }
        [cohort, {
          "declared" => denominator,
          "denominator" => denominator,
          "evaluated" => cohort_rows.count { |row| method_names.any? { |name| row.dig("methods", name, "status") != "unknown" } },
          "detected" => detected,
          "missed" => missed,
          "false_positive_defects" => false_positive,
          "unknown_defects" => unknown,
          "recall" => denominator.zero? ? nil : (detected.to_f / denominator).round(4),
          "recall_numerator" => detected,
          "recall_denominator" => denominator,
          "false_positive_rate" => denominator.zero? ? nil : (false_positive.to_f / denominator).round(4),
          "unknown_rate" => denominator.zero? ? nil : (unknown.to_f / denominator).round(4),
          "recurrence_prevention_rate" => recurrence_applicable && denominator.positive? ? (prevented.to_f / denominator).round(4) : nil,
          "recurrence_prevented" => prevented,
          "recurrence_denominator" => recurrence_applicable ? denominator : 0,
          "fix_time_total_seconds" => fix_times.sum.round(6),
          "mean_fix_time_seconds" => denominator.zero? ? nil : (fix_times.sum / denominator).round(6)
        }]
      end

      per_method = method_names.to_h do |method_name|
        method_cohorts = COHORTS.to_h do |cohort|
          cohort_rows = rows.select { |row| row["cohort"] == cohort }
          applicable = cohort_rows.select { |row| row.dig("methods", method_name) }
          statuses = applicable.map { |row| row.dig("methods", method_name, "status") }
          denominator = cohort_rows.length
          detected = statuses.count("detected")
          missed = statuses.count("missed")
          false_positive = statuses.count("false_positive")
          unknown = statuses.count("unknown")
          [cohort, {
            "declared" => cohort_rows.length,
            "applicable" => applicable.length,
            "denominator" => denominator,
            "detected" => detected,
            "missed" => missed,
            "false_positive" => false_positive,
            "unknown" => unknown,
            "recall" => denominator.zero? ? nil : (detected.to_f / denominator).round(4),
            "recall_numerator" => detected,
            "recall_denominator" => denominator,
            "false_positive_rate" => denominator.zero? ? nil : (false_positive.to_f / denominator).round(4),
            "unknown_rate" => denominator.zero? ? nil : (unknown.to_f / denominator).round(4),
            "detected_ids" => applicable.select { |row| row.dig("methods", method_name, "status") == "detected" }
                                        .map { |row| row["defect_id"] },
            "missed_ids" => applicable.select { |row| row.dig("methods", method_name, "status") == "missed" }
                                      .map { |row| row["defect_id"] },
            "unknown_ids" => applicable.select { |row| row.dig("methods", method_name, "status") == "unknown" }
                                       .map { |row| row["defect_id"] },
            "false_positive_ids" => applicable.select { |row| row.dig("methods", method_name, "status") == "false_positive" }
                                              .map { |row| row["defect_id"] }
          }]
        end
        totals = method_cohorts.values.reduce({ "applicable" => 0, "denominator" => 0, "detected" => 0,
                                                "missed" => 0, "false_positive" => 0, "unknown" => 0 }) do |acc, row|
          %w[applicable denominator detected missed false_positive unknown].each do |key|
            acc[key] += row[key].to_i
          end
          acc
        end
        method_spec = document.fetch("methods").fetch(method_name)
        [method_name, {
          "adapter" => method_spec["adapter"],
          "issue_47_method" => method_spec["issue_47_method"],
          "status" => "executed",
          "cohorts" => method_cohorts,
          **totals,
          "recall" => totals["denominator"].zero? ? nil : (totals["detected"].to_f / totals["denominator"]).round(4),
          "recall_numerator" => totals["detected"],
          "recall_denominator" => totals["denominator"],
          "false_positive_rate" => totals["denominator"].zero? ? nil : (totals["false_positive"].to_f / totals["denominator"]).round(4),
          "unknown_rate" => totals["denominator"].zero? ? nil : (totals["unknown"].to_f / totals["denominator"]).round(4)
        }]
      end

      non_applicable = ISSUE_47_METHODS.reject { |name| method_names.include?(name) }.to_h do |name|
        spec = document.fetch("methods").fetch(name)
        [name, {
          "status" => "not_applicable",
          "adapter" => spec["adapter"],
          "issue_47_method" => spec["issue_47_method"],
          "reason" => spec["reason"]
        }]
      end

      counts = {
        "defects" => rows.length,
        "fixed_defects" => rows.count { |row| row["cohort"] == "fixed_defects" },
        "unknown_holdout" => rows.count { |row| row["cohort"] == "unknown_holdout" },
        "method_executions" => method_runs.length,
        "method_defect_evaluations" => rows.length * method_names.length,
        "detected" => rows.count { |row| row["detected_by_any"] == true },
        "detected_by_fixed_cohort" => cohorts.dig("fixed_defects", "detected"),
        "detected_by_holdout_cohort" => cohorts.dig("unknown_holdout", "detected"),
        "missed" => rows.count { |row| row_defect_status(row, method_names) == "missed" },
        "false_positives" => rows.count do |row|
          method_names.any? { |name| row.dig("methods", name, "false_positive") == true }
        end,
        "unknown" => rows.count do |row|
          method_names.any? { |name| row.dig("methods", name, "unknown") == true }
        end,
        "baseline_anomalies" => rows.count do |row|
          method_names.any? { |name| row.dig("methods", name, "baseline_anomaly") == true }
        end,
        "tool_failures" => method_runs.count { |run| %w[tool_failure tool_crash].include?(run["classification"]) },
        "timeouts" => method_runs.count { |run| run["classification"] == "timeout" },
        "recurrence_prevented" => cohorts.dig("fixed_defects", "recurrence_prevented").to_i,
        "recurrence_denominator" => cohorts.dig("fixed_defects", "recurrence_denominator").to_i,
        "pbt_trials" => trials
      }
      {
        "status" => "measured",
        "cohorts" => cohorts,
        "methods" => per_method.merge(non_applicable),
        "overall" => {
          "declared_defects" => rows.length,
          "detected_by_any" => counts["detected"],
          "recall" => rows.empty? ? nil : (counts["detected"].to_f / rows.length).round(4),
          "recurrence_prevention_rate" => cohorts.dig("fixed_defects", "recurrence_prevention_rate"),
          "false_positives" => counts["false_positives"],
          "unknown" => counts["unknown"],
          "mean_fix_time_seconds" => cohorts.values.map { |row| row["mean_fix_time_seconds"] }.compact.then { |a| a.empty? ? nil : (a.sum / a.length).round(6) }
        },
        "counts" => counts
      }
    end

    # ------------------------------------------------------------------
    # Report and connections
    # ------------------------------------------------------------------

    def base_report(root:, document:, input_hashes:, plan_sha:, now:)
      {
        "schema_version" => 1,
        "kind" => KIND,
        "status" => "validated",
        "reason" => nil,
        "blockers" => [],
        "gaps" => [],
        "issue_id" => 199,
        "criterion_id" => document.fetch("criterion_id"),
        "task_id" => document.fetch("task_id"),
        "feature_id" => document.fetch("feature_id"),
        "criteria" => document.fetch("criteria"),
        "language" => document.fetch("language"),
        "profile" => document.fetch("profile"),
        "commit" => current_commit(root),
        "generated_at" => parse_time(now).utc.iso8601,
        "seed" => document.fetch("seed"),
        "plan_sha256" => plan_sha,
        "input_artifact_hashes" => input_hashes.sort.to_h,
        "output_artifact_hashes" => {},
        "commands" => [],
        "tool_versions" => {
          "ruby" => "ruby #{RUBY_VERSION} (patchlevel #{RUBY_PATCHLEVEL})",
          "platform" => RUBY_PLATFORM,
          "rails_target" => "8.0.5.2",
          "activerecord_target" => "8.0.5.2",
          "sqlite3_target" => "2.6.0",
          "defect_evaluation" => "RailsFormal::DefectEvaluation schema 1"
        },
        "proof_name_and_type" => {
          "status" => "not_applicable",
          "theorems" => [],
          "reason" => "W-RF02.4 is an empirical independent defect evaluation; no new Lean theorem or axiom is asserted."
        },
        "axioms" => [],
        "assumptions" => [
          "The fixed and holdout defects are neutral repository fixtures and never counted as real OSS defects.",
          "Detection methods inspect raw runtime observations against independently authored normative predicates; their pass/fail self-reports are not trusted as metrics.",
          "Only a fixed control passing and structured failure in the buggy mode can yield a detection; tool crashes, timeouts, and baseline anomalies never count.",
          "Fix time is measured wall-clock fixture verification time, not human remediation effort.",
          "The holdout corpus is independent of the fixed regression catalog but is public in-repository, not a secret cryptographic holdout."
        ],
        "TCB" => [
          { "component" => "ruby", "version" => RUBY_VERSION, "role" => "host runtime for evaluation and fixture subprocesses" },
          { "component" => "activerecord", "version" => "8.0.5.2", "role" => "target ORM for neutral runtime fixtures" },
          { "component" => "sqlite3", "version" => "2.6.0", "role" => "in-memory database for neutral runtime fixtures" },
          { "component" => "rspec-core", "role" => "generated regression execution for recurrence prevention" },
          { "component" => "RailsFormal::DefectEvaluation", "role" => "independent method classification, metrics, and artifact export" }
        ],
        "unmodeled" => [
          "Quint model checking and Lean theorem proving are not applicable to this empirical evaluation slice and are not counted as detections.",
          "PostgreSQL, multi-process DB engines, controller/HTTP stacks, and general Rails/Ruby refinement are outside this runtime scope.",
          "No production or customer application is executed."
        ],
        "limitations" => Array(document["limitations"]),
        "native_observations" => {},
        "counterexamples" => [],
        "test_counts" => { "defects" => 0, "method_executions" => 0, "detected" => 0 },
        "metrics" => { "status" => "not_run" },
        "connections" => {}
      }
    end

    def base_connections(root:, document:, context:, input_hashes:, report:, executed:)
      fixed_ids = context.fetch("fixed_pairs").map { |pair| pair["id"] }
      holdout_ids = context.fetch("holdout_defects").map { |defect| defect["id"] }
      rows = Array(report["defects"])
      metrics = report["metrics"]
      method_names = document.fetch("methods").select { |_name, spec| spec["applicable"] == true }.keys
      method_export = ISSUE_47_METHODS.to_h do |issue_method|
        declared_methods = document.fetch("methods")
        entry = declared_methods.find { |name, spec| name == issue_method && spec["applicable"] == true } ||
          declared_methods.find { |_name, spec| spec["issue_47_method"] == issue_method }
        if entry.nil?
          next [issue_method, { "status" => "not_run", "reason" => "method not declared in plan" }]
        end
        name, spec = entry
        if spec["applicable"] != true
          next [issue_method, {
            "status" => "not_applicable",
            "adapter" => spec["adapter"],
            "reason" => spec["reason"],
            "defects_detected" => 0,
            "defects_total" => executed ? rows.length : 0
          }]
        end
        metric = executed ? metrics.dig("methods", name) : nil
        [issue_method, {
          "status" => executed ? "executed" : "not_run",
          "method_name" => name,
          "adapter" => spec["adapter"],
          "defects_total" => executed ? rows.length : 0,
          "defects_detected" => metric ? metric["detected"].to_i : 0,
          "detected_ids" => executed ? rows.select { |row| row.dig("methods", name, "detected") == true }.map { |row| row["defect_id"] } : [],
          "false_positives" => metric ? metric["false_positive"].to_i : 0,
          "unknown" => metric ? metric["unknown"].to_i : 0,
          "cohort_metrics" => metric ? metric["cohorts"] : {}
        }]
      end

      issue_47_payload = {
        "issue" => 47,
        "status" => executed ? "connected" : "not_run",
        "task_id" => document.fetch("task_id"),
        "feature_id" => document.fetch("feature_id"),
        "neutral_plan" => context.fetch("issue_47_plan"),
        "fixed_cohort" => { "defect_ids" => fixed_ids, "denominator" => fixed_ids.length },
        "holdout_cohort" => { "defect_ids" => holdout_ids, "denominator" => holdout_ids.length },
        "methods" => method_export,
        "metrics" => executed ? {
          "cohorts" => metrics.fetch("cohorts"),
          "overall" => metrics.fetch("overall")
        } : { "status" => "not_run" },
        "non_detection_policy" => {
          "baseline_anomaly_is_not_detection" => true,
          "tool_crash_is_not_detection" => true,
          "timeout_is_not_detection" => true,
          "unknown_is_not_detection" => true,
          "false_positive_is_not_detection" => true
        },
        "exports" => executed ? {
          "defect_rows" => rows.map do |row|
            {
              "defect_id" => row["defect_id"],
              "cohort" => row["cohort"],
              "defect_class" => row["defect_class"],
              "detection_methods" => row["detection_methods"],
              "detected_by_any" => row["detected_by_any"],
              "recurrence_prevented" => row["recurrence_prevented"],
              "fix_time_seconds" => row["fix_time_seconds"]
            }
          end
        } : []
      }
      issue_47_artifact = artifact_entry("rails_formal_defect_evaluation_issue_47_export", issue_47_payload)

      issue_185_payload = {
        "issue" => 185,
        "status" => executed ? "connected" : "not_run",
        "task_id" => document.fetch("task_id"),
        "feature_id" => document.fetch("feature_id"),
        "cohorts" => {
          "fixed_defects" => { "ids" => fixed_ids, "denominator" => fixed_ids.length },
          "unknown_holdout" => { "ids" => holdout_ids, "denominator" => holdout_ids.length, "independent": true }
        },
        "cohort_separation" => {
          "separate_catalogs" => true,
          "separate_fixtures" => true,
          "disjoint_ids" => (fixed_ids & holdout_ids).empty?,
          "disjoint_failure_signatures" => true
        },
        "metrics" => executed ? {
          "cohorts" => metrics.fetch("cohorts"),
          "methods" => method_names.to_h { |name| [name, metrics.fetch("methods").fetch(name)] },
          "overall" => metrics.fetch("overall")
        } : { "status" => "not_run" },
        "non_detection_accounting" => {
          "unknown" => executed ? metrics.dig("counts", "unknown").to_i : nil,
          "tool_failures" => executed ? metrics.dig("counts", "tool_failures").to_i : nil,
          "timeouts" => executed ? metrics.dig("counts", "timeouts").to_i : nil,
          "baseline_anomalies" => executed ? metrics.dig("counts", "baseline_anomalies").to_i : nil,
          "false_positives" => executed ? metrics.dig("counts", "false_positives").to_i : nil
        },
        "close_eligibility" => "not_evaluated_by_this_task",
        "note" => "Results are exported with per-defect metrics and artifact digest; Close/acceptance remain delegated to #84/#185 review gates."
      }
      issue_185_artifact = artifact_entry("rails_formal_defect_evaluation_issue_185_export", issue_185_payload)

      issue_84 = document.dig("connections", "issue_84") || {}
      {
        "issue_199" => {
          "issue" => 199,
          "task_id" => document.fetch("task_id"),
          "feature_id" => document.fetch("feature_id"),
          "criteria" => document.fetch("criteria"),
          "fixed_catalog" => {
            "path" => context.fetch("fixed_catalog_path"),
            "sha256" => context.fetch("fixed_catalog_sha256"),
            "defect_ids" => fixed_ids
          },
          "holdout_catalog" => {
            "path" => context.fetch("holdout_catalog_path"),
            "sha256" => context.fetch("holdout_catalog_sha256"),
            "defect_ids" => holdout_ids
          },
          "registry_basis" => context.fetch("registry_basis"),
          "status" => executed ? report.fetch("status") : "validated"
        },
        "issue_47" => issue_47_payload.merge("artifact" => issue_47_artifact),
        "issue_185" => issue_185_payload.merge("artifact" => issue_185_artifact),
        "issue_84" => {
          "issue" => 84,
          "sync_module" => issue_84["sync_module"],
          "issue_fixture" => issue_84["issue_fixture"],
          "close_eligibility" => issue_84["close_eligibility"] || "not_evaluated_by_this_task",
          "note" => "Requirement sync and Close eligibility remain delegated to #84 AssuranceSync/ReviewRequirementGate; this artifact does not close #199."
        },
        "issue_95" => {
          "issue" => 95,
          "protocol" => document.dig("connections", "issue_95", "protocol"),
          "required_fields_present" => true,
          "required_fields" => REQUIRED_REPORT_FIELDS,
          "native_execution" => executed,
          "regression_tests" => Array(document["related_regression_tests"])
        }
      }
    end

    def artifact_entry(kind, payload)
      {
        "kind" => kind,
        "sha256" => canonical_sha256(payload),
        "payload" => payload
      }
    end

    # ------------------------------------------------------------------
    # Helpers
    # ------------------------------------------------------------------

    def applicable_methods(document)
      document.fetch("methods").select { |_name, spec| spec["applicable"] == true }.keys
    end

    def resolved_command(command)
      command.map { |arg| arg == "ruby" ? RbConfig.ruby : arg }
    end

    def display_command(command, root, cohort, seed, trials)
      tool = command[0] == "ruby" ? "ruby" : command[0]
      script = command[1..]&.map { |arg| relative_to_root_if_possible(arg, root) } || []
      [tool, *script,
       "--root", "<repo_root>", "--cohort", cohort, "--seed", seed.to_s, "--trials", trials.to_s]
    end

    def relative_to_root_if_possible(value, root)
      root_path = File.expand_path(root).tr("\\", "/")
      abs = File.expand_path(value.to_s, root).tr("\\", "/")
      abs.start_with?("#{root_path}/") ? abs.delete_prefix("#{root_path}/") : value
    rescue StandardError
      value
    end

    def run_capture(argv, root:, timeout:, command_runner: nil)
      if command_runner
        started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
        begin
          result = command_runner.call(argv, root, timeout)
          unless result.is_a?(Array) && result.length == 3
            raise InvalidPlan, "command_runner must return [stdout, stderr, status]"
          end
          stdout, stderr, status = result
          return {
            "exit_status" => status && status.exitstatus,
            "timed_out" => false,
            "success" => status && status.success? ? true : false,
            "duration_seconds" => (Process.clock_gettime(Process::CLOCK_MONOTONIC) - started).round(6),
            "stdout" => stdout.to_s,
            "stderr" => stderr.to_s,
            "stdout_sha256" => Digest::SHA256.hexdigest(stdout.to_s),
            "stderr_sha256" => Digest::SHA256.hexdigest(stderr.to_s)
          }
        rescue Timeout::Error => error
          return {
            "exit_status" => nil, "timed_out" => true, "success" => false,
            "duration_seconds" => (Process.clock_gettime(Process::CLOCK_MONOTONIC) - started).round(6),
            "stdout" => "", "stderr" => error.message,
            "stdout_sha256" => Digest::SHA256.hexdigest(""),
            "stderr_sha256" => Digest::SHA256.hexdigest(error.message.to_s)
          }
        rescue InvalidPlan
          raise
        rescue StandardError => error
          return {
            "exit_status" => nil, "timed_out" => false, "success" => false, "spawn_error" => true,
            "duration_seconds" => (Process.clock_gettime(Process::CLOCK_MONOTONIC) - started).round(6),
            "stdout" => "", "stderr" => "#{error.class}: #{error.message}",
            "stdout_sha256" => Digest::SHA256.hexdigest(""),
            "stderr_sha256" => Digest::SHA256.hexdigest("#{error.class}: #{error.message}")
          }
        end
      end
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
          Timeout.timeout(timeout) do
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

    def relative_to_root(path, root)
      relative_path(path, root)
    rescue StandardError
      File.basename(path.to_s)
    end

    def file_sha256(path)
      Digest::SHA256.file(path).hexdigest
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
  end
end
