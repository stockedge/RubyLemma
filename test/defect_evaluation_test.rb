# frozen_string_literal: true

require "digest"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/defect_evaluation"
require_relative "fixtures/defect_evaluation/holdout_app"

# W-RF02.4 independent fixed/holdout defect evaluation tests.
class DefectEvaluationTest < Minitest::Test
  D = RailsFormal::DefectEvaluation
  V = RailsFormal::Validation
  ROOT = File.expand_path("..", __dir__)
  PLAN = File.join(ROOT, D::DEFAULT_PLAN)
  TOOL = File.join(ROOT, "tools/defect_evaluation.rb")
  RUBY = RbConfig.ruby

  FakeStatus = Struct.new(:exitstatus) do
    def success?
      exitstatus.zero?
    end
  end

  def plan_document
    JSON.parse(File.read(PLAN, encoding: "utf-8"))
  end

  def fixed_catalog
    @fixed_catalog ||= JSON.parse(File.read(File.join(ROOT, "rails_formal/defects/regressions.json"), encoding: "utf-8"))
  end

  def holdout_catalog
    @holdout_catalog ||= JSON.parse(File.read(File.join(ROOT, "rails_formal/defects/evaluation_holdout.json"), encoding: "utf-8"))
  end

  def fixed_ids
    fixed_catalog.fetch("pairs").map { |pair| pair.fetch("id") }
  end

  def holdout_ids
    holdout_catalog.fetch("defects").map { |defect| defect.fetch("id") }
  end

  def deep_copy(value)
    JSON.parse(JSON.generate(value))
  end

  def relative_to_root(path)
    File.expand_path(path, ROOT).tr("\\", "/").delete_prefix("#{ROOT.tr('\\', '/')}/")
  end

  def fake_normal_entry(id)
    {
      "id" => id,
      "scenario" => "neutral",
      "buggy" => {
        "status" => "assertion_failed",
        "failures" => ["normative violation in buggy mode"],
        "observations_sha256" => "a" * 64,
        "duration_seconds" => 0.01
      },
      "fixed" => {
        "status" => "passed",
        "failures" => [],
        "observations_sha256" => "b" * 64,
        "duration_seconds" => 0.01
      },
      "control_buggy" => { "status" => "passed", "passed" => true, "duration_seconds" => 0.005 },
      "control_fixed" => { "status" => "passed", "passed" => true, "duration_seconds" => 0.005 }
    }
  end

  def fake_pbt_entry(id, seed:, trials:)
    {
      "id" => id,
      "scenario" => "neutral",
      "seed" => seed,
      "trials" => trials,
      "buggy" => {
        "status" => "assertion_failed",
        "trials" => trials,
        "passed" => trials - 1,
        "failed" => 1,
        "errors_count" => 0,
        "failures" => [{ "index" => 0, "failure" => "property violation", "input" => { "trial" => 0 } }],
        "errors" => [],
        "duration_seconds" => 0.01
      },
      "fixed" => {
        "status" => "passed",
        "trials" => trials,
        "passed" => trials,
        "failed" => 0,
        "errors_count" => 0,
        "failures" => [],
        "errors" => [],
        "duration_seconds" => 0.01
      }
    }
  end

  def fake_envelope(method, cohort, seed: 20261215, trials: 100, modify: nil, &block)
    modifier = modify || block
    catalog_path = cohort == "fixed_defects" ?
      File.join(ROOT, "rails_formal/defects/regressions.json") :
      File.join(ROOT, "rails_formal/defects/evaluation_holdout.json")
    ids = cohort == "fixed_defects" ? fixed_ids : holdout_ids
    defects = ids.map do |id|
      entry = method == "normal" ? fake_normal_entry(id) : fake_pbt_entry(id, seed: seed, trials: trials)
      modifier.call(method, cohort, entry) if modifier
      entry
    end
    {
      "schema_version" => 1,
      "kind" => "rails_formal_defect_evaluation_method_result",
      "method" => method,
      "cohort" => cohort,
      "seed" => seed,
      "trials" => trials,
      "ruby_version" => RUBY_VERSION,
      "catalog_sha256" => Digest::SHA256.file(catalog_path).hexdigest,
      "defects" => defects
    }
  end

  def fake_command_runner(seed: 20261215, trials: 100, modify: nil, &block)
    modifier = modify || block
    lambda do |command, _root, _timeout|
      method = command.any? { |arg| arg.to_s.end_with?("normal_method.rb") } ? "normal" : "pbt"
      cohort = command[command.index("--cohort") + 1]
      doc = fake_envelope(method, cohort, seed: seed, trials: trials, modify: modifier)
      [JSON.generate(doc), "", FakeStatus.new(0)]
    end
  end

  def fake_rspec_runner(buggy_passed_ids: [], raise_timeout: false)
    lambda do |_command, _root, _timeout, env|
      raise Timeout::Error, "simulated recurrence timeout" if raise_timeout

      mode = env.fetch("DEFECT_REGRESSION_MODE")
      examples = fixed_ids.map.with_index do |id, index|
        failed = mode == "buggy" && !buggy_passed_ids.include?(id)
        {
          "id" => "./spec:#{index}",
          "full_description" => "defect regression #{id} (neutral) reproduces property without violation in fixed mode",
          "status" => failed ? "failed" : "passed",
          "run_time" => 0.001,
          "exception" => failed ? {
            "class" => "RSpec::Expectations::ExpectationNotMetError",
            "message" => "expected: \"safe\"\n     got: \"violation\""
          } : nil
        }
      end
      doc = {
        "examples" => examples,
        "summary" => {
          "example_count" => examples.length,
          "failure_count" => examples.count { |row| row["status"] == "failed" },
          "errors_outside_of_examples_count" => 0
        }
      }
      [JSON.generate(doc), "", FakeStatus.new(examples.any? { |row| row["status"] == "failed" } ? 1 : 0)]
    end
  end

  def fake_verify(seed: 20261215, trials: 100, command_runner: nil, rspec_runner: nil)
    D.verify(
      root: ROOT, plan_path: PLAN, execute: true, timeout: 30,
      seed: seed, trials: trials,
      command_runner: command_runner || fake_command_runner(seed: seed, trials: trials),
      rspec_runner: rspec_runner || fake_rspec_runner
    )
  end

  def test_positive_real_runtime_evaluation_via_cli
    Dir.mktmpdir("rf02-w4-positive-") do |directory|
      output = File.join(directory, "evaluation.json")
      stdout, stderr, status = Open3.capture3(
        RUBY, "-w", TOOL, "verify", "--root", ROOT, "--execute", "--timeout", "120",
        "--output", output, chdir: ROOT
      )
      assert_equal 0, status.exitstatus, stderr
      refute_empty stdout
      assert File.file?(output), "CLI --output did not write the evaluation artifact"
      report = JSON.parse(File.read(output, encoding: "utf-8"))
      V.defect_evaluation!(report)

      assert_equal "valid", report.fetch("status"), "blockers=#{report['blockers'].inspect} gaps=#{report['gaps'].inspect}"
      assert_equal true, report.fetch("accepted_evaluation")
      assert_equal 199, report.fetch("issue_id")
      assert_equal "W-RF02.4", report.fetch("task_id")
      assert_equal "RF02.C3", report.fetch("feature_id")
      assert_includes report.fetch("criteria"), "W-RF02.4"
      assert_empty report.fetch("blockers")
      assert_empty report.fetch("gaps")
      assert_match(/\A[0-9a-f]{40}\z|\Aunknown\z/, report.fetch("commit"))
      assert_equal "executed", report.dig("execution", "status")

      counts = report.fetch("test_counts")
      assert_equal 14, counts.fetch("defects")
      assert_equal 7, counts.fetch("fixed_defects")
      assert_equal 7, counts.fetch("unknown_holdout")
      assert_equal 4, counts.fetch("method_executions")
      assert_equal 14, counts.fetch("detected")
      assert_equal 7, counts.fetch("detected_by_fixed_cohort")
      assert_equal 7, counts.fetch("detected_by_holdout_cohort")
      assert_equal 0, counts.fetch("missed")
      assert_equal 0, counts.fetch("false_positives")
      assert_equal 0, counts.fetch("unknown")
      assert_equal 0, counts.fetch("baseline_anomalies")
      assert_equal 0, counts.fetch("tool_failures")
      assert_equal 0, counts.fetch("timeouts")
      assert_equal 7, counts.fetch("recurrence_prevented")
      assert_equal 7, counts.fetch("recurrence_denominator")
      assert_equal 100, counts.fetch("pbt_trials")

      fixed_metrics = report.dig("metrics", "cohorts", "fixed_defects")
      holdout_metrics = report.dig("metrics", "cohorts", "unknown_holdout")
      assert_equal 7, fixed_metrics.fetch("denominator")
      assert_equal 7, fixed_metrics.fetch("detected")
      assert_equal 1.0, fixed_metrics.fetch("recall")
      assert_equal 0.0, fixed_metrics.fetch("false_positive_rate")
      assert_equal 0.0, fixed_metrics.fetch("unknown_rate")
      assert_equal 1.0, fixed_metrics.fetch("recurrence_prevention_rate")
      assert_equal 7, fixed_metrics.fetch("recurrence_prevented")
      assert_operator fixed_metrics.fetch("mean_fix_time_seconds"), :>=, 0
      assert_equal 7, holdout_metrics.fetch("denominator")
      assert_equal 7, holdout_metrics.fetch("detected")
      assert_equal 1.0, holdout_metrics.fetch("recall")
      assert_equal 0.0, holdout_metrics.fetch("false_positive_rate")
      assert_equal 0.0, holdout_metrics.fetch("unknown_rate")
      assert_nil holdout_metrics.fetch("recurrence_prevention_rate")
      assert_operator holdout_metrics.fetch("mean_fix_time_seconds"), :>=, 0

      %w[normal pbt].each do |method_name|
        method_metrics = report.dig("metrics", "methods", method_name)
        assert_equal "executed", method_metrics.fetch("status")
        assert_equal 14, method_metrics.fetch("detected")
        assert_equal 1.0, method_metrics.fetch("recall")
        assert_equal 0.0, method_metrics.fetch("false_positive_rate")
        assert_equal 0.0, method_metrics.fetch("unknown_rate")
        assert_equal 7, method_metrics.dig("cohorts", "fixed_defects", "detected")
        assert_equal 7, method_metrics.dig("cohorts", "unknown_holdout", "detected")
      end
      %w[model theorem].each do |method_name|
        assert_equal "not_applicable", report.dig("metrics", "methods", method_name, "status")
        refute_empty report.dig("metrics", "methods", method_name, "reason")
      end

      defects = report.fetch("defects")
      assert_equal 14, defects.length
      assert_equal fixed_ids.sort, defects.select { |row| row["cohort"] == "fixed_defects" }.map { |row| row["defect_id"] }.sort
      assert_equal holdout_ids.sort, defects.select { |row| row["cohort"] == "unknown_holdout" }.map { |row| row["defect_id"] }.sort
      assert_empty(defects.select { |row| row["cohort"] == "fixed_defects" }.map { |row| row["defect_id"] } &
                   defects.select { |row| row["cohort"] == "unknown_holdout" }.map { |row| row["defect_id"] })
      defects.each do |row|
        assert_equal false, row.fetch("real_defect_counted")
        assert_equal true, row.fetch("detected_by_any")
        assert_equal %w[normal pbt], row.fetch("detection_methods").sort
        assert_equal %w[normal pbt], row.fetch("methods").keys.sort
        assert_operator row.fetch("fix_time_seconds"), :>=, 0
        if row["cohort"] == "fixed_defects"
          assert_equal true, row.fetch("recurrence_prevented")
          assert_equal "prevented", row.dig("recurrence_prevention", "status")
        else
          assert_nil row.fetch("recurrence_prevented")
          assert_equal "not_applicable", row.dig("recurrence_prevention", "status")
        end
      end

      assert_equal 7, report.dig("recurrence_prevention", "counts", "prevented")
      assert_equal 0, report.dig("recurrence_prevention", "counts", "not_prevented")
      assert_equal 28, report.fetch("counterexamples").length
      report.fetch("counterexamples").each do |witness|
        assert_match(/\A[0-9a-f]{64}\z/, witness.fetch("digest"))
        refute_empty witness.fetch("minimality")
        assert_equal true, witness.fetch("reproduced")
      end

      issue_47 = report.dig("connections", "issue_47")
      issue_185 = report.dig("connections", "issue_185")
      assert_equal "connected", issue_47.fetch("status")
      assert_equal "connected", issue_185.fetch("status")
      assert_equal true, issue_185.dig("cohort_separation", "separate_catalogs")
      assert_equal true, issue_185.dig("cohort_separation", "separate_fixtures")
      assert_equal true, issue_185.dig("cohort_separation", "disjoint_ids")
      assert_equal true, issue_185.dig("cohort_separation", "disjoint_failure_signatures")
      assert_equal 14, issue_47.dig("methods", "normal", "defects_detected")
      assert_equal 14, issue_47.dig("methods", "pbt", "defects_detected")
      assert_equal "not_applicable", issue_47.dig("methods", "model", "status")
      assert_equal "not_applicable", issue_47.dig("methods", "theorem", "status")
      assert_match(/\A[0-9a-f]{64}\z/, issue_47.dig("artifact", "sha256"))
      assert_match(/\A[0-9a-f]{64}\z/, issue_185.dig("artifact", "sha256"))
      assert_equal "not_evaluated_by_this_task", report.dig("connections", "issue_84", "close_eligibility")
      assert_equal true, report.dig("connections", "issue_95", "required_fields_present")
      (D::REQUIRED_REPORT_FIELDS - report.keys).each do |field|
        flunk "missing #95 evidence field #{field}"
      end
      assert_empty report.fetch("axioms")
      assert_equal "not_applicable", report.dig("proof_name_and_type", "status")
      refute_empty report.fetch("assumptions")
      refute_empty report.fetch("TCB")
      refute_empty report.fetch("unmodeled")
      refute_empty report.fetch("limitations")
      report.fetch("input_artifact_hashes").each_value do |digest|
        assert_match(/\A[0-9a-f]{64}\z/, digest)
      end
      report.fetch("output_artifact_hashes").each_value do |digest|
        assert_match(/\A[0-9a-f]{64}\z/, digest)
      end
      assert_equal 4, report.fetch("commands").count { |row| row["role"] == "detection_method" }
      assert_equal 2, report.fetch("commands").count { |row| row["role"] == "recurrence_prevention" }
      assert_equal 1, report.dig("native_observations", "registry_basis", "counts", "real_defect")
      assert_equal 1, report.dig("native_observations", "registry_basis", "counts", "synthetic_mutation")
      validation_report = JSON.parse(stdout)
      assert_equal report.fetch("status"), validation_report.fetch("status")
    end
  end

  def test_plan_and_catalog_tampering_are_rejected
    document = plan_document
    document.dig("fixed_defects")["catalog_sha256"] = "0" * 64
    error = assert_raises(D::InvalidPlan) { D.verify(root: ROOT, plan: document) }
    assert_includes error.message, "digest mismatch"

    document = plan_document
    document.dig("unknown_holdout")["catalog_sha256"] = "1" * 64
    error = assert_raises(D::InvalidPlan) { D.verify(root: ROOT, plan: document) }
    assert_includes error.message, "digest mismatch"

    document = plan_document
    document.fetch("unknown_holdout")["defect_ids"] << fixed_ids.first
    error = assert_raises(D::InvalidPlan) { D.verify(root: ROOT, plan: document) }
    assert_includes error.message, "unknown holdout defect ids"

    document = plan_document
    holdout = document.fetch("unknown_holdout")
    document.dig("fixed_defects")["fixture_path"] = holdout["fixture_path"]
    document.dig("fixed_defects")["fixture_sha256"] = holdout["fixture_sha256"]
    error = assert_raises(D::InvalidPlan) { D.verify(root: ROOT, plan: document) }
    assert_includes error.message, "separate files"

    document = plan_document
    document.dig("expectation_provenance")["derived_from_implementation"] = true
    error = assert_raises(D::InvalidPlan) { D.verify(root: ROOT, plan: document) }
    assert_includes error.message, "must not derive from implementation"

    document = plan_document
    document.dig("methods", "pbt", "oracle_implementation")["id"] = "rf02-w4-normal-independent"
    error = assert_raises(D::InvalidPlan) { D.verify(root: ROOT, plan: document) }
    assert_includes error.message, "distinct oracle_implementation ids"

    document = plan_document
    document.dig("methods", "pbt")["command"] = document.dig("methods", "normal", "command").dup
    error = assert_raises(D::InvalidPlan) { D.verify(root: ROOT, plan: document) }
    assert_includes error.message, "distinct commands"

    document = plan_document
    document.dig("methods", "pbt", "oracle_implementation")["files"] =
      document.dig("methods", "normal", "oracle_implementation", "files").dup
    error = assert_raises(D::InvalidPlan) { D.verify(root: ROOT, plan: document) }
    assert_includes error.message, "share oracle implementation files"
  end

  def test_holdout_catalog_independence_and_classification_are_rejected_when_tampered
    Dir.mktmpdir("rf02-w4-tamper-", ROOT) do |directory|
      original = holdout_catalog
      base_path = File.join(directory, "holdout_expected_true.json")
      modified = deep_copy(original)
      modified["expectation_provenance"]["derived_from_implementation"] = true
      File.write(base_path, JSON.generate(modified))
      plan = plan_document
      plan.dig("unknown_holdout")["catalog_path"] = relative_to_root(base_path)
      plan.dig("unknown_holdout")["catalog_sha256"] = Digest::SHA256.file(base_path).hexdigest
      error = assert_raises(D::InvalidPlan) { D.verify(root: ROOT, plan: plan) }
      assert_includes error.message, "holdout expectation must be independent"

      real_path = File.join(directory, "holdout_real_counted.json")
      modified = deep_copy(original)
      modified.fetch("defects").first["provenance"]["real_defect_counted"] = true
      File.write(real_path, JSON.generate(modified))
      plan = plan_document
      plan.dig("unknown_holdout")["catalog_path"] = relative_to_root(real_path)
      plan.dig("unknown_holdout")["catalog_sha256"] = Digest::SHA256.file(real_path).hexdigest
      error = assert_raises(D::InvalidPlan) { D.verify(root: ROOT, plan: plan) }
      assert_includes error.message, "neutral artificial"

      signature_path = File.join(directory, "holdout_bad_signature.json")
      modified = deep_copy(original)
      modified.fetch("defects").first.fetch("target_property")["failure_signature"] = "defect_regression:authorization_omission:bad"
      File.write(signature_path, JSON.generate(modified))
      plan = plan_document
      plan.dig("unknown_holdout")["catalog_path"] = relative_to_root(signature_path)
      plan.dig("unknown_holdout")["catalog_sha256"] = Digest::SHA256.file(signature_path).hexdigest
      error = assert_raises(D::InvalidPlan) { D.verify(root: ROOT, plan: plan) }
      assert_includes error.message, "holdout target property is invalid"
    end
  end

  def test_invalid_timeout_seed_and_trials_are_rejected
    error = assert_raises(D::InvalidPlan) { D.verify(root: ROOT, timeout: 0) }
    assert_includes error.message, "timeout must be a positive integer"

    error = assert_raises(D::InvalidPlan) { D.verify(root: ROOT, trials: 99) }
    assert_includes error.message, "trials must be an integer >= 100"

    error = assert_raises(D::InvalidPlan) { D.verify(root: ROOT, seed: "bad") }
    assert_includes error.message, "seed must be an integer"
  end

  def test_fake_valid_report_and_schema_tampering_rejected
    report = fake_verify
    assert_equal "valid", report.fetch("status"), report.fetch("reason")
    assert_equal true, report.fetch("accepted_evaluation")
    V.defect_evaluation!(report)

    tampered = deep_copy(report)
    tampered["blockers"] = ["unexpected blocker"]
    assert_raises(ArgumentError) { V.defect_evaluation!(tampered) }

    tampered = deep_copy(report)
    tampered.dig("connections", "issue_47", "artifact", "payload")["issue"] = 999
    error = assert_raises(ArgumentError) { V.defect_evaluation!(tampered) }
    assert_includes error.message, "artifact digest is stale"

    tampered = deep_copy(report)
    tampered.delete("axioms")
    assert_raises(ArgumentError) { V.defect_evaluation!(tampered) }

    tampered = deep_copy(report)
    tampered["status"] = "valid"
    tampered["gaps"] = ["should not be valid with gaps"]
    assert_raises(ArgumentError) { V.defect_evaluation!(tampered) }
  end

  def test_tool_crash_and_timeout_are_not_detections
    crash_runner = lambda do |_command, _root, _timeout|
      ["", "tool crashed before producing JSON", FakeStatus.new(1)]
    end
    crashed = fake_verify(command_runner: crash_runner)
    assert_equal "incomplete", crashed.fetch("status")
    assert_equal false, crashed.fetch("accepted_evaluation")
    assert_equal 0, crashed.dig("test_counts", "detected")
    assert_equal 4, crashed.dig("test_counts", "tool_failures")
    assert_equal 14, crashed.dig("test_counts", "unknown")
    assert(crashed.fetch("gaps").any? { |gap| gap.include?("non_detection_tool_failure") })
    assert(crashed.fetch("defects").all? { |row| row["detected_by_any"] == false })
    assert(crashed.fetch("defects").all? { |row| row["detection_methods"].empty? })
    V.defect_evaluation!(crashed)

    timeout_runner = lambda do |_command, _root, _timeout|
      raise Timeout::Error, "simulated method timeout"
    end
    timed_out = fake_verify(command_runner: timeout_runner)
    assert_equal "incomplete", timed_out.fetch("status")
    assert_equal 0, timed_out.dig("test_counts", "detected")
    assert_equal 4, timed_out.dig("test_counts", "timeouts")
    assert(timed_out.fetch("gaps").any? { |gap| gap.include?("non_detection_timeout") })
    assert(timed_out.fetch("defects").all? { |row| row["detected_by_any"] == false })
    V.defect_evaluation!(timed_out)
  end

  def test_unknown_exit_and_forged_self_report_are_not_detections
    unknown_exit_runner = lambda do |command, _root, _timeout|
      method = command.any? { |arg| arg.to_s.end_with?("normal_method.rb") } ? "normal" : "pbt"
      cohort = command[command.index("--cohort") + 1]
      doc = fake_envelope(method, cohort)
      doc["detected"] = true
      doc["status"] = "detected"
      doc.fetch("defects").each { |entry| entry["detected"] = true }
      [JSON.generate(doc), "", FakeStatus.new(77)]
    end
    unknown_exit = fake_verify(command_runner: unknown_exit_runner)
    assert_equal "incomplete", unknown_exit.fetch("status")
    assert_equal 0, unknown_exit.dig("test_counts", "detected")
    assert_equal 4, unknown_exit.dig("test_counts", "tool_failures")
    assert(unknown_exit.fetch("gaps").any? { |gap| gap.include?("non_detection_tool_failure") })

    forged_runner = lambda do |command, _root, _timeout|
      method = command.any? { |arg| arg.to_s.end_with?("normal_method.rb") } ? "normal" : "pbt"
      cohort = command[command.index("--cohort") + 1]
      doc = fake_envelope(method, cohort) do |_method, _cohort, entry|
        entry["detected"] = true
        entry["status"] = "detected"
        entry["buggy"]["status"] = "passed"
        entry["buggy"]["failures"] = []
        entry["buggy"]["failed"] = 0 if entry["buggy"].key?("failed")
      end
      doc["detected"] = true
      [JSON.generate(doc), "", FakeStatus.new(0)]
    end
    forged = fake_verify(command_runner: forged_runner)
    assert_equal "incomplete", forged.fetch("status")
    assert_equal 0, forged.dig("test_counts", "detected")
    assert_equal 14, forged.dig("test_counts", "missed")
    assert(forged.fetch("gaps").any? { |gap| gap.include?("zero_acceptable_detections") })
    assert(forged.fetch("defects").all? { |row| row["detected_by_any"] == false })
    assert(forged.fetch("defects").all? { |row| row.dig("methods", "normal", "status") == "missed" })
  end

  def test_structured_failure_detail_is_required_for_detection
    target_id = fixed_ids.first
    runner = fake_command_runner do |method, cohort, entry|
      next unless method == "normal" && cohort == "fixed_defects" && entry["id"] == target_id

      entry["buggy"]["failures"] = []
    end
    report = fake_verify(command_runner: runner)
    assert_equal "incomplete", report.fetch("status")
    row = report.fetch("defects").find { |item| item["defect_id"] == target_id }
    assert_equal "unknown", row.dig("methods", "normal", "status")
    assert_equal false, row.dig("methods", "normal", "detected")
    assert_equal true, row.dig("methods", "normal", "unknown")
    assert_operator report.dig("test_counts", "unknown"), :>=, 1
    assert(report.fetch("gaps").any? { |gap| gap.include?("structured failure detail") })
  end

  def test_false_positive_fixed_control_rejects_and_is_not_detection
    target_id = fixed_ids.first
    runner = fake_command_runner do |method, cohort, entry|
      next unless method == "normal" && cohort == "fixed_defects" && entry["id"] == target_id

      entry["fixed"] = {
        "status" => "assertion_failed",
        "failures" => ["fixed control incorrectly flagged"],
        "duration_seconds" => 0.01
      }
    end
    report = fake_verify(command_runner: runner)
    assert_equal "rejected", report.fetch("status")
    assert_equal false, report.fetch("accepted_evaluation")
    assert_operator report.dig("test_counts", "false_positives"), :>=, 1
    assert_operator report.dig("test_counts", "baseline_anomalies"), :>=, 1
    row = report.fetch("defects").find { |item| item["defect_id"] == target_id }
    assert_equal "false_positive", row.dig("methods", "normal", "status")
    assert_equal false, row.dig("methods", "normal", "detected")
    assert_equal true, row.dig("methods", "normal", "false_positive")
    assert(report.fetch("blockers").any? { |blocker| blocker.include?("false_positive_control") })
    assert(report.fetch("blockers").any? { |blocker| blocker.include?("baseline_anomaly") })
    V.defect_evaluation!(report)
  end

  def test_normal_control_baseline_mismatch_is_rejected
    target_id = holdout_ids.first
    runner = fake_command_runner do |method, cohort, entry|
      next unless method == "normal" && cohort == "unknown_holdout" && entry["id"] == target_id

      entry["control_fixed"]["passed"] = false
      entry["control_fixed"]["status"] = "baseline_mismatch"
    end
    report = fake_verify(command_runner: runner)
    assert_equal "rejected", report.fetch("status")
    assert_equal false, report.fetch("accepted_evaluation")
    assert(report.fetch("blockers").any? { |blocker| blocker.include?("baseline_anomaly") })
    row = report.fetch("defects").find { |item| item["defect_id"] == target_id }
    assert_equal false, row.dig("methods", "normal", "detected")
    assert_equal true, row.dig("methods", "normal", "unknown")
    assert_operator report.dig("test_counts", "baseline_anomalies"), :>=, 1
  end

  def test_recurrence_not_prevented_and_timeout_do_not_count_as_success
    target_id = fixed_ids.first
    report = fake_verify(rspec_runner: fake_rspec_runner(buggy_passed_ids: [target_id]))
    assert_equal "incomplete", report.fetch("status")
    assert_equal false, report.fetch("accepted_evaluation")
    assert_equal 6, report.dig("recurrence_prevention", "counts", "prevented")
    assert_equal 1, report.dig("recurrence_prevention", "counts", "not_prevented")
    assert_includes report.fetch("gaps"), "recurrence_not_prevented: #{target_id}"
    row = report.fetch("defects").find { |item| item["defect_id"] == target_id }
    assert_equal false, row.fetch("recurrence_prevented")
    assert_equal "not_prevented", row.dig("recurrence_prevention", "status")
    assert_operator report.dig("metrics", "cohorts", "fixed_defects", "recurrence_prevention_rate"), :<, 1.0
    V.defect_evaluation!(report)

    timeout_report = fake_verify(rspec_runner: fake_rspec_runner(raise_timeout: true))
    assert_equal "incomplete", timeout_report.fetch("status")
    assert_equal 0, timeout_report.dig("recurrence_prevention", "counts", "prevented")
    assert_equal 7, timeout_report.dig("recurrence_prevention", "counts", "not_prevented")
    assert(timeout_report.fetch("gaps").any? { |gap| gap.include?("non_detection_unknown: recurrence") })
    assert(timeout_report.fetch("defects").select { |row| row["cohort"] == "fixed_defects" }
                        .all? { |row| row["recurrence_prevented"] == false })
    V.defect_evaluation!(timeout_report)
  end

  def test_holdout_fixture_buggy_fixed_pairs_and_normal_controls
    DefectEvaluationHoldout.ensure_schema!
    holdout_catalog.fetch("defects").each do |defect|
      scenario = defect.fetch("scenario")
      signature = defect.dig("target_property", "failure_signature")
      actions = defect.dig("counterexample", "actions")
      buggy = DefectEvaluationHoldout.replay(scenario: scenario, actions: actions, mode: "buggy")
      assert_equal "violation", buggy.fetch("status"), scenario
      assert_equal signature, buggy.fetch("violation_signature"), scenario
      fixed = DefectEvaluationHoldout.replay(scenario: scenario, actions: actions, mode: "fixed")
      assert_equal "safe", fixed.fetch("status"), scenario
      assert_nil fixed.fetch("violation_signature"), scenario

      control_actions = defect.dig("normal_control", "actions")
      expected = defect.dig("normal_control", "expected_observations")
      %w[buggy fixed].each do |mode|
        control = DefectEvaluationHoldout.replay(scenario: scenario, actions: control_actions, mode: mode)
        assert_equal "safe", control.fetch("status"), "#{scenario}/#{mode}"
        assert RailsFormal::DefectRegression.observations_match?(control.fetch("observations"), expected),
               "#{scenario}/#{mode}"
      end
    end
  end

  def test_cli_help_verify_unknown_and_invalid_exit_codes
    help_out, help_err, help_status = Open3.capture3(RUBY, TOOL, "--help", chdir: ROOT)
    assert_equal 0, help_status.exitstatus
    assert_includes help_out, "ruby tools/defect_evaluation.rb verify"
    assert_includes help_out, "--execute"
    assert_empty help_err

    out, err, status = Open3.capture3(RUBY, "-w", TOOL, "verify", "--root", ROOT, chdir: ROOT)
    assert_equal 0, status.exitstatus, err
    report = JSON.parse(out)
    assert_equal "validated", report.fetch("status")
    assert_equal "not_run", report.dig("execution", "status")
    V.defect_evaluation!(report)

    _out, _err, unknown_status = Open3.capture3(RUBY, TOOL, "bogus", chdir: ROOT)
    assert_equal 2, unknown_status.exitstatus

    _out, _err, bad_option_status = Open3.capture3(
      RUBY, TOOL, "verify", "--root", ROOT, "--trials", "not-an-int", chdir: ROOT
    )
    assert_equal 2, bad_option_status.exitstatus

    invalid_out, invalid_err, invalid_status = Open3.capture3(
      RUBY, TOOL, "verify", "--root", ROOT, "--timeout", "0", chdir: ROOT
    )
    assert_equal 1, invalid_status.exitstatus
    assert_equal "invalid", JSON.parse(invalid_out).fetch("status")
    refute_empty invalid_err

    Dir.mktmpdir("rf02-w4-cli-") do |directory|
      invalid = File.join(directory, "plan.json")
      File.write(invalid, JSON.generate("schema_version" => 2, "kind" => "rails_formal_rf02_w4_plan"))
      invalid_plan_out, invalid_plan_err, invalid_plan_status = Open3.capture3(
        RUBY, TOOL, "verify", "--root", ROOT, "--plan", invalid, chdir: ROOT
      )
      assert_equal 1, invalid_plan_status.exitstatus
      assert_equal "invalid", JSON.parse(invalid_plan_out).fetch("status")
      refute_empty invalid_plan_err
    end
  end
end
