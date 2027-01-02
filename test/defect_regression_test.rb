# frozen_string_literal: true

require "digest"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/defect_regression"
require_relative "fixtures/defect_regression/neutral_buggy_fixed_app"

# W-RF02.3 neutral buggy/fixed regression pipeline tests.
class DefectRegressionTest < Minitest::Test
  D = RailsFormal::DefectRegression
  F = DefectRegressionFixture
  ROOT = File.expand_path("..", __dir__)
  CATALOG = File.join(ROOT, D::DEFAULT_CATALOG)
  TOOL = File.join(ROOT, "tools/defect_regression.rb")
  ORACLE = File.join(ROOT, "tools/defect_regression_oracle.rb")
  FakeStatus = Struct.new(:exitstatus) do
    def success?
      exitstatus.zero?
    end
  end

  def catalog_document
    JSON.parse(File.read(CATALOG, encoding: "utf-8"))
  end

  def duplicate_catalog
    JSON.parse(JSON.generate(catalog_document))
  end

  def verify_document(document, **options)
    D.verify(root: ROOT, document: document, **options)
  end

  def test_catalog_validates_seven_pairs_six_critical_classes_and_digest_bindings
    report = D.verify(root: ROOT)
    assert_equal "validated", report.fetch("status")
    assert_equal 199, report.fetch("source_issue")
    assert_equal "W-RF02.3", report.fetch("task_id")
    assert_equal "not_run", report.dig("execution", "status")
    assert_equal({
                   "pairs" => 7,
                   "critical_defect_classes" => 6,
                   "noncritical_defect_classes" => 1,
                   "required_critical_defect_classes" => 6,
                   "real_oss_defects" => 0,
                   "neutral_artificial_pairs" => 7
                 }, report.fetch("counts"))
    assert_equal D::REQUIRED_CLASSES.sort,
                 report.fetch("pairs").select { |row| row.fetch("critical") }
                       .map { |row| row.fetch("defect_class") }.sort
    assert_equal ["boundary_value"],
                 report.fetch("pairs").reject { |row| row.fetch("critical") }
                       .map { |row| row.fetch("defect_class") }

    report.fetch("pairs").each do |row|
      assert_equal "neutral_artificial", row.fetch("provenance_kind")
      assert_equal false, row.fetch("real_defect_counted")
      assert_includes row.fetch("required_methods_by_33"), "normal_test"
    end
    assert report.fetch("fixture_files").all? { |row| row.fetch("verified") == true }
    assert_equal D::DEFAULT_ORACLE, report.dig("oracle", "path")
    refute_empty report.fetch("evaluation_reuse").fetch("rf37")
    refute_empty report.fetch("evaluation_reuse").fetch("rf38")
    refute_empty report.fetch("evaluation_reuse").fetch("rf47")
  end

  def test_schema_semantic_and_digest_tampering_are_rejected
    document = duplicate_catalog
    document["schema_version"] = 2
    assert_raises(D::InvalidCatalog) { verify_document(document) }

    document = duplicate_catalog
    document.fetch("pairs").first.fetch("provenance")["real_defect_counted"] = true
    assert_raises(D::InvalidCatalog) { verify_document(document) }

    document = duplicate_catalog
    document.fetch("pairs").first.fetch("provenance")["kind"] = "public_oss_source_revision"
    assert_raises(D::InvalidCatalog) { verify_document(document) }

    document = duplicate_catalog
    document.fetch("pairs").first.fetch("target_property")["failure_signature"] = "other:signature"
    error = assert_raises(D::InvalidCatalog) { verify_document(document) }
    assert_includes error.message, "failure signature must bind the defect class"

    document = duplicate_catalog
    document.fetch("pairs")[1]["id"] = document.fetch("pairs").first.fetch("id")
    error = assert_raises(D::InvalidCatalog) { verify_document(document) }
    assert_includes error.message, "duplicate defect pair id"

    document = duplicate_catalog
    document.fetch("required_critical_defect_classes").delete("retry_duplication")
    error = assert_raises(D::InvalidCatalog) { verify_document(document) }
    assert_includes error.message, "required_critical_defect_classes"

    document = duplicate_catalog
    document.fetch("pairs").first["critical"] = false
    error = assert_raises(D::InvalidCatalog) { verify_document(document) }
    assert_includes error.message, "critical flag false disagrees with priority"

    document = duplicate_catalog
    document.fetch("pairs").first["feature_id"] = "RF-FEAT-999"
    error = assert_raises(D::InvalidCatalog) { verify_document(document) }
    assert_includes error.message, "unknown priority feature"

    document = duplicate_catalog
    document.fetch("pairs").first["feature_id"] = "RF-FEAT-002"
    error = assert_raises(D::InvalidCatalog) { verify_document(document) }
    assert_includes error.message, "does not register authorization_omission"

    document = duplicate_catalog
    document.fetch("pairs").first.fetch("fixed_revision")["behavior"] =
      document.fetch("pairs").first.fetch("buggy_revision").fetch("behavior")
    error = assert_raises(D::InvalidCatalog) { verify_document(document) }
    assert_includes error.message, "behaviors must differ"

    document = duplicate_catalog
    document.fetch("pairs").first.fetch("counterexample").fetch("actions") << { "type" => "shell" }
    error = assert_raises(D::InvalidCatalog) { verify_document(document) }
    assert_includes error.message, "unsupported action type"

    document = duplicate_catalog
    document.fetch("fixture_files").first["sha256"] = "0" * 64
    error = assert_raises(D::InvalidCatalog) { verify_document(document) }
    assert_includes error.message, "digest changed"

    document = duplicate_catalog
    document.fetch("oracle")["sha256"] = "1" * 64
    error = assert_raises(D::InvalidCatalog) { verify_document(document) }
    assert_includes error.message, "oracle digest changed"

    document = duplicate_catalog
    document.fetch("fixture_files").find { |row| row["path"] == D::PRIORITY_CATALOG }["sha256"] = "2" * 64
    error = assert_raises(D::InvalidCatalog) { verify_document(document) }
    assert_includes error.message, "digest changed"
  end

  def test_environment_pins_and_priority_feature_linkage_are_checked
    document = duplicate_catalog
    document.dig("environment", "runtime")["version"] = "4.0.10"
    error = assert_raises(D::InvalidCatalog) { verify_document(document) }
    assert_includes error.message, "does not match Gemfile.lock"

    document = duplicate_catalog
    document.dig("environment", "dependencies").find { |row| row["name"] == "sqlite3" }["version"] = "9.9.9"
    error = assert_raises(D::InvalidCatalog) { verify_document(document) }
    assert_includes error.message, "not pinned in Gemfile.lock"

    document = duplicate_catalog
    document.dig("pairs").first.dig("input", "db")["mode"] = "file"
    error = assert_raises(D::InvalidCatalog) { verify_document(document) }
    assert_includes error.message, "JSON Schema defect-regression validation failed"

    document = duplicate_catalog
    document.dig("environment", "database")["adapter"] = "postgresql"
    assert_raises(D::InvalidCatalog) { verify_document(document) }

    document = duplicate_catalog
    document.dig("environment", "lockfile")["sha256"] = "3" * 64
    error = assert_raises(D::InvalidCatalog) { verify_document(document) }
    assert_includes error.message, "digest changed"

    document = duplicate_catalog
    document.dig("pairs").first["risks"] = { "not_a_risk" => "high" }
    assert_raises(D::InvalidCatalog) { verify_document(document) }
  end

  def test_input_validation_rejects_invalid_timeouts_budget_and_trials
    error = assert_raises(D::InvalidCatalog) { D.verify(root: ROOT, timeout: 0) }
    assert_includes error.message, "timeout must be a positive integer"

    error = assert_raises(D::InvalidCatalog) { D.verify(root: ROOT, pbt_trials: 99) }
    assert_includes error.message, "pbt_trials"

    error = assert_raises(D::InvalidCatalog) { D.verify(root: ROOT, max_attempts: 0) }
    assert_includes error.message, "max_attempts"
  end

  def oracle_result_document(pair, mode, counter_status:, signature:, control_observations:)
    runtime = {
      "provenance" => "rails_active_record_sqlite",
      "framework" => "rails_active_record",
      "rails_version" => "8.0.5.2",
      "activerecord_version" => "8.0.5.2",
      "sqlite3_gem_version" => "2.6.0"
    }
    actions = pair.dig("counterexample", "actions")
    {
      "schema_version" => 1,
      "kind" => "rails_formal_defect_regression_oracle_result",
      "pair_id" => pair.fetch("id"),
      "scenario" => pair.fetch("defect_class"),
      "mode" => mode,
      "actions_source" => "catalog",
      "actions_sha256" => Digest::SHA256.hexdigest(JSON.generate(actions)),
      "runtime" => runtime,
      "counterexample" => {
        "status" => counter_status,
        "violation_signature" => signature,
        "executed_steps" => actions.length,
        "actions" => actions,
        "observations" => {},
        "action_results" => [],
        "abnormal" => nil
      },
      "normal_control" => {
        "status" => "safe",
        "violation_signature" => nil,
        "executed_steps" => pair.dig("normal_control", "actions").length,
        "actions" => pair.dig("normal_control", "actions"),
        "observations" => control_observations,
        "action_results" => [],
        "abnormal" => nil
      }
    }
  end

  def test_execute_rejects_wrong_buggy_fixed_and_control_oracle_results
    pair = catalog_document.fetch("pairs").first
    signature = pair.dig("target_property", "failure_signature")
    expected_observations = pair.dig("normal_control", "expected_observations")

    bad_buggy = lambda do |command, _root, _timeout, _env|
      mode = command[command.index("--mode") + 1]
      doc = oracle_result_document(pair, mode, counter_status: "safe", signature: nil,
                                   control_observations: expected_observations)
      [JSON.generate(doc), "", FakeStatus.new(0)]
    end
    error = assert_raises(D::InvalidCatalog) do
      D.verify(root: ROOT, execute: true, command_runner: bad_buggy)
    end
    assert_includes error.message, "expected violation"

    bad_fixed = lambda do |command, _root, _timeout, _env|
      mode = command[command.index("--mode") + 1]
      if mode == "buggy"
        doc = oracle_result_document(pair, mode, counter_status: "violation", signature: signature,
                                     control_observations: expected_observations)
      else
        doc = oracle_result_document(pair, mode, counter_status: "violation", signature: signature,
                                     control_observations: expected_observations)
      end
      [JSON.generate(doc), "", FakeStatus.new(0)]
    end
    error = assert_raises(D::InvalidCatalog) do
      D.verify(root: ROOT, execute: true, command_runner: bad_fixed)
    end
    assert_includes error.message, "expected safe"

    bad_control = lambda do |command, _root, _timeout, _env|
      mode = command[command.index("--mode") + 1]
      if mode == "buggy"
        doc = oracle_result_document(pair, mode, counter_status: "violation", signature: signature,
                                     control_observations: { "balance" => 999 })
      else
        doc = oracle_result_document(pair, mode, counter_status: "safe", signature: nil,
                                     control_observations: expected_observations)
      end
      [JSON.generate(doc), "", FakeStatus.new(0)]
    end
    error = assert_raises(D::InvalidCatalog) do
      D.verify(root: ROOT, execute: true, command_runner: bad_control)
    end
    assert_includes error.message, "normal control observations differ"

    timeout_runner = lambda do |_command, _root, _timeout, _env|
      raise Timeout::Error, "simulated oracle timeout"
    end
    error = assert_raises(D::InvalidCatalog) do
      D.verify(root: ROOT, execute: true, command_runner: timeout_runner)
    end
    assert_includes error.message, "oracle timed out"
  end

  def test_oracle_cli_help_invalid_modes_and_real_buggy_fixed_control
    out, _err, status = Open3.capture3(RbConfig.ruby, ORACLE, "--help", chdir: ROOT)
    assert_equal 0, status.exitstatus
    assert_includes out, "defect_regression_oracle.rb"

    _out, _err, bad_mode = Open3.capture3(
      RbConfig.ruby, ORACLE, "--pair-id", "RF-REG-0001", "--mode", "other", chdir: ROOT
    )
    assert_equal 2, bad_mode.exitstatus

    _out, _err, bad_pair = Open3.capture3(
      RbConfig.ruby, ORACLE, "--pair-id", "RF-REG-9999", "--mode", "buggy", chdir: ROOT
    )
    assert_equal 1, bad_pair.exitstatus

    pair = catalog_document.fetch("pairs").first
    %w[buggy fixed].each do |mode|
      stdout, stderr, run = Open3.capture3(
        RbConfig.ruby, ORACLE, "--root", ROOT, "--pair-id", pair.fetch("id"), "--mode", mode, chdir: ROOT
      )
      assert_equal 0, run.exitstatus, stderr
      result = JSON.parse(stdout)
      assert_equal "rails_active_record_sqlite", result.dig("runtime", "provenance")
      assert_equal "rails_active_record", result.dig("runtime", "framework")
      assert_equal "8.0.5.2", result.dig("runtime", "rails_version")
      assert_equal "8.0.5.2", result.dig("runtime", "activerecord_version")
      assert_equal "2.6.0", result.dig("runtime", "sqlite3_gem_version")
      assert_equal "safe", result.dig("normal_control", "status")
      assert D.observations_match?(
        result.dig("normal_control", "observations"),
        pair.dig("normal_control", "expected_observations")
      )
      if mode == "buggy"
        assert_equal "violation", result.dig("counterexample", "status")
        assert_equal pair.dig("target_property", "failure_signature"),
                     result.dig("counterexample", "violation_signature")
      else
        assert_equal "safe", result.dig("counterexample", "status")
        assert_nil result.dig("counterexample", "violation_signature")
      end
    end

    Dir.mktmpdir("defect-regression-actions-") do |directory|
      actions = [{ "type" => "approve_leave", "actor_id" => 1, "request_id" => 1 }]
      actions_path = File.join(directory, "minimized.json")
      File.write(actions_path, JSON.generate(actions))
      stdout, stderr, run = Open3.capture3(
        RbConfig.ruby, ORACLE, "--root", ROOT, "--pair-id", pair.fetch("id"),
        "--mode", "buggy", "--actions-file", actions_path, chdir: ROOT
      )
      assert_equal 0, run.exitstatus, stderr
      result = JSON.parse(stdout)
      assert_equal "actions_file", result.fetch("actions_source")
      assert_equal actions, result.dig("counterexample", "actions")
      assert_equal "violation", result.dig("counterexample", "status")
    end
  end

  def test_fixture_all_pairs_buggy_fixed_normal_control_and_fixed_pbt
    D.load_fixture_app!
    catalog_document.fetch("pairs").each do |pair|
      scenario = pair.fetch("defect_class")
      signature = pair.dig("target_property", "failure_signature")
      counter = pair.dig("counterexample", "actions")
      control = pair.dig("normal_control", "actions")
      expected_control = pair.dig("normal_control", "expected_observations")

      buggy = F.replay(scenario: scenario, actions: counter, mode: "buggy")
      assert_equal "violation", buggy.fetch("status"), scenario
      assert_equal signature, buggy.fetch("violation_signature"), scenario
      assert_equal "safe", F.replay(scenario: scenario, actions: control, mode: "buggy").fetch("status")
      assert D.observations_match?(
        F.replay(scenario: scenario, actions: control, mode: "buggy").fetch("observations"),
        expected_control
      ), "#{scenario}: buggy normal control observations mismatched"

      fixed = F.replay(scenario: scenario, actions: counter, mode: "fixed")
      assert_equal "safe", fixed.fetch("status"), scenario
      assert_nil fixed.fetch("violation_signature"), scenario
      assert_equal "safe", F.replay(scenario: scenario, actions: control, mode: "fixed").fetch("status")
      assert D.observations_match?(
        F.replay(scenario: scenario, actions: control, mode: "fixed").fetch("observations"),
        expected_control
      ), "#{scenario}: fixed normal control observations mismatched"

      fixed_pbt = F.run_pbt(scenario: scenario, mode: "fixed", seed: 20261215, trials: 100)
      assert_equal 100, fixed_pbt.fetch("trials"), scenario
      assert_equal 0, fixed_pbt.fetch("failed"), "#{scenario}: #{fixed_pbt['failures'].inspect}"
      assert_equal 100, fixed_pbt.fetch("passed"), scenario
    end
  end

  def test_fixture_buggy_pbt_detects_all_pairs_and_min_trials_is_enforced
    D.load_fixture_app!
    catalog_document.fetch("pairs").each do |pair|
      scenario = pair.fetch("defect_class")
      buggy_pbt = F.run_pbt(scenario: scenario, mode: "buggy", seed: 20261215, trials: 100)
      assert_operator buggy_pbt.fetch("failed"), :>, 0, "#{scenario}: buggy PBT did not detect defect"
    end
    error = assert_raises(ArgumentError) do
      F.run_pbt(scenario: "authorization_omission", mode: "fixed", seed: 1, trials: 99)
    end
    assert_includes error.message, "trials must be >= 100"
  end

  def test_rf37_minimization_and_generated_rspec_real_failure_on_buggy_pass_on_fixed
    D.load_fixture_app!
    pair = catalog_document.fetch("pairs").first
    minimization = D.minimize_counterexample!(pair, 500)
    assert_equal "minimized", minimization.fetch("status")
    assert_equal true, minimization.fetch("minimized")
    assert_equal pair.dig("target_property", "failure_signature"),
                 minimization.dig("minimization", "signature")
    assert_equal true, minimization.dig("minimization", "reverified")
    actions = minimization.fetch("actions")
    refute_empty actions
    assert_operator actions.length, :<, pair.dig("counterexample", "actions").length
    refute actions.any? { |action| action["type"] == "noop" }

    source = D.generate_rspec(pair, actions)
    assert_includes source, "RSpec.describe"
    assert_includes source, pair.fetch("id")
    assert_includes source, pair.dig("target_property", "id")
    assert_match(/\A[0-9a-f]{64}\z/, Digest::SHA256.hexdigest(source))

    Dir.mktmpdir("defect-regression-rspec-") do |directory|
      spec_path, persistent = D.write_generated_rspec(ROOT, pair.fetch("id"), source, directory)
      assert_equal true, persistent
      assert File.file?(spec_path)
      buggy = D.run_rspec!(root: ROOT, spec_path: spec_path, mode: "buggy", timeout: 60, runner: nil)
      assert_equal "expected_failure", buggy.fetch("classification"), buggy.inspect
      assert_equal 1, buggy.fetch("examples")
      assert_equal 1, buggy.fetch("failures")
      assert_equal 0, buggy.fetch("errors")
      assert_operator buggy.fetch("exit_status"), :>, 0

      fixed = D.run_rspec!(root: ROOT, spec_path: spec_path, mode: "fixed", timeout: 60, runner: nil)
      assert_equal "passed", fixed.fetch("classification"), fixed.inspect
      assert_equal 1, fixed.fetch("examples")
      assert_equal 0, fixed.fetch("failures")
      assert_equal 0, fixed.fetch("errors")
      assert_equal 0, fixed.fetch("exit_status")
      wrong = Marshal.load(Marshal.dump(pair))
      wrong.fetch("target_property")["failure_signature"] = "unrelated"
      File.binwrite(spec_path, D.generate_rspec(wrong, actions))
      other = D.run_rspec!(root: ROOT, spec_path: spec_path, mode: "buggy", timeout: 60, runner: nil)
      assert_equal 1, other.fetch("exit_status")
      assert_equal "unexpected", other.fetch("classification")
    end
  end

  def test_pending_or_unrelated_failure_is_not_a_regression_result
    Dir.mktmpdir do |dir|
      path = File.join(dir, "pending_spec.rb")
      File.write(path, 'RSpec.describe("pending") { it("does nothing") { skip "no replay" } }')
      result = D.run_rspec!(root: ROOT, spec_path: path, mode: "fixed", timeout: 60, runner: nil)
      assert_equal "unexpected", result.fetch("classification")
      assert_equal 1, result.fetch("pending")
    end
  end

  def test_text_and_unrelated_errors_do_not_count_as_the_bug
    text = "1 example, 1 failure\nexpected: \"safe\"\n got: \"violation\""
    runner = ->(*) { [text, "", FakeStatus.new(1)] }
    result = D.run_rspec!(root: ROOT, spec_path: "spec.rb", mode: "buggy", timeout: 5, runner: runner)
    assert_equal "unexpected", result.fetch("classification")
    row = { "status" => "failed", "file_path" => "spec.rb",
            "exception" => { "class" => "RuntimeError", "message" => text } }
    summary = { "example_count" => 1, "failure_count" => 1, "pending_count" => 0,
                "errors_outside_of_examples_count" => 0 }
    runner = ->(*) { [JSON.generate("summary" => summary, "examples" => [row]), "", FakeStatus.new(1)] }
    result = D.run_rspec!(root: ROOT, spec_path: "spec.rb", mode: "buggy", timeout: 5, runner: runner)
    assert_equal "unexpected", result.fetch("classification")
    row.merge!("status" => "passed", "file_path" => "another_spec.rb", "exception" => nil)
    summary["failure_count"] = 0
    runner = ->(*) { [JSON.generate("summary" => summary, "examples" => [row]), "", FakeStatus.new(0)] }
    result = D.run_rspec!(root: ROOT, spec_path: "spec.rb", mode: "fixed", timeout: 5, runner: runner)
    assert_equal "unexpected", result.fetch("classification")
  end

  def test_run_rspec_classifies_timeout_and_unexpected_output
    runner = lambda do |_command, _root, _timeout, _env|
      raise Timeout::Error, "simulated rspec timeout"
    end
    assert_raises(D::InvalidCatalog) do
      D.run_rspec!(root: ROOT, spec_path: "spec.rb", mode: "buggy", timeout: 5, runner: runner)
    end

    bad = lambda do |_command, _root, _timeout, _env|
      ["load error", "boom", FakeStatus.new(1)]
    end
    result = D.run_rspec!(root: ROOT, spec_path: "spec.rb", mode: "buggy", timeout: 5, runner: bad)
    assert_equal "unexpected", result.fetch("classification")
  end

  def test_cli_help_verify_unknown_and_invalid_exit_codes
    help_out, help_err, help_status = Open3.capture3(RbConfig.ruby, TOOL, "--help", chdir: ROOT)
    assert_equal 0, help_status.exitstatus
    assert_includes help_out, "ruby tools/defect_regression.rb verify"
    assert_includes help_out, "--execute"
    assert_empty help_err

    out, err, status = Open3.capture3(RbConfig.ruby, TOOL, "verify", "--root", ROOT, chdir: ROOT)
    assert_equal 0, status.exitstatus, err
    report = JSON.parse(out)
    assert_equal "validated", report.fetch("status")
    assert_equal 7, report.dig("counts", "pairs")
    assert_equal 6, report.dig("counts", "critical_defect_classes")

    _out, _err, unknown_status = Open3.capture3(RbConfig.ruby, TOOL, "bogus", chdir: ROOT)
    assert_equal 2, unknown_status.exitstatus

    _out, _err, bad_option_status = Open3.capture3(
      RbConfig.ruby, TOOL, "verify", "--root", ROOT, "--seed", "not-an-int", chdir: ROOT
    )
    assert_equal 2, bad_option_status.exitstatus

    invalid_out, invalid_err, invalid_status = Open3.capture3(
      RbConfig.ruby, TOOL, "verify", "--root", ROOT, "--timeout", "0", chdir: ROOT
    )
    assert_equal 1, invalid_status.exitstatus
    assert_equal "invalid", JSON.parse(invalid_out).fetch("status")
    refute_empty invalid_err

    Dir.mktmpdir("defect-regression-cli-") do |directory|
      invalid = File.join(directory, "catalog.json")
      File.write(invalid, JSON.generate("schema_version" => 2,
                                        "kind" => "rails_formal_defect_regression_catalog"))
      invalid_catalog_out, invalid_catalog_err, invalid_catalog_status = Open3.capture3(
        RbConfig.ruby, TOOL, "verify", "--root", ROOT, "--catalog", invalid, chdir: ROOT
      )
      assert_equal 1, invalid_catalog_status.exitstatus
      assert_equal "invalid", JSON.parse(invalid_catalog_out).fetch("status")
      refute_empty invalid_catalog_err
    end
  end
end
