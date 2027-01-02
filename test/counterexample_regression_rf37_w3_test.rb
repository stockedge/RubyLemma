# frozen_string_literal: true

require "digest"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/counterexample_regression"

# Issue #37 RF37.W3 saved counterexample records, independent RSpec replay,
# Issue #199/#84/#95 evidence bindings, and fail-closed negative checks.
class CounterexampleRegressionRF37W3Test < Minitest::Test
  C = RailsFormal::CounterexampleRegression
  ROOT = File.expand_path("..", __dir__)
  CATALOG_PATH = File.join(ROOT, C::DEFAULT_CATALOG)
  TOOL = File.join(ROOT, "tools/counterexample_regression.rb")
  CATALOG = JSON.parse(File.read(CATALOG_PATH, encoding: "utf-8"))

  def duplicate_catalog
    JSON.parse(JSON.generate(CATALOG))
  end

  def assert_invalid(document, pattern = nil)
    error = assert_raises(C::InvalidCatalog) { C.verify(root: ROOT, document: document) }
    assert_match(pattern, error.message) if pattern
    error
  end

  def record_for(id)
    CATALOG.fetch("regressions").find { |row| row.fetch("id") == id } ||
      raise("unknown test record #{id}")
  end

  def minitest_output(runs:, assertions:, failures: 0, errors: 0, skips: 0)
    "#{runs} runs, #{assertions} assertions, #{failures} failures, #{errors} errors, #{skips} skips\n"
  end

  def fake_replay_payload(record, mode)
    expected = record.dig("expected_actual", mode)
    state = expected.fetch("state")
    JSON.generate(
      "schema_version" => 1,
      "kind" => "rf37_w3_db_replay_observation",
      "record_id" => record.fetch("id"),
      "scenario" => record.fetch("scenario"),
      "mode" => mode,
      "seed" => record.fetch("seed"),
      "actions_sha256" => record.fetch("actions_sha256"),
      "expected_property_sha256" => record.fetch("property_sha256"),
      "status" => expected.fetch("status"),
      "violation_signature" => expected["violation_signature"],
      "state" => state,
      "state_sha256" => Digest::SHA256.hexdigest(JSON.generate(state)),
      "runtime" => {
        "ruby_version" => "3.4.13", "ruby_platform" => "x64-mingw-ucrt",
        "rails_version" => "8.0.5.2", "activerecord_version" => "8.0.5.2",
        "sqlite3_gem_version" => "2.6.0", "database" => "sqlite3:memory:"
      }
    )
  end

  def fake_rspec_payload(id, summary_overrides: {}, examples: nil)
    prefix = "RF37.W3 independent counterexample regressions #{id} (#{record_for(id).fetch("scenario")})"
    examples ||= [
      {
        "description" => "#{id} buggy replay reproduces the recorded violation and database state",
        "full_description" => "#{prefix} #{id} buggy replay reproduces the recorded violation and database state",
        "status" => "passed"
      },
      {
        "description" => "#{id} fixed replay prevents the violation and matches the independent database state",
        "full_description" => "#{prefix} #{id} fixed replay prevents the violation and matches the independent database state",
        "status" => "passed"
      }
    ]
    summary = {
      "example_count" => 2, "failure_count" => 0, "pending_count" => 0,
      "errors_outside_of_examples_count" => 0
    }.merge(summary_overrides)
    JSON.generate("version" => "3.13.7", "examples" => examples, "summary" => summary)
  end

  def default_command_response(command)
    joined = command.join(" ")
    if joined.include?("test/counterexample_shrinking_rf37_w1_test.rb")
      { "stdout" => minitest_output(runs: 4, assertions: 63), "stderr" => "", "exit_code" => 0, "timed_out" => false }
    elsif joined.include?("test/counterexample_verification_rf37_w2_test.rb")
      { "stdout" => minitest_output(runs: 6, assertions: 180), "stderr" => "", "exit_code" => 0, "timed_out" => false }
    elsif command.include?("test/fixtures/rf37_w3/replay_cli.rb")
      id = command[command.index("--id") + 1]
      mode = command[command.index("--mode") + 1]
      { "stdout" => fake_replay_payload(record_for(id), mode), "stderr" => "", "exit_code" => 0, "timed_out" => false }
    elsif command.include?("test/fixtures/rf37_w3/spec/regression_spec.rb")
      id = command[command.index("--example") + 1]
      { "stdout" => fake_rspec_payload(id), "stderr" => "", "exit_code" => 0, "timed_out" => false }
    else
      raise "unexpected fake command #{command.inspect}"
    end
  end

  def runner_with(override = nil)
    lambda do |command, _env, _root, _timeout|
      response = default_command_response(command)
      override ? override.call(command, response) : response
    end
  end

  def test_catalog_validates_seed_actions_initial_db_expected_actual_and_commands
    report = C.verify(root: ROOT)
    assert_equal "validated", report.fetch("status"), report.fetch("reason")
    refute_equal "verified", report.fetch("status")
    assert_equal 37, report.fetch("issue_id")
    assert_equal 199, report.fetch("source_issue")
    assert_equal "RF.37.C1", report.fetch("criterion_id")
    assert_equal "RF37.W3", report.fetch("task_id")
    %w[#37 #199 #84 #95 #38 #47].each { |issue| assert_includes report.fetch("related_issues"), issue }
    assert_equal ["not_run"], report.fetch("commands").map { |row| row["status"] }.uniq
    assert report.fetch("commands").all? { |row| row["status"] == "not_run" && row["exit_code"].nil? }
    assert_equal 0, report.dig("test_counts", "total_runs")
    assert_empty report.fetch("native_observations")
    assert_equal false, report.dig("claims", "native_replay_executed")
    assert_equal false, report.dig("claims", "proof_of_all_states")
    assert_equal false, report.dig("claims", "issue_close_eligible")

    %w[RF37.W1 RF37.W2 RF37.W3 #199 #84 #95].each do |key|
      assert report.fetch("bindings").key?(key), "missing binding #{key}"
    end
    input_paths = report.fetch("input_artifact_hashes").map { |row| row.fetch("path") }
    %w[
      rails_formal/defects/rf37_w3_regressions.json
      rails_formal/schemas/counterexample-regression.schema.json
      test/fixtures/rf37_w3/neutral_db_app.rb
      test/fixtures/rf37_w3/spec/regression_spec.rb
      test/fixtures/rf37_w3/rspec.options
      test/fixtures/rf37_w3/replay_cli.rb
      test/fixtures/rf37_w2/expected.json
    ].each { |path| assert_includes input_paths, path }

    report.fetch("input_artifact_hashes").each do |row|
      assert_match(/\A[0-9a-f]{64}\z/, row.fetch("sha256"))
      absolute = File.join(ROOT, row.fetch("path"))
      next unless File.file?(absolute)

      assert_equal Digest::SHA256.file(absolute).hexdigest, row.fetch("sha256"), row.fetch("path")
    end

    CATALOG.fetch("regressions").each do |record|
      assert_kind_of Integer, record.fetch("seed")
      refute_empty record.fetch("actions")
      refute_empty record.fetch("values")
      refute_empty record.fetch("domain")
      assert_equal Digest::SHA256.hexdigest(JSON.generate(record.fetch("actions"))), record.fetch("actions_sha256")
      assert_equal Digest::SHA256.hexdigest(record.fetch("property_text")), record.fetch("property_sha256")
      assert_equal "violation", record.dig("expected_actual", "buggy", "status")
      assert_equal "safe", record.dig("expected_actual", "fixed", "status")
      refute_empty record.dig("expected_actual", "buggy", "state", "database", "accounts")
      refute_empty record.dig("expected_actual", "fixed", "state", "database", "accounts")
      refute_empty record.dig("initial_database", "employees")
      execution = record.fetch("execution")
      assert_includes execution.fetch("rspec_command"), "-O"
      assert_includes execution.fetch("rspec_command"), C::RSPEC_OPTIONS_PATH
      assert_includes execution.fetch("rspec_command"), "--out"
      assert_includes execution.fetch("rspec_command"), C::RSPEC_OUTPUT_PLACEHOLDER
      %w[buggy fixed].each { |mode| refute_empty execution.dig("replay_commands", mode) }
    end
  end

  def test_catalog_tampering_missing_seed_empty_domain_hashes_and_wrong_expectations_are_rejected
    document = duplicate_catalog
    document.fetch("regressions").first.delete("seed")
    assert_invalid(document, /seed/)

    document = duplicate_catalog
    document.fetch("regressions").first["actions"] = []
    assert_invalid(document, /actions/)

    document = duplicate_catalog
    document.fetch("regressions").first["domain"] = {}
    assert_invalid(document, /domain/)

    document = duplicate_catalog
    document.fetch("regressions").first["values"]["total"] = 99
    assert_invalid(document, /domain|outside/)

    document = duplicate_catalog
    document.fetch("regressions").first["property_sha256"] = "0" * 64
    assert_invalid(document, /property_sha256/)

    document = duplicate_catalog
    document.fetch("regressions").first["actions_sha256"] = "1" * 64
    assert_invalid(document, /actions_sha256/)

    document = duplicate_catalog
    document.fetch("fixture_files").first["sha256"] = "2" * 64
    assert_invalid(document, /digest changed/)

    document = duplicate_catalog
    document.dig("regressions", 0, "expected_actual", "buggy", "state")["used"] = 99
    assert_invalid(document, /independent RF37.W2|expected state/)

    document = duplicate_catalog
    document.dig("regressions", 0, "expected_actual", "fixed")["status"] = "violation"
    assert_invalid(document, /fixed expected_actual/)

    document = duplicate_catalog
    document.dig("regressions", 0, "expected_actual", "fixed")["violation_signature"] = "other"
    assert_invalid(document, /fixed expected_actual/)

    document = duplicate_catalog
    document.fetch("related_issues").delete("#84")
    assert_invalid(document, /related_issues/)

    document = duplicate_catalog
    command = document.dig("regressions", 0, "execution", "rspec_command")
    command.delete_at(command.index("-O"))
    assert_invalid(document, /isolate root .rspec/)

    document = duplicate_catalog
    command = document.dig("regressions", 0, "execution", "rspec_command")
    command[command.index("--out") + 1] = "fixed.json"
    assert_invalid(document, /REPORT_JSON|out/)

    document = duplicate_catalog
    document.fetch("regressions").first["priority_feature_id"] = "RF-FEAT-999"
    assert_invalid(document, /priority feature|linkage/)

    document = duplicate_catalog
    document.dig("regressions", 0, "initial_database", "accounts", 0)["total"] = 99
    assert_invalid(document, /account total/)

    document = duplicate_catalog
    document.dig("regressions", 0, "execution", "rspec_command")[1] = "C:/absolute/ruby.exe"
    assert_invalid(document, /absolute|start with ruby/)
  end

  def test_rejects_partial_or_conflicting_minitest_receipts
    success = minitest_output(runs: 4, assertions: 63)
    [success + minitest_output(runs: 4, assertions: 63, failures: 1),
     success * 2, minitest_output(runs: 4, assertions: 0), minitest_output(runs: 3, assertions: 63)].each do |log|
      runner = runner_with(lambda do |command, response|
        command.include?("test/counterexample_shrinking_rf37_w1_test.rb") ? response.merge("stdout" => log) : response
      end)
      error = assert_raises(C::InvalidCatalog) { C.verify(root: ROOT, execute: true, command_runner: runner) }
      assert_match(/RF37.W1 regression/, error.message)
    end
  end

  def test_rejects_missing_or_misattributed_rspec_examples
    id = CATALOG.fetch("regressions").first.fetch("id")
    payload = JSON.parse(fake_rspec_payload(id))
    examples = payload.fetch("examples")
    combined = examples.first.merge("full_description" => "#{id} buggy fixed")
    [[combined], [combined, combined], examples + [examples.last],
     examples.map { |row| row.merge("full_description" => row.fetch("full_description").sub(id, "#{id}9")) }].each do |rows|
      assert_raises(C::InvalidCatalog) { C.validate_rspec_payload!(payload.merge("examples" => rows), id, record_for(id).fetch("scenario")) }
    end
    summary = payload.fetch("summary")
    [summary.except("failure_count"), summary.merge("pending_count" => "unknown"),
     summary.merge("example_count" => 2.1)].each do |counts|
      assert_raises(C::InvalidCatalog) { C.validate_rspec_payload!(payload.merge("summary" => counts), id, record_for(id).fetch("scenario")) }
    end
    assert_equal 2, C.validate_rspec_payload!(payload.merge("examples" => examples.reverse), id, record_for(id).fetch("scenario")).fetch("examples")
  end

  def test_rejects_duplicate_keys_in_replay_and_rspec_output
    assert_raises(C::InvalidCatalog) do
      C.parse_json_output('{"summary":{"failure_count":1,"failure_count":0}}', "RSpec")
    end
    assert_raises(C::InvalidCatalog) do
      C.parse_json_output('{"state":{"used":1,"used":0}}', "DB replay")
    end
  end

  def test_injected_runner_rejects_zero_runs_skips_timeouts_and_fake_exit_zero
    error = assert_raises(C::InvalidCatalog) do
      C.verify(root: ROOT, execute: true, command_runner: runner_with(lambda { |command, response|
        command.join(" ").include?("counterexample_shrinking_rf37_w1_test.rb") ?
          response.merge("stdout" => minitest_output(runs: 0, assertions: 0)) : response
      }))
    end
    assert_match(/did not pass|counts are not a clean nonzero run/, error.message)

    error = assert_raises(C::InvalidCatalog) do
      C.verify(root: ROOT, execute: true, command_runner: runner_with(lambda { |command, response|
        command.join(" ").include?("counterexample_verification_rf37_w2_test.rb") ?
          response.merge("timed_out" => true, "exit_code" => nil) : response
      }))
    end
    assert_match(/did not pass|timed out/, error.message)

    error = assert_raises(C::InvalidCatalog) do
      C.verify(root: ROOT, execute: true, command_runner: runner_with(lambda { |command, response|
        if command.join(" ").include?("regression_spec.rb")
          response.merge("stdout" => fake_rspec_payload(command[command.index("--example") + 1],
                                                         summary_overrides: { "example_count" => 0 }))
        else
          response
        end
      }))
    end
    assert_match(/RSpec counts are not a clean 2-example run/, error.message)

    error = assert_raises(C::InvalidCatalog) do
      C.verify(root: ROOT, execute: true, command_runner: runner_with(lambda { |command, response|
        if command.join(" ").include?("regression_spec.rb")
          id = command[command.index("--example") + 1]
          examples = [
            { "full_description" => "#{id} buggy replay", "status" => "passed" },
            { "full_description" => "#{id} fixed replay", "status" => "failed" }
          ]
          response.merge("stdout" => fake_rspec_payload(id, summary_overrides: { "failure_count" => 1 }, examples: examples))
        else
          response
        end
      }))
    end
    assert_match(/RSpec counts|non-passing examples/, error.message)

    error = assert_raises(C::InvalidCatalog) do
      C.verify(root: ROOT, execute: true, command_runner: runner_with(lambda { |command, response|
        if command.join(" ").include?("regression_spec.rb")
          id = command[command.index("--example") + 1]
          response.merge("stdout" => fake_rspec_payload(id, summary_overrides: { "pending_count" => 1 }))
        else
          response
        end
      }))
    end
    assert_match(/RSpec counts are not a clean 2-example run/, error.message)

    error = assert_raises(C::InvalidCatalog) do
      C.verify(root: ROOT, execute: true, command_runner: runner_with(lambda { |command, response|
        if command.join(" ").include?("regression_spec.rb")
          id = command[command.index("--example") + 1]
          examples = [
            { "full_description" => "#{id} buggy replay", "status" => "passed" },
            { "full_description" => "#{id} buggy replay again", "status" => "passed" }
          ]
          response.merge("stdout" => fake_rspec_payload(id, examples: examples))
        else
          response
        end
      }))
    end
    assert_match(/did not execute the saved buggy\/fixed examples/, error.message)

    error = assert_raises(C::InvalidCatalog) do
      C.verify(root: ROOT, execute: true, command_runner: runner_with(lambda { |command, response|
        if command.join(" ").include?("replay_cli.rb") && command.include?("--mode") && command[command.index("--mode") + 1] == "buggy"
          payload = JSON.parse(response.fetch("stdout"))
          payload["status"] = "safe"
          payload["violation_signature"] = nil
          response.merge("stdout" => JSON.generate(payload))
        else
          response
        end
      }))
    end
    assert_match(/status\/signature differs/, error.message)

    error = assert_raises(C::InvalidCatalog) do
      C.verify(root: ROOT, execute: true, command_runner: runner_with(lambda { |command, response|
        if command.join(" ").include?("replay_cli.rb") && command.include?("--mode") && command[command.index("--mode") + 1] == "fixed"
          payload = JSON.parse(response.fetch("stdout"))
          payload.fetch("state").fetch("database").fetch("accounts").first["used"] = 99
          payload["state_sha256"] = Digest::SHA256.hexdigest(JSON.generate(payload.fetch("state")))
          response.merge("stdout" => JSON.generate(payload))
        else
          response
        end
      }))
    end
    assert_match(/actual database state differs/, error.message)

    error = assert_raises(C::InvalidCatalog) do
      C.verify(root: ROOT, execute: true, command_runner: runner_with(lambda { |command, response|
        if command.join(" ").include?("regression_spec.rb")
          response.merge("stdout" => "not json", "exit_code" => 0)
        else
          response
        end
      }))
    end
    assert_match(/not valid JSON/, error.message)

    error = assert_raises(C::InvalidCatalog) do
      C.verify(root: ROOT, execute: true, command_runner: runner_with(lambda { |command, response|
        command.join(" ").include?("regression_spec.rb") ? response.merge("timed_out" => true, "exit_code" => nil) : response
      }))
    end
    assert_match(/RSpec replay timed out/, error.message)
  end

  def test_tampered_expected_actual_is_rejected_by_real_independent_rspec
    Dir.mktmpdir("rf37-w3-wrong-expected-") do |directory|
      tampered = duplicate_catalog
      tampered.dig("regressions", 0, "expected_actual", "fixed", "state")["used"] = 99
      tampered_path = File.join(directory, "tampered_catalog.json")
      File.write(tampered_path, JSON.generate(tampered))

      record = record_for("RF37-W3-0001")
      env = record.fetch("execution").fetch("environment").merge("RF37_W3_CATALOG" => tampered_path)
      result = C.execute_rspec_command(
        record.fetch("execution").fetch("rspec_command"),
        root: ROOT, env: env, timeout_seconds: 60, command_runner: nil,
        rails_ruby: RailsRubyBin.resolve(ROOT), id: "negative-rspec"
      )
      refute_equal 0, result.fetch("exit_code"), "tampered expectation must fail independent RSpec"
      payload = JSON.parse(result.fetch("stdout"))
      assert_operator payload.dig("summary", "failure_count"), :>=, 1
      failed = payload.fetch("examples").select { |example| example["status"] == "failed" }
      assert failed.any? { |example| example.fetch("full_description").include?("fixed") }
    end
  end

  def test_cli_verify_execute_positive_runtime_report_and_help_errors
    help_out, help_err, help_status = Open3.capture3(RbConfig.ruby, TOOL, "--help", chdir: ROOT)
    assert_equal 0, help_status.exitstatus
    assert_includes help_out, "RF37.W3"
    assert_includes help_out, "RF.37.C1"
    assert_includes help_out, "--execute"
    assert_includes help_out, "Exit codes"
    assert_empty help_err

    no_args_out, no_args_err, no_args_status = Open3.capture3(RbConfig.ruby, TOOL, chdir: ROOT)
    assert_equal 2, no_args_status.exitstatus
    assert_includes no_args_err, "Usage"
    assert_empty no_args_out

    _out, err, status = Open3.capture3(RbConfig.ruby, TOOL, "bogus", chdir: ROOT)
    assert_equal 2, status.exitstatus
    assert_includes err, "unknown command"

    _out, err, status = Open3.capture3(RbConfig.ruby, TOOL, "verify", "--timeout", "0", chdir: ROOT)
    assert_equal 2, status.exitstatus
    assert_includes err, "positive integer"

    Dir.mktmpdir("rf37-w3-cli-") do |directory|
      report_path = File.join(directory, "report.json")
      stdout, stderr, status = Open3.capture3(
        RbConfig.ruby, TOOL, "verify", "--root", ROOT, "--output", report_path,
        chdir: ROOT
      )
      assert_equal 0, status.exitstatus, stderr
      report = JSON.parse(stdout)
      assert_equal report, JSON.parse(File.read(report_path, encoding: "utf-8"))
      assert_equal "validated", report.fetch("status")
      assert_equal false, report.dig("claims", "native_replay_executed")

      missing = File.join(directory, "missing.json")
      invalid_out, invalid_err, invalid_status = Open3.capture3(
        RbConfig.ruby, TOOL, "verify", "--root", ROOT, "--catalog", missing, chdir: ROOT
      )
      assert_equal 1, invalid_status.exitstatus
      assert_equal "invalid", JSON.parse(invalid_out).fetch("status")
      refute_empty invalid_err

      bad_catalog = File.join(directory, "bad-catalog.json")
      File.write(bad_catalog, JSON.generate(duplicate_catalog.merge("related_issues" => ["#37"])))
      bad_out, bad_err, bad_status = Open3.capture3(
        RbConfig.ruby, TOOL, "verify", "--root", ROOT, "--catalog", bad_catalog, chdir: ROOT
      )
      assert_equal 1, bad_status.exitstatus
      assert_equal "invalid", JSON.parse(bad_out).fetch("status")
      assert_includes bad_err, "related_issues"

      execute_report = File.join(directory, "execute-report.json")
      exec_out, exec_err, exec_status = Open3.capture3(
        RbConfig.ruby, TOOL, "verify", "--root", ROOT, "--execute", "--timeout", "120",
        "--output", execute_report, chdir: ROOT
      )
      assert_equal 0, exec_status.exitstatus, "#{exec_out[0, 2000]}\n#{exec_err}"
      verified = JSON.parse(File.read(execute_report, encoding: "utf-8"))
      assert_equal verified, JSON.parse(exec_out)
      assert_equal "verified", verified.fetch("status")
      assert_equal 37, verified.fetch("issue_id")
      assert_equal 199, verified.fetch("source_issue")
      assert_equal "RF.37.C1", verified.fetch("criterion_id")
      assert_equal "RF37.W3", verified.fetch("task_id")
      assert_equal "ruby", verified.fetch("language")
      assert_equal "rails_focus_neutral_fixture", verified.fetch("profile")
      assert_match(/\A[0-9a-f]{40}\z/, verified.fetch("commit"))

      commands = verified.fetch("commands")
      assert_equal 11, commands.length
      assert commands.all? { |row| row["status"] == "passed" && row["exit_code"] == 0 && row["timed_out"] == false }
      assert commands.all? { |row| row["stdout_sha256"].to_s.match?(/\A[0-9a-f]{64}\z/) }
      assert_equal 11, verified.dig("test_counts", "executed_commands")
      assert_equal 0, verified.dig("test_counts", "skipped_commands")
      assert_equal 10, verified.dig("test_counts", "minitest_runs")
      assert_equal 6, verified.dig("test_counts", "rspec_examples")
      assert_equal 16, verified.dig("test_counts", "total_runs")
      assert_equal 0, verified.dig("test_counts", "total_failures")
      assert_equal 0, verified.dig("test_counts", "total_skips")
      assert_equal 22, verified.fetch("output_artifact_hashes").length
      assert verified.fetch("output_artifact_hashes").all? { |row| row["sha256"].match?(/\A[0-9a-f]{64}\z/) }

      observations = verified.fetch("native_observations")
      assert_equal 6, observations.length
      assert observations.all? { |row| row["expected_match"] == true && row.dig("runtime", "database") == "sqlite3:memory:" }
      assert_equal %w[buggy fixed].sort, observations.map { |row| row["mode"] }.uniq.sort
      assert_equal "3.4.13", verified.dig("tool_versions", "ruby_version")
      assert_equal "8.0.5.2", verified.dig("tool_versions", "activerecord_version")
      assert_equal "2.6.0", verified.dig("tool_versions", "sqlite3_gem_version")

      counterexamples = verified.fetch("counterexamples")
      assert_equal 3, counterexamples.length
      assert_equal %w[RF37-W3-0001 RF37-W3-0002 RF37-W3-0003], counterexamples.map { |row| row["id"] }.sort
      counterexamples.each do |row|
        assert_equal 37, row.fetch("seed")
        refute_empty row.fetch("actions")
        refute_empty row.fetch("domain")
        refute_empty row.fetch("initial_database").fetch("accounts")
        assert_equal "violation", row.dig("observed", "buggy", "status")
        assert_equal "safe", row.dig("observed", "fixed", "status")
        assert_equal 2, row.dig("rspec", "examples")
        assert_equal 0, row.dig("rspec", "failures")
      end

      assert_equal "not_proved", verified.dig("proof", "status")
      assert_equal "not_proved", verified.dig("proof_name_and_type", "status")
      assert_empty verified.fetch("axioms")
      refute_empty verified.fetch("assumptions")
      refute_empty verified.fetch("TCB")
      assert verified.fetch("unmet").any? { |item| item.include?("Lean kernel proof") }
      assert_equal false, verified.dig("claims", "proof_of_all_states")
      assert_equal false, verified.dig("claims", "exhaustive_state_space")
      assert_equal true, verified.dig("claims", "native_replay_executed")
      assert_equal true, verified.dig("claims", "independent_rspec_executed")
      assert_equal false, verified.dig("claims", "issue_close_eligible")
      assert_includes verified.dig("bindings", "#84", "binding_status"), "not_close_eligible"
      assert_equal "neutral_fixture_only_no_customer_or_proprietary_data", verified.dig("bindings", "#95", "privacy")
    end
  end
end
