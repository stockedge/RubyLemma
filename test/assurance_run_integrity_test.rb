# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "rbconfig"
require_relative "../tools/assurance_run"

class AssuranceRunIntegrityTest < Minitest::Test
  def test_tool_probe_rejects_unrecognized_names_before_running_commands
    assert_equal({}, AssuranceRunCLI.probe_versions([], Dir.pwd))
    assert_raises(RuntimeError) { AssuranceRunCLI.probe_versions(["arbitrary"], Dir.pwd) }
  end

  A = RailsFormal::Assurance
  PASS = "1 runs, 2 assertions, 0 failures, 0 errors, 0 skips\n"

  def test_import_requires_the_complete_differential_run
    line = "ALL RUBY -> LEAN IMPORT CHECKS PASSED (5038 assertions; the original Ruby and the generated Lean agreed on 4793 vectors, seed=20261130).\n"
    record = { "input" => "test/import_ruby_test.rb", "result" => "passed", "exit_code" => 0, "stdout_tail" => line }
    assert_equal ["passed", 5038, 4793, 20261130], A.structured_result(record).values_at("status", "assertions", "vectors", "seed")
    [line * 2, PASS, PASS + line, line.sub("5038", "0"), line.sub("4793", "4792"),
     line.sub("20261130", "1"), line + "extra"].each do |output|
      assert_equal "failed", A.structured_result(record.merge("stdout_tail" => output))["status"]
    end
    [{ "input" => "test/other_test.rb" }, { "exit_code" => 1 }, { "exit_code" => nil },
     { "stderr_tail" => "1 skip" }, { "stdout_tail" => "", "stderr_tail" => line }].each do |change|
      assert_equal "failed", A.structured_result(record.merge(change))["status"]
    end
  end

  def test_summary_cannot_contradict_output_or_claim_zero_tests
    record = { "result" => "passed", "exit_code" => 0, "stdout_tail" => PASS }
    declared = A.structured_result(record)
    assert_equal "passed", declared.fetch("status")
    [nil, "0", "invalid", 0.0, 1].each do |code|
      assert_equal "failed", A.structured_result(record.merge("exit_code" => code))["status"]
    end
    [PASS.sub("1 runs", "0 runs"), PASS.sub("2 assertions", "0 assertions"),
     PASS + PASS, PASS + "You have skipped tests\n", PASS.sub("0 errors", "1 errors")].each do |text|
      changed = record.merge("stdout_tail" => text)
      assert_equal "failed", A.structured_result(changed)["status"]
      assert_equal "failed", A.structured_result(changed.merge("structured_result" => declared))["status"]
    end
    [nil, declared.merge("errors" => "0"), declared.merge("runs" => 2), declared.except("skips")].each do |claim|
      assert_equal "failed", A.structured_result(record.merge("structured_result" => claim))["status"]
    end
  end

  def test_early_successful_exit_is_not_a_test_result
    run_fixture("exit 0", {}, "empty_test.rb") do |record, status, _|
      refute status.success?
      assert_equal 0, record["exit_code"]
      assert_equal "failed", record["result"]
      assert_equal "missing_test_summary", record.dig("structured_result", "source")
      forged = record.except("structured_result").merge("result" => "passed")
      assert_equal "failed", A.structured_result(forged)["status"]
      assert_equal "passed", A.structured_result(forged.merge("stdout_tail" => PASS))["status"]
    end
  end

  def run_fixture(program, env = {}, input = "check.rb")
    Dir.mktmpdir("assurance-run") do |dir|
      File.write(File.join(dir, input), program)
      [%w[init -q], ["add", input],
       %w[-c user.name=Fixture -c user.email=fixture@example.invalid commit -qm baseline]].each do |args|
        assert system("git", "-C", dir, *args)
      end
      path = File.join(dir, "output.json")
      out, err, status = Open3.capture3(env, RbConfig.ruby, File.expand_path("../tools/assurance_run.rb", __dir__),
        "--root", dir, "--input", input, "--output", path, "--", RbConfig.ruby, input)
      assert File.file?(path), "runner failed to emit evidence"
      yield JSON.parse(File.read(path)), status, out + err
    end
  end

  def test_dsn_is_removed_before_truncation_and_does_not_enter_metadata
    password = "fixture-pass-541"
    dsn = "postgresql:" + "//fixture:#{password}@localhost/example"
    run_fixture(<<~RUBY, "RAILS_FORMAL_POSTGRES_DSN" => dsn) do |record, status, output|
      puts ENV.fetch("RAILS_FORMAL_POSTGRES_DSN")
      print "a" * 1970
      warn ENV.fetch("RAILS_FORMAL_POSTGRES_DSN")
    RUBY
      assert status.success?
      assert_equal true, record["inputs_unchanged"]
      refute record["environment"].key?("RAILS_FORMAL_POSTGRES_DSN")
      refute_includes JSON.generate(record) + output, password
      assert_includes record["stderr_tail"], "[REDACTED]"
    end
  end

  def test_input_replaced_during_successful_process_invalidates_evidence
    run_fixture('File.write(__FILE__, "# changed")') do |record, status, _|
      refute status.success?
      assert_equal 0, record["exit_code"]
      assert_equal false, record["inputs_unchanged"]
      assert_equal "failed", record["result"]
      assert record["dirty_worktree"]
    end
  end
end
