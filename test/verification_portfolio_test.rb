# frozen_string_literal: true

require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "tmpdir"
require_relative "../lib/rails_formal/verification_portfolio"
require_relative "support/test_deadline"

class VerificationPortfolioTest < Minitest::Test
  include TestDeadline

  def test_external_test_deadline_factor_is_opt_in_bounded_and_integer
    original = ENV[TestDeadline::ENV_KEY]
    ENV[TestDeadline::ENV_KEY] = "3"
    assert_equal 30, deadline_for_test(10)
    %w[0 11 1.5 invalid].each do |invalid|
      ENV[TestDeadline::ENV_KEY] = invalid
      assert_raises(ArgumentError) { deadline_for_test(10) }
    end
  ensure
    original.nil? ? ENV.delete(TestDeadline::ENV_KEY) : ENV[TestDeadline::ENV_KEY] = original
  end

  def test_quint_initial_count_requires_successful_complete_enumeration
    output = "Finished computing initial states: 1 distinct state generated\nNo error has been found\n" \
             "17 states generated, 4 distinct states found, 0 states left on queue\n"
    options = { exit_status: 0, timed_out: false, signal: nil }
    portfolio = RailsFormal::VerificationPortfolio
    assert_equal 1, portfolio.quint_initial_count(output, **options)
    assert_equal 0, portfolio.quint_initial_count("No initial states found", **options)
    [{ exit_status: nil }, { exit_status: 1 }, { timed_out: true }, { signal: 9 }].each do |change|
      assert_nil portfolio.quint_initial_count(output, **options.merge(change))
    end
    ["Port 8822 in use", output.lines.first, output * 2, output + "No initial states found"].each do |bad|
      assert_nil portfolio.quint_initial_count(bad, **options)
    end
  end

  P = RailsFormal::VerificationPortfolio
  ROOT = File.expand_path("..", __dir__)

  def find_executable(name)
    candidates = [ENV["LEAN_BIN"]].compact
    names = Gem.win_platform? ? ["#{name}.exe", name] : [name]
    names.each do |candidate_name|
      ENV.fetch("PATH", "").split(File::PATH_SEPARATOR).each do |directory|
        candidate = File.join(directory, candidate_name)
        return candidate if File.file?(candidate) && File.executable?(candidate)
      end
    end
    candidates.find { |path| File.file?(path) }
  end

  def test_risk_plan_rejects_fake_trivial_evidence_and_requires_typed_independent_methods
    # 33.R3: The legacy fake-evidence fixture (ISSUE_RESOLUTION_GOAL.md + command: "true")
    # MUST be rejected as unverified rather than counted as passed.
    fake_evidence = lambda do |*methods|
      methods.to_h do |method|
        [method, { "path" => "ISSUE_RESOLUTION_GOAL.md", "command" => "true", "result" => "passed" }]
      end
    end
    registry = {
      "properties" => [
        { "id" => "balance", "description" => "balance safe",
          "risks" => { "computation" => "high", "approval" => "high" },
          "methods" => { "normal_test" => "passed", "pbt" => "passed", "model_check" => "passed", "theorem" => "passed" },
          "method_evidence" => fake_evidence.call("normal_test", "pbt", "model_check", "theorem") },
        { "id" => "idempotency", "description" => "same key same row",
          "risks" => { "crud" => "high", "approval" => "high" },
          "methods" => { "normal_test" => "passed", "model_check" => "passed", "theorem" => "passed", "differential" => "passed" },
          "method_evidence" => fake_evidence.call("normal_test", "model_check", "theorem", "differential"),
          "allowed_gaps" => ["pbt"], "gap_rationale" => ["no standalone boundary"] }
      ]
    }
    report = P.verification_plan(registry, root: ROOT)
    assert_equal "gaps", report.fetch("status")
    assert_equal %w[balance idempotency], report.fetch("gaps")
    %w[normal_test pbt model_check theorem].each do |method|
      assert_equal "unverified", report.dig("properties", 0, "methods", method)
    end
  end

  def test_high_isolation_requires_a_model_check
    registry = {
      "properties" => [{
        "id" => "isolation", "description" => "isolation",
        "risks" => { "isolation" => "high" },
        "methods" => { "normal_test" => "passed" },
        "method_evidence" => {
          "normal_test" => { "path" => "ISSUE_RESOLUTION_GOAL.md", "command" => "true", "result" => "passed" }
        }
      }]
    }
    report = P.verification_plan(registry, root: ROOT)
    assert_includes report.dig("properties", 0, "required_methods"), "model_check"
    assert_equal "gaps", report.fetch("status")
  end

  def test_plan_marks_passed_without_evidence_unverified
    registry = {
      "properties" => [{
        "id" => "auth", "description" => "auth",
        "risks" => { "authorization" => "high" },
        "methods" => { "normal_test" => "passed" }
      }]
    }
    report = P.verification_plan(registry, root: ROOT)
    assert_equal "unverified", report.dig("properties", 0, "methods", "normal_test")
    assert_equal "gaps", report.fetch("status")
  end

  def local_normal_test_fixture(directory, test_body: "assert_equal 5, MathFixture.add(2, 3)", include_subject: true)
    subject = File.join(directory, "subject.rb")
    test_file = File.join(directory, "normal_test.rb")
    File.write(subject, "module MathFixture\n  def self.add(a, b) = a + b\nend\n")
    subject_require = include_subject ? "require_relative \"subject\"\n" : ""
    File.write(test_file, <<~RUBY)
      require "minitest/autorun"
      #{subject_require.rstrip}
      class MathFixtureTest < Minitest::Test
        def test_sum
          #{test_body}
        end
      end
    RUBY
    registry = {
      "properties" => [{
        "id" => "sum_is_additive", "description" => "The sum result is the arithmetic addition.",
        "risks" => { "computation" => "low" },
        "spec_sha256" => Digest::SHA256.hexdigest("sum(a, b) = a + b"),
        "normal_test_path" => "normal_test.rb", "normal_test_name" => "test_sum",
        "subject_path" => "subject.rb",
        "subject_sha256" => Digest::SHA256.file(subject).hexdigest
      }]
    }
    registry
  end

  def test_local_normal_test_run_is_ephemeral_property_bound_and_strictly_checked
    Dir.mktmpdir do |directory|
      registry = local_normal_test_fixture(directory)
      report = P.run_normal_test_evidence(registry, property_id: "sum_is_additive",
                                          root: directory, timeout_seconds: deadline_for_test(10))
      assert_equal "passed", report.dig("execution", "status")
      assert_equal 0, report.dig("execution", "exit_code")
      assert_equal true, report.dig("execution", "subject_loaded")
      assert_equal true, report.dig("execution", "subject_exercised")
      assert_equal({ "runs" => 1, "assertions" => 1, "failures" => 0, "errors" => 0, "skips" => 0 },
                   report.dig("execution", "summary"))
      assert_equal "passed", report.dig("plan", "properties", 0, "methods", "normal_test")
      assert_equal true, report.dig("plan", "properties", 0, "method_results", "normal_test", "evidence_valid")
      assert_equal "passed", report.dig("ci", "status")
      assert_equal 0, report.dig("ci", "exit_code")

      serialized_evidence = report.dig("plan", "properties", 0, "method_evidence", "normal_test")
      serialized_registry = JSON.parse(JSON.generate(registry))
      serialized_registry["properties"][0]["methods"] = { "normal_test" => "passed" }
      serialized_registry["properties"][0]["method_evidence"] = { "normal_test" => serialized_evidence }
      replayed = P.verification_plan(serialized_registry, root: directory)
      assert_equal "unverified", replayed.dig("properties", 0, "methods", "normal_test")
      assert_equal "failed", P.verification_ci(serialized_registry, root: directory, strict: true).fetch("status")
    end
  end

  def test_local_normal_test_ignores_printed_summary_and_rejects_unrelated_pass
    Dir.mktmpdir do |directory|
      registry = local_normal_test_fixture(directory, test_body: 'puts "999 runs, 999 assertions, 0 failures, 0 errors, 0 skips"; assert_equal 5, MathFixture.add(2, 3)')
      spoof = P.run_normal_test_evidence(registry, property_id: "sum_is_additive", root: directory,
                                         timeout_seconds: deadline_for_test(10))
      assert_equal({ "runs" => 1, "assertions" => 1, "failures" => 0, "errors" => 0, "skips" => 0 },
                   spoof.dig("execution", "summary"))
      assert_equal "passed", spoof.dig("ci", "status")
    end

    Dir.mktmpdir do |directory|
      registry = local_normal_test_fixture(directory, test_body: "assert true", include_subject: false)
      unrelated = P.run_normal_test_evidence(registry, property_id: "sum_is_additive", root: directory,
                                             timeout_seconds: deadline_for_test(10))
      assert_equal false, unrelated.dig("execution", "subject_loaded")
      assert_equal "unknown", unrelated.dig("execution", "status")
      assert_equal "failed", unrelated.dig("ci", "status")
    end

    Dir.mktmpdir do |directory|
      registry = local_normal_test_fixture(directory, test_body: "assert true")
      loaded_only = P.run_normal_test_evidence(registry, property_id: "sum_is_additive",
                                               root: directory, timeout_seconds: deadline_for_test(10))
      assert_equal true, loaded_only.dig("execution", "subject_loaded")
      assert_equal false, loaded_only.dig("execution", "subject_exercised")
      assert_equal "unknown", loaded_only.dig("execution", "status")
      assert_equal "failed", loaded_only.dig("ci", "status")
    end
  end

  def test_local_normal_test_cli_executes_bound_test_flow
    Dir.mktmpdir do |directory|
      registry_path = File.join(directory, "registry.json")
      report_path = File.join(directory, "report.json")
      registry = local_normal_test_fixture(directory)
      File.write(registry_path, JSON.generate(registry))
      stdout, stderr, status = Open3.capture3(
        RbConfig.ruby, File.join(ROOT, "tools/verification_portfolio.rb"), "verify-test",
        "--root", directory, "--input", registry_path, "--property", "sum_is_additive",
        "--timeout", deadline_for_test(10).to_s, "--output", report_path
      )
      assert status.success?, "#{stdout}\n#{stderr}"
      report = JSON.parse(File.read(report_path))
      assert_equal "passed", report.dig("execution", "status")
      assert_equal 0, report.dig("ci", "exit_code")
    end
  end

  def test_local_normal_test_failure_is_not_a_pass
    Dir.mktmpdir do |directory|
      registry = local_normal_test_fixture(directory, test_body: "assert_equal 6, MathFixture.add(2, 3)")
      report = P.run_normal_test_evidence(registry, property_id: "sum_is_additive",
                                          root: directory, timeout_seconds: deadline_for_test(10))
      assert_equal "failed", report.dig("execution", "status")
      assert_equal 1, report.dig("execution", "summary", "failures")
      assert_equal "failed", report.dig("plan", "properties", 0, "methods", "normal_test")
      assert_equal false, report.dig("plan", "properties", 0, "method_results", "normal_test", "evidence_valid")
      assert_equal "failed", report.dig("ci", "status")
      assert_equal 1, report.dig("ci", "exit_code")
    end
  end

  def test_local_normal_test_timeout_and_subject_drift_block_strict_ci
    Dir.mktmpdir do |directory|
      registry = local_normal_test_fixture(directory, test_body: "loop { }")
      timed_out = P.run_normal_test_evidence(registry, property_id: "sum_is_additive",
                                             root: directory, timeout_seconds: 0.1)
      assert_equal "timeout", timed_out.dig("execution", "status")
      assert_equal true, timed_out.dig("execution", "timed_out")
      assert_equal "timeout", timed_out.dig("plan", "properties", 0, "methods", "normal_test")
      assert_equal "failed", timed_out.dig("ci", "status")
    end

    Dir.mktmpdir do |directory|
      body = "File.write('subject.rb', 'module MathFixture; end'); assert_equal 5, MathFixture.add(2, 3)"
      registry = local_normal_test_fixture(directory, test_body: body)
      drifted = P.run_normal_test_evidence(registry, property_id: "sum_is_additive",
                                           root: directory, timeout_seconds: deadline_for_test(10))
      assert_equal "passed", drifted.dig("execution", "status")
      assert_equal "stale", drifted.dig("plan", "properties", 0, "methods", "normal_test")
      assert_includes drifted.dig("plan", "properties", 0, "method_results", "normal_test", "rejection_reasons"),
                      "subject file content drifted from evidence subject_sha256"
      assert_equal "failed", drifted.dig("ci", "status")
    end

    Dir.mktmpdir do |directory|
      body = "File.write('normal_test.rb', File.read('normal_test.rb') + '# changed'); assert_equal 5, MathFixture.add(2, 3)"
      registry = local_normal_test_fixture(directory, test_body: body)
      drifted = P.run_normal_test_evidence(registry, property_id: "sum_is_additive",
                                           root: directory, timeout_seconds: deadline_for_test(10))
      assert_equal "passed", drifted.dig("execution", "status")
      assert_equal "stale", drifted.dig("plan", "properties", 0, "methods", "normal_test")
      assert_includes drifted.dig("plan", "properties", 0, "method_results", "normal_test", "rejection_reasons"),
                      "artifact_sha256 mismatch (file content changed or tampered)"
      assert_equal "failed", drifted.dig("ci", "status")
    end
  end

  def test_local_normal_test_rejects_unbound_test_and_subject_declarations
    Dir.mktmpdir do |directory|
      registry = local_normal_test_fixture(directory)
      registry["properties"][0]["normal_test_path"] = "../outside_test.rb"
      assert_raises(P::InvalidPlan) do
        P.run_normal_test_evidence(registry, property_id: "sum_is_additive", root: directory)
      end
      registry["properties"][0]["normal_test_path"] = "normal_test.rb"
      registry["properties"][0].delete("subject_path")
      assert_raises(P::InvalidPlan) do
        P.run_normal_test_evidence(registry, property_id: "sum_is_additive", root: directory)
      end
    end
  end

  def test_plan_flags_an_unexpected_gap
    registry = { "properties" => [{ "id" => "auth", "description" => "auth",
                                    "risks" => { "authorization" => "high" },
                                    "methods" => { "normal_test" => "passed" } }] }
    report = P.verification_plan(registry)
    assert_equal "gaps", report.fetch("status")
    assert_equal ["auth"], report.fetch("gaps")
    assert_includes report.fetch("properties").first.fetch("unexpected_gaps"), "theorem"
  end

  def test_generated_property_test_runs_and_passes
    contract = JSON.parse(File.read(File.join(ROOT, "test/fixtures/pbt/leave_balance_contract.json")))
    source = P.generate_property_test(contract)
    Dir.mktmpdir do |directory|
      FileUtils.cp(File.join(ROOT, "test/fixtures/pbt/leave_balance.rb"), File.join(directory, "leave_balance.rb"))
      generated = File.join(directory, "generated_test.rb")
      File.write(generated, source)
      stdout, stderr, status = Open3.capture3(RbConfig.ruby, generated)
      assert status.success?, "#{stdout}\n#{stderr}"
      report = JSON.parse(stdout)
      assert_equal "passed", report.fetch("status")
      assert_operator report.fetch("tested"), :>, 100
    end
  end

  def test_generated_property_test_is_incomplete_when_no_input_is_accepted
    contract = JSON.parse(File.read(File.join(ROOT, "test/fixtures/pbt/leave_balance_contract.json")))
    contract["preconditions"] = ["false"]
    contract["postconditions"] = ["false"]
    contract["trials"] = 20
    source = P.generate_property_test(contract)
    Dir.mktmpdir do |directory|
      FileUtils.cp(File.join(ROOT, "test/fixtures/pbt/leave_balance.rb"), File.join(directory, "leave_balance.rb"))
      generated = File.join(directory, "generated_test.rb")
      File.write(generated, source)
      stdout, _stderr, status = Open3.capture3(RbConfig.ruby, generated)
      refute status.success?, "a property with no accepted input must not pass"
      report = JSON.parse(stdout)
      assert_equal "incomplete", report.fetch("status")
      assert_equal 0, report.fetch("tested")
      assert_equal 0, report.fetch("accepted")
      assert_operator report.fetch("rejected"), :>, 0
      assert_equal report.fetch("rejected"), report.fetch("discarded")
      assert_equal "unsatisfiable_preconditions", report.fetch("diagnosis")
      assert_operator report.fetch("discard_rate"), :>, 0
      assert_operator report.fetch("min_tested"), :>, 0
    end
  end

  def test_pbt_contract_rejects_zero_trials_and_invalid_min_tested
    contract = JSON.parse(File.read(File.join(ROOT, "test/fixtures/pbt/leave_balance_contract.json")))
    contract["trials"] = 0
    assert_raises(P::InvalidContract) { P.generate_property_test(contract) }

    contract["trials"] = 10
    contract["min_tested"] = 11
    assert_raises(P::InvalidContract) { P.generate_property_test(contract) }
  end

  def test_generated_property_test_keeps_shrunk_values_in_domain_and_replays_them
    contract = JSON.parse(File.read(File.join(ROOT, "test/fixtures/pbt/leave_balance_contract.json")))
    contract["arguments"] = contract.fetch("arguments").map { |argument| argument.merge("min" => 10, "max" => 20) }
    contract["preconditions"] = ["args[:total] >= args[:used]", "args[:used] >= 10", "args[:requested] >= 10"]
    contract["postconditions"] = ["result[:used] <= args[:total]"]
    contract["trials"] = 20
    contract["min_tested"] = 1
    source = P.generate_property_test(contract)
    Dir.mktmpdir do |directory|
      File.write(File.join(directory, "leave_balance.rb"), <<~RUBY)
        module PbtLeaveBalance
          module_function
          def approve(total:, used:, requested:)
            { accepted: true, used: 999 }
          end
        end
      RUBY
      generated = File.join(directory, "generated_test.rb")
      File.write(generated, source)
      stdout, _stderr, status = Open3.capture3(RbConfig.ruby, generated)
      refute status.success?
      report = JSON.parse(stdout)
      failure = report.fetch("failures").first
      assert failure.fetch("args").values.all? { |value| value.is_a?(Integer) ? value.between?(10, 20) : true }
      assert_operator failure.dig("args", "used"), :>=, 10
      assert_operator failure.dig("args", "requested"), :>=, 10
      assert_equal "leave_balance_preservation", failure.dig("replay", "property")
      assert_equal "PbtLeaveBalance.approve", failure.dig("replay", "target")
      assert_match(/\A[0-9a-f]{64}\z/, failure.dig("replay", "target_sha256"))
      assert_includes failure.dig("replay", "expected"), "result[:used] <= args[:total]"
      assert_equal failure.fetch("args"), failure.dig("replay", "args")
      assert_equal failure.fetch("result"), failure.dig("replay", "result")
    end
  end

  def test_generated_property_test_does_not_shrink_into_a_different_exception
    contract = JSON.parse(File.read(File.join(ROOT, "test/fixtures/pbt/leave_balance_contract.json")))
    contract["arguments"] = [
      { "name" => "total", "type" => "integer", "min" => 20, "max" => 20 },
      { "name" => "used", "type" => "integer", "min" => 0, "max" => 0 },
      { "name" => "requested", "type" => "integer", "min" => 0, "max" => 0 }
    ]
    contract["preconditions"] = ["true"]
    contract["postconditions"] = ["true"]
    contract["trials"] = 2
    contract["min_tested"] = 1
    source = P.generate_property_test(contract)
    Dir.mktmpdir do |directory|
      File.write(File.join(directory, "leave_balance.rb"), <<~RUBY)
        module PbtLeaveBalance
          module_function
          def approve(total:, used:, requested:)
            raise ArgumentError, "argument failure" if total == 20
            raise RuntimeError, "different failure"
          end
        end
      RUBY
      generated = File.join(directory, "generated_test.rb")
      File.write(generated, source)
      stdout, _stderr, status = Open3.capture3(RbConfig.ruby, generated)
      refute status.success?
      failure = JSON.parse(stdout).fetch("failures").first
      assert_equal "ArgumentError", failure.fetch("error_class")
      assert_equal 20, failure.dig("args", "total")
      assert_equal "ArgumentError", failure.dig("replay", "error_class")
    end
  end

  def test_generated_property_test_reports_a_minimized_counterexample
    contract = JSON.parse(File.read(File.join(ROOT, "test/fixtures/pbt/leave_balance_contract.json")))
    contract["postconditions"] = ["result[:used] < args[:total]"]
    contract["trials"] = 50
    source = P.generate_property_test(contract)
    Dir.mktmpdir do |directory|
      File.write(File.join(directory, "leave_balance.rb"), <<~RUBY)
        module PbtLeaveBalance
          module_function
          def approve(total:, used:, requested:)
            { accepted: true, used: used + requested }
          end
        end
      RUBY
      generated = File.join(directory, "generated_test.rb")
      File.write(generated, source)
      stdout, _stderr, status = Open3.capture3(RbConfig.ruby, generated)
      refute status.success?, "a violated postcondition must fail"
      report = JSON.parse(stdout)
      assert_equal "failed", report.fetch("status")
      failure = report.fetch("failures").first
      assert failure.fetch("args").is_a?(Hash)
      assert failure.fetch("args").values.all? { |value| value.is_a?(Integer) || value.is_a?(String) || value.is_a?(Array) }
    end
  end

  def test_independent_oracles_do_not_treat_error_or_missing_as_agreement
    row = {
      "id" => "p", "expectation" => true,
      "oracles" => { "ruby" => { "status" => "ok", "value" => true }, "lean" => { "status" => "ok", "value" => true } }
    }
    serialized = P.oracle_report("properties" => [row])
    assert_equal true, serialized.fetch("execution_required")
    assert_equal "incomplete", serialized.fetch("status")
    assert_includes serialized.dig("properties", 0, "evidence_problems").join(" "), "no adapter execution evidence"
    caller_opt_out = P.oracle_report({ "properties" => [row] }, require_execution: false)
    assert_equal true, caller_opt_out.fetch("execution_required")
    assert_equal "incomplete", caller_opt_out.fetch("status")

    agree = P.evaluate_oracle_property(row, require_execution: false)
    assert_equal "agree", agree.fetch("status"), "pure comparison is only a unit-level evaluator result"

    incomplete = P.evaluate_oracle_property({
      "id" => "p", "expectation" => true,
      "oracles" => { "ruby" => { "status" => "ok", "value" => true }, "lean" => { "status" => "missing" } }
    })
    assert_equal "incomplete", incomplete.fetch("status")

    disagree = P.evaluate_oracle_property({
      "id" => "p", "expectation" => true,
      "oracles" => { "ruby" => { "status" => "ok", "value" => true }, "lean" => { "status" => "ok", "value" => false } }
    })
    assert_equal "disagree", disagree.fetch("status")
  end

  def test_mutation_runner_rejects_a_failing_baseline
    Dir.mktmpdir do |directory|
      File.write(File.join(directory, "target.rb"), "x = 1\n")
      runner = P::MutationRunner.new(directory)
      mutant = { "id" => "m1", "file" => "target.rb", "from" => "1", "to" => "2", "kind" => "computation" }
      report = runner.run(mutant, methods: { "normal" => [RbConfig.ruby, "-e", "exit 2"] }, timeout_seconds: 5)
      assert_equal "invalid_baseline", report.fetch("status")
      assert_empty report.fetch("methods")
      assert_equal "failed", report.dig("baseline", "normal", "classification")
      refute_empty report.fetch("commit")
      assert_equal %w[normal], report.dig("scope", "methods")

      config = runner.run(mutant, methods: { "broken" => [RbConfig.ruby, "-e", "raise 'configuration error'"] }, timeout_seconds: 5)
      assert_equal "invalid_baseline", config.fetch("status")
      assert_equal "invalid", config.dig("baseline", "broken", "classification")
    end
  end

  def test_mutation_runner_separates_environment_and_signal_failures
    Dir.mktmpdir do |directory|
      File.write(File.join(directory, "target.rb"), "x = 1\n")
      runner = P::MutationRunner.new(directory)
      mutant = { "id" => "m1", "file" => "target.rb", "from" => "1", "to" => "2", "kind" => "computation" }

      missing = runner.run(mutant, methods: { "missing" => ["definitely-not-a-real-binary"] }, timeout_seconds: 5)
      assert_equal "invalid_baseline", missing.fetch("status")
      assert_equal "error", missing.dig("baseline", "missing", "classification")

      unless Gem.win_platform?
        signal = runner.run(mutant, methods: { "signal" => [RbConfig.ruby, "-e", "Process.kill('KILL', Process.pid)"] },
                            timeout_seconds: 5)
        assert_equal "invalid_baseline", signal.fetch("status")
        assert_equal "error", signal.dig("baseline", "signal", "classification")
      end
    end
  end

  def test_exploration_report_separates_exhaustive_inductive_and_bounded_claims
    artifact = {
      "path" => "ISSUE_RESOLUTION_GOAL.md",
      "sha256" => Digest::SHA256.file(File.join(ROOT, "ISSUE_RESOLUTION_GOAL.md")).hexdigest
    }
    evidence = {
      "model_sha256" => "a" * 64, "property_sha256" => "b" * 64,
      "tool" => "quint", "tool_version" => "0.35.0", "artifact" => artifact,
      "execution_status" => "completed", "scope" => "bounded", "unmodeled" => ["dbms"]
    }
    exhaustive = P.exploration_report(evidence.merge(
      "method" => "exhaustive", "result" => "safe", "exhausted" => true,
      "bounds" => { "states" => 10 },
      "coverage" => { "states" => 10, "transitions" => 0, "branches" => 4, "action_sequences" => 6, "source" => "tool" }
    ), root: ROOT)
    assert_equal "unverified_safe", exhaustive.fetch("status"),
                 "a self-shaped document with a/b hashes and an arbitrary artifact is not an exhaustive proof"
    assert_equal false, exhaustive.dig("claims", "proof_of_all_states")
    assert(exhaustive.fetch("problems").any? { |problem| problem.include?("quint_tlc adapter execution") })

    inductive = P.exploration_report(evidence.merge(
      "method" => "inductive", "result" => "safe",
      "inductive" => { "init" => true, "closure" => true, "implication" => true }
    ), root: ROOT)
    assert_equal "unverified_safe", inductive.fetch("status")
    assert_equal false, inductive.dig("claims", "proof_of_all_states")
    assert(inductive.fetch("problems").any? { |problem| problem.include?("Veil UPDR proof") })

    self_declared = P.exploration_report({ "method" => "inductive", "result" => "safe" })
    assert_equal "unverified_safe", self_declared.fetch("status")
    assert_equal false, self_declared.dig("claims", "proof_of_all_states")

    bounded = P.exploration_report({ "method" => "bounded", "result" => "safe",
                                     "bounds" => { "depth" => 10 },
                                     "coverage" => { "states" => 3, "transitions" => 2, "branches" => 2,
                                                     "action_sequences" => 3, "source" => "tool" },
                                     "execution_status" => "completed",
                                     "model_sha256" => "a" * 64, "property_sha256" => "b" * 64,
                                     "tool" => "quint", "tool_version" => "0.35.0", "artifact" => artifact,
                                     "scope" => "bounded", "unmodeled" => ["dbms"] })
    assert_equal "unverified_safe", bounded.fetch("status")
    assert_equal false, bounded.dig("claims", "proof_of_all_states")
    assert_equal "bounded", bounded.fetch("scope")
    assert_equal ["dbms"], bounded.fetch("unmodeled")
    assert_equal 2, bounded.dig("coverage", "branches")
    assert_equal 3, bounded.dig("coverage", "action_sequences")
    assert_equal 10, bounded.dig("search", "bounds", "depth")

    simulation = P.exploration_report({ "method" => "simulation", "result" => "safe",
                                        "bounds" => { "samples" => 100 },
                                        "coverage" => { "states" => 5, "transitions" => 4, "branches" => 3,
                                                        "action_sequences" => 8, "source" => "tool" },
                                        "execution_status" => "completed",
                                        "model_sha256" => "a" * 64, "property_sha256" => "b" * 64,
                                        "tool" => "quint", "tool_version" => "0.35.0", "artifact" => artifact,
                                        "scope" => "simulation" })
    assert_equal "unverified_safe", simulation.fetch("status")
    assert_equal "simulation", simulation.fetch("method")
    assert_equal 100, simulation.dig("search", "bounds", "samples")

    missing_status = P.exploration_report({ "method" => "bounded", "result" => "safe",
                                            "bounds" => { "depth" => 1 },
                                            "coverage" => { "states" => 1, "transitions" => 0, "branches" => 1,
                                                            "action_sequences" => 1, "source" => "tool" } })
    assert_equal "unverified_safe", missing_status.fetch("status")
    assert_equal false, missing_status.dig("claims", "proof_of_all_states")

    assert_raises(P::InvalidExplorationReport) do
      P.exploration_report({ "method" => "exhaustive", "result" => "safe", "bounds" => { "states" => 10 } })
    end
    assert_raises(P::InvalidExplorationReport) do
      P.exploration_report({ "method" => "bounded", "result" => "safe",
                             "bounds" => { "depth" => 3 },
                             "coverage" => { "states" => 0, "transitions" => 0, "branches" => 0,
                                             "action_sequences" => 0, "source" => "invented" } })
    end
    assert_raises(P::InvalidExplorationReport) do
      P.exploration_report({ "method" => "bounded", "result" => "violation", "bounds" => { "depth" => 3 } })
    end
    assert_raises(P::InvalidExplorationReport) do
      P.exploration_report({ "method" => "bounded", "result" => "safe",
                             "bounds" => { "depth" => 3 },
                             "coverage" => { "states" => 1, "transitions" => 1, "source" => "tool" } })
    end
    missing_artifact = P.exploration_report({ "method" => "exhaustive", "result" => "safe", "exhausted" => true,
                                             "bounds" => { "states" => 1 },
                                             "coverage" => { "states" => 1, "transitions" => 0, "branches" => 0,
                                                             "action_sequences" => 0, "source" => "tool" } })
    assert_equal "unverified_safe", missing_artifact.fetch("status")
    assert_includes missing_artifact.fetch("problems").join(" "), "adapter execution"
  end

  def test_quint_exploration_runs_a_real_exhaustive_search_and_rejects_a_mutated_violation
    skip "set QUINT_BIN or install the vendored Quint CLI" unless P.quint_executable

    artifacts = Dir.mktmpdir("quint-explore-", ROOT)
    begin
      safe = P.quint_exploration(
        model: { "path" => "test/fixtures/quint/exploration_small.qnt" },
        property: { "name" => "committed_implies_active" },
        root: ROOT, artifacts_dir: artifacts
      )
      assert_equal "safe", safe.fetch("result"), safe.inspect
      assert_equal 3, safe.dig("coverage", "states")
      assert_equal 1, safe.dig("coverage", "initial_states")
      assert_equal 0, safe.dig("coverage", "states_left_on_queue")
      assert_equal true, safe.dig("coverage", "completed")
      assert_equal "quint_tlc", safe.dig("execution", "adapter")
      assert_equal "0.35.0", safe.dig("execution", "tool_version")
      assert_equal safe.dig("model", "sha256"), safe.dig("execution", "model_sha256")
      assert_match(/\A[0-9a-f]{64}\z/, safe.dig("property", "sha256"))
      refute_equal safe.dig("model", "sha256"), safe.dig("property", "sha256")
      assert P.artifact_valid?(safe.fetch("artifact"), ROOT)

      report = P.exploration_report(safe, root: ROOT, reexecute: true)
      assert_equal "exhaustively_safe", report.fetch("status"), report.fetch("problems").inspect
      assert_equal true, report.dig("claims", "proof_of_all_states")
      assert_equal true, report.dig("claims", "coverage_complete")
      verification = P.verify_exploration_execution(report, root: ROOT)
      assert_equal "verified", verification.fetch("status"), verification.fetch("issues").inspect
      assert_match(/\A--server-endpoint=localhost:\d+\z/, verification.fetch("command").last)
      assert_equal verification.fetch("command").last.split(":").last.to_i,
                   verification.fetch("server_endpoint")
      assert_equal true, verification.fetch("server_shutdown")

      mutated = P.quint_exploration(
        model: { "path" => "test/fixtures/quint/exploration_small_violation.qnt" },
        property: { "name" => "committed_implies_active" },
        root: ROOT, artifacts_dir: artifacts
      )
      assert_equal "violation", mutated.fetch("result"), mutated.inspect
      refute_equal "safe", mutated.fetch("result")
      assert_match(/committed/, mutated.fetch("trace"))
      refute_equal safe.dig("model", "sha256"), mutated.dig("model", "sha256")

      no_execution = safe.reject { |key, _value| key == "execution" }
      rejected = P.exploration_report(no_execution, root: ROOT, reexecute: true)
      assert_equal "unverified_safe", rejected.fetch("status")
      assert_equal false, rejected.dig("claims", "proof_of_all_states")

      wrong_model = P.exploration_report(safe.merge("model_sha256" => "b" * 64), root: ROOT, reexecute: true)
      assert_equal "unverified_safe", wrong_model.fetch("status")

      timeout = Marshal.load(Marshal.dump(safe))
      timeout["execution"]["timed_out"] = true
      timed_out = P.exploration_report(timeout, root: ROOT, reexecute: true)
      assert_equal "unverified_safe", timed_out.fetch("status")

      empty = Marshal.load(Marshal.dump(safe))
      empty["coverage"]["states"] = 0
      empty["bounds"]["states"] = 0
      assert_raises(P::InvalidExplorationReport) do
        P.exploration_report(empty, root: ROOT, reexecute: true)
      end
    ensure
      FileUtils.remove_entry(artifacts)
    end
  end

  def test_mutation_runner_detects_killed_survived_and_timeout
    Dir.mktmpdir do |directory|
      File.write(File.join(directory, "math.rb"), "module MathFixture\n  def self.add(a, b)\n    a + b\n  end\nend\n")
      File.write(File.join(directory, "test.rb"), <<~RUBY)
        require "minitest/autorun"
        require_relative "math"
        class MathFixtureTest < Minitest::Test
          def test_add
            assert_equal 5, MathFixture.add(2, 3)
          end
        end
      RUBY
      File.write(File.join(directory, "trivial.rb"), <<~RUBY)
        require "minitest/autorun"
        class TrivialTest < Minitest::Test
          def test_true
            assert true
          end
        end
      RUBY
      runner = P::MutationRunner.new(directory)
      mutant = { "id" => "m1", "file" => "math.rb", "from" => "a + b", "to" => "a - b", "kind" => "computation" }
      report = runner.run(mutant, methods: {
        "normal_test" => { "command" => [RbConfig.ruby, "test.rb"], "adapter" => "minitest" },
        "trivial_test" => { "command" => [RbConfig.ruby, "trivial.rb"], "adapter" => "minitest" }
      }, timeout_seconds: 30)
      assert_equal "killed", report.dig("methods", "normal_test", "classification")
      assert_equal "assertion_failure", report.dig("methods", "normal_test", "structured", "failure_kind")
      assert_equal "survived", report.dig("methods", "trivial_test", "classification")
      assert_equal "survivors", report.fetch("status")
      assert_equal 1, report.dig("counts", "killed")
      assert_equal 1, report.dig("counts", "survived")
      assert report.dig("methods", "normal_test", "stdout").include?("Failure:")
      assert_match(/\A[0-9a-f]{64}\z/, report.dig("target", "original_sha256"))
      assert_match(/\A[0-9a-f]{64}\z/, report.dig("target", "mutant_sha256"))
      refute_equal report.dig("target", "original_sha256"), report.dig("target", "mutant_sha256")
      assert_equal %w[minitest minitest], report.dig("scope", "adapters").values

      File.write(File.join(directory, "loop.rb"), "module LoopFixture\n  def self.spin?\n    false\n  end\nend\n")
      File.write(File.join(directory, "timeout_test.rb"), <<~RUBY)
        require "minitest/autorun"
        require_relative "loop"
        class LoopFixtureTest < Minitest::Test
          def test_spin
            while LoopFixture.spin?; end
            assert true
          end
        end
      RUBY
      timeout_mutant = { "id" => "m2", "file" => "loop.rb", "from" => "false", "to" => "true", "kind" => "computation" }
      report = runner.run(timeout_mutant, methods: {
        "slow" => { "command" => [RbConfig.ruby, "timeout_test.rb"], "adapter" => "minitest" }
      }, timeout_seconds: 10)
      assert_equal "unknown", report.dig("methods", "slow", "classification")
      assert_equal "timeout", report.dig("methods", "slow", "reason")
      assert_equal "incomplete", report.fetch("status")
      assert_equal 0, report.dig("counts", "killed")
    end
  end

  def test_mutation_runner_does_not_count_unknown_nonzero_exit_or_database_failure_as_killed
    Dir.mktmpdir do |directory|
      File.write(File.join(directory, "target.rb"), "x = 1\n")
      runner = P::MutationRunner.new(directory)
      mutant = { "id" => "m1", "file" => "target.rb", "from" => "1", "to" => "2", "kind" => "computation" }
      command = [RbConfig.ruby, "-e",
                 "abort('database unavailable') if File.read('target.rb').include?('2'); exit 0"]
      report = runner.run(mutant, methods: { "db" => { "command" => command, "adapter" => "generic" } },
                         timeout_seconds: 10)
      assert_equal "unknown", report.dig("methods", "db", "classification"), report.inspect
      assert_equal "nonzero exit without a structured failure; not counted as killed",
                   report.dig("methods", "db", "reason")
      assert_equal 0, report.dig("counts", "killed")
      assert_equal 1, report.dig("counts", "excluded")
      assert_equal "incomplete", report.fetch("status")

      File.write(File.join(directory, "empty_test.rb"), <<~RUBY)
        require "minitest/autorun"
      RUBY
      empty = runner.run(mutant, methods: {
        "empty" => { "command" => [RbConfig.ruby, "empty_test.rb"], "adapter" => "minitest" }
      }, timeout_seconds: 10)
      assert_equal "invalid_baseline", empty.fetch("status")
      assert_equal "invalid", empty.dig("baseline", "empty", "classification")

      syntax = runner.run(mutant, methods: {
        "syntax" => { "command" => [RbConfig.ruby, "-c", "this is not ruby"], "adapter" => "minitest" }
      }, timeout_seconds: 10)
      assert_equal "invalid_baseline", syntax.fetch("status")
      assert_includes %w[invalid error], syntax.dig("baseline", "syntax", "classification")

      missing_summary = [RbConfig.ruby, "-e",
                         "if File.read('target.rb').include?('2'); exit 0; " \
                         "else; puts '1 runs, 1 assertions, 0 failures, 0 errors, 0 skips'; end"]
      forged = runner.run(mutant, methods: {
        "mutated" => { "command" => missing_summary, "adapter" => "minitest" }
      }, timeout_seconds: 10)
      assert_equal "invalid", forged.dig("methods", "mutated", "classification")
      assert_equal 0, forged.dig("counts", "killed")
      assert_equal "incomplete", forged.fetch("status")

      skipped = runner.run(mutant, methods: {
        "skipped" => { "command" => [RbConfig.ruby, "-e",
                                     "puts '1 runs, 0 assertions, 0 failures, 0 errors, 1 skips'"],
                       "adapter" => "minitest" }
      }, timeout_seconds: 10)
      assert_equal "invalid_baseline", skipped.fetch("status")
      assert_equal "invalid", skipped.dig("baseline", "skipped", "classification")
    end
  end

  def test_mutation_runner_classifies_structured_rspec_property_proof_and_quint_failures
    runner = P::MutationRunner.new(ROOT)
    _classification, _reason, structured = runner.classify_result(
      "rspec", 1, nil, "1 example, 1 failure\nFailure/Error: expected true to be false", "", baseline: false
    )
    assert_equal "assertion_failure", _classification
    assert_equal 1, structured["failures"]

    rspec_pass = runner.classify_result("rspec", 0, nil, "2 examples, 0 failures", "", baseline: true)
    assert_equal "passed", rspec_pass.first

    pbt = JSON.generate("status" => "failed", "tested" => 4,
                        "failures" => [{ "kind" => "postcondition", "failed" => [0] }])
    assert_equal "property_failure", runner.classify_result("pbt_json", 1, nil, pbt, "", baseline: false).first

    proof = "proof.lean:1:31: error: Tactic `rfl` failed: The left-hand side\n  1 + 2\nis not definitionally equal"
    assert_equal "proof_failure", runner.classify_result("lean", 1, nil, "", proof, baseline: false).first

    invariant = "Error: Invariant q_inv is violated.\nThe behavior up to this point is:"
    assert_equal "property_failure", runner.classify_result("quint", 1, nil, invariant, "", baseline: false).first
  end

  def test_mutation_runner_executes_real_quint_and_lean_adapters
    Dir.mktmpdir do |directory|
      FileUtils.cp(File.join(ROOT, "test/fixtures/quint/exploration_small.qnt"),
                   File.join(directory, "model.qnt"))
      runner = P::MutationRunner.new(directory)
      quint = { "id" => "quint", "file" => "model.qnt",
                "from" => "if (active and not(committed)) {", "to" => "if (true) {", "kind" => "state" }
      if P.quint_executable
        command = [P.quint_executable, "verify", "model.qnt", "--backend=tlc",
                   "--invariant=committed_implies_active", "--verbosity=3"]
        report = runner.run(quint, methods: { "model_check" => { "command" => command, "adapter" => "quint" } },
                            timeout_seconds: deadline_for_test(180))
        assert_equal "killed", report.dig("methods", "model_check", "classification"), report.inspect
        assert_operator report.dig("baseline", "model_check", "server_endpoint"), :>, 0
        assert_equal true, report.dig("baseline", "model_check", "server_shutdown")
        assert_operator report.dig("methods", "model_check", "server_endpoint"), :>, 0
        assert_equal true, report.dig("methods", "model_check", "server_shutdown")
        assert_equal true, report.dig("methods", "model_check", "structured", "violation")
        assert_equal "property_failure", report.dig("methods", "model_check", "structured", "failure_kind")
      end

      lean = find_executable("lean")
      skip "Lean is not installed" if lean.nil?

      File.write(File.join(directory, "proof.lean"), "theorem good : 1 + 1 = 2 := by rfl\n")
      lean_mutant = { "id" => "lean", "file" => "proof.lean",
                      "from" => "1 + 1", "to" => "1 + 2", "kind" => "state" }
      report = runner.run(lean_mutant, methods: {
        "proof" => { "command" => [lean, "proof.lean"], "adapter" => "lean" }
      }, timeout_seconds: deadline_for_test(60))
      assert_equal "killed", report.dig("methods", "proof", "classification"), report.inspect
      assert_equal "proof_failure", report.dig("methods", "proof", "structured", "failure_kind")
      assert_equal 1, report.dig("counts", "killed")
    end
  end

  def test_mutation_rejects_ambiguous_or_stale_text
    runner = P::MutationRunner.new(ROOT)
    assert_raises(P::MutationError) do
      runner.apply("a + b\na + b\n", { "from" => "a + b", "to" => "a - b", "file" => "x", "id" => "x", "kind" => "computation" })
    end
    assert_raises(P::MutationError) do
      runner.apply("a + b\n", { "from" => "not present", "to" => "x", "file" => "x", "id" => "x", "kind" => "computation" })
    end
  end

  # -------------------------------------------------------------------
  # TEST-01 / #33: risk-based four-method plan
  # -------------------------------------------------------------------

  def test_risk_matrix_is_machine_readable_and_covers_every_dimension
    assert_equal P::RISK_DIMENSIONS.sort, P::RISK_MATRIX.keys.sort
    P::RISK_DIMENSIONS.each do |dimension|
      row = P::RISK_MATRIX.fetch(dimension)
      assert row.fetch("rationale").length.positive?, dimension
      assert_equal P::RISK_LEVELS.sort, row.fetch("methods").keys.sort, dimension
      row.fetch("methods").each_value { |methods| assert_empty methods - P::PLAN_METHODS }
      assert row.fetch("out_of_scope").is_a?(Array)
    end
    assert_equal P::PLAN_METHODS.sort, P::METHOD_SEMANTICS.keys.sort
  end

  def test_sample_app_plan_reports_missing_required_verification_and_ci
    registry = JSON.parse(File.read(File.join(ROOT, "test/fixtures/plans/sample_app_registry.json")))
    plan = P.verification_plan(registry, root: ROOT)
    assert_equal "gaps", plan.fetch("status")
    assert_equal P::RISK_DIMENSIONS.sort, plan.dig("risk_matrix").keys.sort
    assert_equal registry.fetch("properties").map { |row| row.fetch("id") }, plan.fetch("gaps")
    assert_empty plan.fetch("declared_gaps")
    rows = plan.fetch("properties").to_h { |row| [row.fetch("id"), row] }
    assert_includes rows.fetch("authorization_manager_approval").fetch("unapproved_gaps"), "theorem"
    assert_includes rows.fetch("concurrency_double_approval").fetch("unapproved_gaps"), "model_check"
    assert_equal 1, plan.dig("ci", "exit_code")
    assert_equal 20, plan.dig("ci", "missing").length

    method_totals = plan.fetch("method_totals")
    P::PLAN_METHODS.each { |method| assert method_totals.fetch(method).key?("passed") }
    assert_operator method_totals.fetch("pbt").fetch("missing"), :>=, 1
    assert_equal P::PLAN_METHODS, plan.dig("properties", 0, "method_results").keys

    ci = P.verification_ci(registry, root: ROOT)
    assert_equal "failed", ci.fetch("status")
    assert_equal 20, ci.fetch("unexpected_gaps").length
    strict = P.verification_ci(registry, root: ROOT, strict: true)
    assert_equal 20, strict.fetch("unexpected_gaps").length + strict.fetch("declared_gaps").length

    Dir.mktmpdir do |directory|
      output = File.join(directory, "ci.json")
      _stdout, _stderr, status = Open3.capture3(
        RbConfig.ruby, "tools/verification_portfolio.rb", "ci",
        "--input", File.join(ROOT, "test/fixtures/plans/sample_app_registry.json"),
        "--output", output, chdir: ROOT
      )
      assert_equal 1, status.exitstatus
      cli = JSON.parse(File.read(output))
      assert_equal "failed", cli.fetch("status")
      assert_equal 20, cli.fetch("unexpected_gaps").length
    end
  end

  def test_plan_rejects_required_method_marked_out_of_scope_or_unknown
    registry = { "properties" => [{
      "id" => "auth", "description" => "auth", "risks" => { "authorization" => "high" },
      "out_of_scope" => ["theorem"]
    }] }
    assert_raises(P::InvalidPlan) { P.verification_plan(registry, root: ROOT) }

    registry["properties"][0]["out_of_scope"] = ["invented_method"]
    assert_raises(P::InvalidPlan) { P.verification_plan(registry, root: ROOT) }
  end

  def test_a_passing_model_check_does_not_substitute_for_implementation_tests
    qnt_path = "test/fixtures/quint/counterexample_minimizer.qnt"
    qnt_sha = Digest::SHA256.file(File.join(ROOT, qnt_path)).hexdigest
    registry = { "properties" => [{
      "id" => "auth", "description" => "auth", "risks" => { "authorization" => "high" },
      "methods" => { "model_check" => "passed" },
      "method_evidence" => {
        "model_check" => {
          "method_kind" => "model_check",
          "property_id" => "auth",
          "execution_id" => "exec-auth-mc-only",
          "path" => qnt_path,
          "artifact_sha256" => qnt_sha,
          "model_sha256" => qnt_sha,
          "property_name" => "auth_inv",
          "states_explored" => 16,
          "execution_status" => "completed",
          "scope" => "exhaustive",
          "command" => "quint verify rails_example/quint/rails_core.qnt --invariant=auth_inv",
          "result" => "passed"
        }
      }
    }] }
    report = P.verification_plan(registry, root: ROOT)
    assert_equal "unverified", report.dig("properties", 0, "methods", "model_check")
    assert_includes report.dig("properties", 0, "unexpected_gaps"), "model_check"
    assert_includes report.dig("properties", 0, "unexpected_gaps"), "normal_test"
    assert_includes report.dig("properties", 0, "unexpected_gaps"), "pbt"
    assert_includes report.dig("properties", 0, "unexpected_gaps"), "theorem"
    assert_equal "gaps", report.fetch("status")
  end

  # -------------------------------------------------------------------
  # TEST-02 / #34 and #63: generated properties and domain-safe shrinking
  # -------------------------------------------------------------------

  def test_generated_property_test_supports_nil_empty_duplicates_and_large_integers
    contract = JSON.parse(File.read(File.join(ROOT, "test/fixtures/pbt/edge_domain_contract.json")))
    source = P.generate_property_test(contract)
    Dir.mktmpdir do |directory|
      FileUtils.cp(File.join(ROOT, "test/fixtures/pbt/edge_domain.rb"), File.join(directory, "edge_domain.rb"))
      generated = File.join(directory, "generated_edge_test.rb")
      File.write(generated, source)
      stdout, stderr, status = Open3.capture3(RbConfig.ruby, "generated_edge_test.rb", chdir: directory)
      assert status.success?, "#{stdout}\n#{stderr}"
      report = JSON.parse(stdout)
      assert_equal "passed", report.fetch("status")
      assert_equal report.fetch("tested"), report.fetch("accepted")
      assert_operator report.fetch("distribution").fetch("random_inputs"), :>, 0
      assert_equal 1, report.fetch("distribution").fetch("boundary_inputs")
      assert_match(/\A[0-9a-f]{64}\z/, report.fetch("target_sha256"))

      require generated
      mod = Object.const_get(:GeneratedProperty_edge_domain_preservation)
      note = mod::DOMAIN.find { |argument| argument["name"] == "note" }
      count = mod::DOMAIN.find { |argument| argument["name"] == "count" }
      tags = mod::DOMAIN.find { |argument| argument["name"] == "tags" }
      assert_includes mod.boundary_values(note), nil
      assert_includes mod.boundary_values(count), 1_000_000_000_000
      assert_includes mod.boundary_values(tags), []
      assert_includes mod::EXPECTED, "result[:count] >= 0"
      assert_operator mod.generate_value(tags, Random.new(7)).uniq.length, :==,
                      mod.generate_value(tags, Random.new(7)).length
      assert mod.valid_candidate?(owner_id: 1, tags: [], note: nil, count: 1_000_000_000_000)
      refute mod.valid_candidate?(owner_id: 0, tags: [], note: nil, count: 0)
      refute mod.valid_candidate?(owner_id: 1, tags: [1, 1], note: nil, count: 0)
      refute mod.valid_candidate?(owner_id: 1, tags: [1, 2, 3, 4], note: nil, count: 0)
    end
  end

  def test_generated_property_test_supports_ordered_arrays_and_nested_arguments
    contract = JSON.parse(File.read(File.join(ROOT, "test/fixtures/pbt/ordered_nested_contract.json")))
    source = P.generate_property_test(contract)
    Dir.mktmpdir do |directory|
      FileUtils.cp(File.join(ROOT, "test/fixtures/pbt/ordered_nested.rb"), File.join(directory, "ordered_nested.rb"))
      generated = File.join(directory, "generated_ordered_nested_test.rb")
      File.write(generated, source)
      stdout, stderr, status = Open3.capture3(RbConfig.ruby, "generated_ordered_nested_test.rb", chdir: directory)
      assert status.success?, "#{stdout}\n#{stderr}"
      report = JSON.parse(stdout)
      assert_equal "passed", report.fetch("status")
      assert_equal report.fetch("tested"), report.fetch("accepted")
      assert_operator report.fetch("distribution").fetch("random_inputs"), :>, 0

      require generated
      mod = Object.const_get(:GeneratedProperty_ordered_nested_preservation)
      rows = mod::DOMAIN.find { |argument| argument["name"] == "rows" }
      tags = mod::DOMAIN.find { |argument| argument["name"] == "tags" }
      assert_equal "array", rows.fetch("type")
      assert_equal "object", rows.dig("items", "type")
      assert_equal "array", rows.dig("items", "properties", 1, "type")
      generated_rows = mod.generate_value(rows, Random.new(7))
      assert generated_rows.all? { |row| row.is_a?(Hash) && row.key?(:id) && row[:flags].is_a?(Array) }
      generated_tags = mod.generate_value(tags, Random.new(7))
      assert generated_tags.all? { |tag| tag.is_a?(String) && !tag.empty? }

      assert mod.valid_candidate?(tags: ["a"], rows: [{ id: 1, flags: [true, false], label: "x" }])
      assert mod.valid_candidate?(tags: [], rows: [{ id: 1, flags: [], label: "", note: "n" }])
      refute mod.valid_candidate?(tags: [""], rows: []), "array items must obey min_length"
      refute mod.valid_candidate?(tags: [], rows: [{ id: 1, flags: [true], label: "x", extra: 1 }]),
             "object arguments must reject unknown nested fields"
      refute mod.valid_candidate?(tags: [], rows: [{ id: 101, flags: [], label: "" }])
      assert_equal true, mod.strictly_smaller?({ tags: [], rows: [] },
                                               { tags: ["a"], rows: [{ id: 1, flags: [true] }] })
    end
  end

  def test_generated_shrink_of_ordered_arrays_and_nested_objects_replays_as_normal_rspec
    contract = {
      "property" => "ordered_nested_shrink",
      "target" => { "require" => "./target", "module" => "OrderedNestedShrinkTarget", "method" => "check" },
      "seed" => 1,
      "trials" => 1,
      "min_tested" => 1,
      "arguments" => [
        { "name" => "tags", "type" => "array", "min_items" => 1, "max_items" => 4,
          "items" => { "name" => "tag", "type" => "integer", "min" => 0, "max" => 9 },
          "boundaries" => [[1, 2, 3]] },
        { "name" => "rows", "type" => "array", "min_items" => 1, "max_items" => 2,
          "items" => { "name" => "row", "type" => "object",
                       "properties" => [
                         { "name" => "id", "type" => "integer", "min" => 0, "max" => 9 },
                         { "name" => "flags", "type" => "array", "min_items" => 1, "max_items" => 2,
                           "items" => { "name" => "flag", "type" => "bool" } }
                       ] } }
      ],
      "preconditions" => ["args[:tags].length >= 1", "args[:rows].length >= 1"],
      "postconditions" => ["result == :good"]
    }
    Dir.mktmpdir do |directory|
      File.write(File.join(directory, "target.rb"), <<~RUBY)
        module OrderedNestedShrinkTarget
          module_function
          def check(tags:, rows:)
            raise ArgumentError, "ordered nested failure"
          end
        end
      RUBY
      File.write(File.join(directory, "generated_test.rb"), P.generate_property_test(contract))
      stdout, stderr, status = Open3.capture3(RbConfig.ruby, "generated_test.rb", chdir: directory)
      refute status.success?, "#{stdout}\n#{stderr}"
      failure = JSON.parse(stdout).fetch("failures").first
      assert_equal [0], failure.dig("args", "tags")
      row = failure.dig("args", "rows").first
      assert_equal 0, row.fetch("id")
      assert_equal [false], row.fetch("flags")
      assert_equal true, failure.fetch("reproduced")
      assert_equal failure.fetch("args"), failure.dig("replay", "args")
      assert_equal true, failure.dig("shrink", "strictly_decreasing")
      assert_operator failure.dig("shrink", "accepted"), :>, 0
      assert_operator failure.dig("shrink", "rejected_domain"), :>, 0

      spec = P.generate_regression_spec(contract, [failure])
      assert_match(/tags.*\[0\]/, spec)
      assert_match(/flags.*\[false\]/, spec)
      assert_includes spec, "ORIGINAL_INPUTS"
      spec_path = File.join(directory, "regression_spec.rb")
      File.write(spec_path, spec)
      _out, _err, syntax = Open3.capture3(RbConfig.ruby, "-c", spec_path)
      assert syntax.success?
      replay_out, replay_err, replay = Open3.capture3(RbConfig.ruby, "regression_spec.rb", chdir: directory)
      refute replay.success?, "the recorded counterexample must still be a normal failing RSpec"
      assert_includes "#{replay_out}\n#{replay_err}", "counterexample 1"
    end
  end

  def test_pbt_contract_rejects_unknown_types_and_impossible_unique_sets
    contract = JSON.parse(File.read(File.join(ROOT, "test/fixtures/pbt/edge_domain_contract.json")))
    contract["arguments"][0]["type"] = "float"
    assert_raises(P::InvalidContract) { P.generate_property_test(contract) }

    contract = JSON.parse(File.read(File.join(ROOT, "test/fixtures/pbt/edge_domain_contract.json")))
    contract["arguments"][1]["min_items"] = 20
    assert_raises(P::InvalidContract) { P.generate_property_test(contract) }

    contract = JSON.parse(File.read(File.join(ROOT, "test/fixtures/pbt/edge_domain_contract.json")))
    contract["constraints"] = [""]
    assert_raises(P::InvalidContract) { P.generate_property_test(contract) }

    contract = JSON.parse(File.read(File.join(ROOT, "test/fixtures/pbt/edge_domain_contract.json")))
    contract["db_constraints"] = { "foreign_keys" => { "owner_id" => [] } }
    assert_raises(P::InvalidContract) { P.generate_property_test(contract) }
  end

  def test_generated_shrink_stays_in_domain_db_constraints_and_preconditions
    contract = {
      "property" => "domain_shrink",
      "target" => { "require" => "./target", "module" => "DomainShrinkTarget", "method" => "check" },
      "seed" => 1,
      "trials" => 1,
      "min_tested" => 1,
      "arguments" => [{ "name" => "n", "type" => "integer", "min" => 10, "max" => 20, "boundaries" => [20] }],
      "constraints" => ["args[:n] >= 10"],
      "preconditions" => ["args[:n] >= 10"],
      "postconditions" => ["result >= 10"]
    }
    Dir.mktmpdir do |directory|
      File.write(File.join(directory, "target.rb"), "module DomainShrinkTarget\n  module_function\n  def check(n:)\n    0\n  end\nend\n")
      File.write(File.join(directory, "generated_test.rb"), P.generate_property_test(contract))
      stdout, stderr, status = Open3.capture3(RbConfig.ruby, "generated_test.rb", chdir: directory)
      refute status.success?, "#{stdout}\n#{stderr}"
      failure = JSON.parse(stdout).fetch("failures").first
      assert_operator failure.dig("args", "n"), :>=, 10
      assert_operator failure.dig("args", "n"), :<=, 20
      assert failure.fetch("reproduced")
      assert_equal failure.fetch("args"), failure.dig("replay", "args")
      assert_equal 0, failure.dig("replay", "result")
      assert_equal "postcondition:0", failure.fetch("violation")
      assert_operator failure.dig("shrink", "reexecuted"), :>, 0
    end
  end

  def test_generated_shrink_preserves_the_same_postcondition_violation
    contract = {
      "property" => "same_violation",
      "target" => { "require" => "./target", "module" => "SameViolationTarget", "method" => "check" },
      "seed" => 1,
      "trials" => 1,
      "min_tested" => 1,
      "arguments" => [{ "name" => "n", "type" => "integer", "min" => 10, "max" => 20, "boundaries" => [20] }],
      "preconditions" => [],
      "postconditions" => ["result >= 10", "result == 5"]
    }
    Dir.mktmpdir do |directory|
      File.write(File.join(directory, "target.rb"), <<~RUBY)
        module SameViolationTarget
          module_function
          def check(n:)
            n >= 15 ? 5 : 0
          end
        end
      RUBY
      File.write(File.join(directory, "generated_test.rb"), P.generate_property_test(contract))
      stdout, stderr, status = Open3.capture3(RbConfig.ruby, "generated_test.rb", chdir: directory)
      refute status.success?, "#{stdout}\n#{stderr}"
      failure = JSON.parse(stdout).fetch("failures").first
      assert_equal 15, failure.dig("args", "n")
      assert_equal "postcondition:0", failure.fetch("violation")
      assert_equal [0], failure.fetch("failed")
      assert_equal 5, failure.dig("replay", "result")
      assert_equal true, failure.fetch("reproduced")
    end
  end

  def test_generated_shrink_rejects_a_candidate_that_switches_exception_class
    contract = {
      "property" => "exception_switch",
      "target" => { "require" => "./target", "module" => "ExceptionSwitchTarget", "method" => "check" },
      "seed" => 1,
      "trials" => 1,
      "min_tested" => 1,
      "arguments" => [
        { "name" => "total", "type" => "integer", "min" => 20, "max" => 20 },
        { "name" => "used", "type" => "integer", "min" => 10, "max" => 20, "boundaries" => [10] }
      ],
      "preconditions" => [],
      "postconditions" => ["true"]
    }
    Dir.mktmpdir do |directory|
      File.write(File.join(directory, "target.rb"), <<~RUBY)
        module ExceptionSwitchTarget
          module_function
          def check(total:, used:)
            raise RuntimeError, "different failure" if used == 10
            raise ArgumentError, "original failure"
          end
        end
      RUBY
      File.write(File.join(directory, "generated_test.rb"), P.generate_property_test(contract))
      stdout, stderr, status = Open3.capture3(RbConfig.ruby, "generated_test.rb", chdir: directory)
      refute status.success?, "#{stdout}\n#{stderr}"
      failure = JSON.parse(stdout).fetch("failures").first
      assert_equal "ArgumentError", failure.fetch("error_class")
      assert_operator failure.dig("args", "used"), :>=, 10
      assert_operator failure.dig("shrink", "rejected"), :>, 0
      assert_equal "ArgumentError", failure.dig("replay", "error_class")
    end
  end

  def test_generated_counterexample_is_saved_as_a_replayable_normal_rspec
    contract = {
      "property" => "regression_replay",
      "target" => { "require" => "./target", "module" => "RegressionTarget", "method" => "check" },
      "seed" => 99,
      "trials" => 1,
      "min_tested" => 1,
      "arguments" => [{ "name" => "n", "type" => "integer", "min" => 10, "max" => 10 }],
      "preconditions" => ["args[:n] >= 10"],
      "postconditions" => ["result >= 10"]
    }
    Dir.mktmpdir do |directory|
      target = File.join(directory, "target.rb")
      File.write(target, "module RegressionTarget\n  module_function\n  def check(n:)\n    0\n  end\nend\n")
      File.write(File.join(directory, "generated_test.rb"), P.generate_property_test(contract))
      stdout, stderr, status = Open3.capture3(RbConfig.ruby, "generated_test.rb", chdir: directory)
      refute status.success?, "#{stdout}\n#{stderr}"
      report = JSON.parse(stdout)
      spec = P.generate_regression_spec(contract, report.fetch("failures"))
      assert_includes spec, "seed 99"
      assert_match(/TARGET_SHA256 = "[0-9a-f]{64}"/, spec)
      assert_match(/GENERATOR_SHA256 = "[0-9a-f]{64}"/, spec)
      assert_match(/SPEC_SHA256 = "[0-9a-f]{64}"/, spec)
      assert_match(/SEED = 99/, spec)
      assert_match(/target [0-9a-f]{64}/, spec)
      assert_includes spec, "result >= 10"
      assert_includes spec, "RECORDED_ACTUALS"
      assert_includes spec, "SHRINK_PROCESS"
      assert_includes spec, "ORIGINAL_INPUTS"
      assert_includes spec, "VIOLATIONS"
      spec_path = File.join(directory, "regression_spec.rb")
      File.write(spec_path, spec)
      _out, _err, syntax = Open3.capture3(RbConfig.ruby, "-c", spec_path)
      assert syntax.success?

      _out, failing_err, failing = Open3.capture3(RbConfig.ruby, "regression_spec.rb", chdir: directory)
      refute failing.success?
      assert_includes failing_err, "expected"

      File.write(target, "module RegressionTarget\n  module_function\n  def check(n:)\n    n\n  end\nend\n")
      drift_out, drift_err, drift = Open3.capture3(RbConfig.ruby, "regression_spec.rb", chdir: directory)
      refute drift.success?, "a changed target hash must not be replayed as the recorded counterexample"
      assert_includes "#{drift_out}\n#{drift_err}", "target hash drift"

      fixed_out, fixed_err, fixed = Open3.capture3(
        RbConfig.ruby, "regression_spec.rb", "--verify-fix", chdir: directory
      )
      assert fixed.success?, "#{fixed_out}\n#{fixed_err}"
      assert_includes fixed_out, "after target drift (fix verification mode)"
    end
  end

  def test_regression_spec_requires_a_counterexample
    contract = JSON.parse(File.read(File.join(ROOT, "test/fixtures/pbt/edge_domain_contract.json")))
    assert_raises(P::InvalidContract) { P.generate_regression_spec(contract, []) }
  end

  # -------------------------------------------------------------------
  # TEST-04 / #36: independent oracle comparisons
  # -------------------------------------------------------------------

  def test_oracles_compare_type_boundary_error_and_ordered_effects
    report = P.evaluate_oracle_property({
      "id" => "effects", "expectation" => { "value" => ["insert", "update"], "type" => "Array",
                                            "effects" => ["insert", "update"], "boundary" => { "value" => ["insert", "update"] } },
      "expectation_source" => "independent_spec",
      "targets" => { "ruby" => "implementation", "quint" => "model", "lean" => "proof", "conv" => "converter" },
      "comparisons" => ["value", "type", "boundary", "ordered_effect"],
      "oracles" => {
        "ruby" => { "kind" => "implementation", "status" => "ok", "value" => ["insert", "update"] },
        "quint" => { "kind" => "model", "status" => "ok", "value" => ["insert", "update"] },
        "conv" => { "kind" => "converter", "status" => "ok", "value" => ["insert", "delete"] }
      }
    })
    assert_equal "disagree", report.fetch("status")
    assert_equal "disagrees", report.dig("oracles", "conv", "outcome")
    assert_equal 1, report.dig("oracles", "conv", "checks", "ordered_effect", "first_divergence")
    assert_equal "agrees", report.dig("oracles", "ruby", "checks", "type", "status")
  end

  def test_oracles_distinguish_runtime_exception_proof_failure_mismatch_and_skip
    base = { "id" => "p", "expectation" => true, "comparisons" => ["value"] }
    runtime = P.evaluate_oracle_property(base.merge("oracles" => {
      "ruby" => { "status" => "ok", "value" => true },
      "quint" => { "status" => "exception", "error_class" => "RuntimeError" }
    }))
    assert_equal "error", runtime.fetch("status")
    assert_equal "error", runtime.dig("oracles", "quint", "outcome")

    proof = P.evaluate_oracle_property(base.merge("oracles" => {
      "ruby" => { "status" => "ok", "value" => true },
      "lean" => { "status" => "proof_failure", "error" => "unsolved goal" }
    }))
    assert_equal "proof_failure", proof.fetch("status")
    assert_equal "proof_failure", proof.dig("oracles", "lean", "outcome")

    mismatch = P.evaluate_oracle_property(base.merge("oracles" => {
      "ruby" => { "status" => "ok", "value" => true },
      "quint" => { "status" => "ok", "value" => false }
    }))
    assert_equal "disagree", mismatch.fetch("status")
    assert_equal "disagrees", mismatch.dig("oracles", "quint", "outcome")

    skip = P.evaluate_oracle_property(base.merge("oracles" => {
      "ruby" => { "status" => "ok", "value" => true },
      "quint" => { "status" => "skipped" }
    }))
    assert_equal "incomplete", skip.fetch("status")
    assert_equal "skipped", skip.dig("oracles", "quint", "outcome")
  end

  def test_oracles_reject_an_expectation_taken_from_a_compared_oracle
    assert_raises(P::InvalidOracleReport) do
      P.evaluate_oracle_property({
        "id" => "p", "expectation" => true, "expectation_source" => "ruby",
        "oracles" => { "ruby" => { "status" => "ok", "value" => true },
                       "quint" => { "status" => "ok", "value" => true } }
      })
    end
  end

  def test_oracles_detect_broken_oracle_converter_model_and_implementation
    %w[oracle converter model implementation].each do |broken|
      oracles = {
        "oracle" => { "kind" => "independent_spec", "status" => "ok", "value" => true },
        "implementation" => { "kind" => "implementation", "status" => "ok", "value" => true },
        "model" => { "kind" => "model", "status" => "ok", "value" => true },
        "converter" => { "kind" => "converter", "status" => "ok", "value" => true }
      }
      oracles[broken] = oracles.fetch(broken).merge("value" => false)
      report = P.evaluate_oracle_property({
        "id" => "p", "expectation" => true, "comparisons" => ["value"], "oracles" => oracles
      })
      assert_equal "disagree", report.fetch("status"), broken
      assert_equal "disagrees", report.dig("oracles", broken, "outcome"), broken
    end
  end

  def test_oracles_compare_expected_errors
    report = P.evaluate_oracle_property({
      "id" => "error", "expectation" => { "error" => "ArgumentError" }, "comparisons" => ["error"],
      "oracles" => {
        "ruby" => { "status" => "exception", "error_class" => "ArgumentError" },
        "quint" => { "status" => "exception", "error_class" => "RuntimeError" }
      }
    })
    assert_equal "agrees", report.dig("oracles", "ruby", "outcome")
    assert_equal "disagrees", report.dig("oracles", "quint", "outcome")
  end

  # -------------------------------------------------------------------
  # TEST-05 / #37: exploration minimization, promotion
  # -------------------------------------------------------------------

  def test_exploration_requires_action_and_value_minimization_and_replay
    counterexample = {
      "minimized" => true, "replay_status" => "reproduced",
      "actions" => [{ "type" => "approve", "request" => 1 }],
      "values" => { "request" => 1 },
      "replay" => { "status" => "reproduced", "property_sha256" => "a" * 64 },
      "minimization" => { "actions_removed" => 2, "values_rewritten" => 1, "reverified" => true }
    }
    report = P.exploration_report({ "method" => "bounded", "result" => "violation",
                                    "bounds" => { "depth" => 3 }, "counterexample" => counterexample })
    assert_equal "violation", report.fetch("status")
    assert_equal counterexample, report.fetch("counterexample")

    broken = counterexample.merge("values" => {})
    assert_raises(P::InvalidExplorationReport) do
      P.exploration_report({ "method" => "bounded", "result" => "violation", "bounds" => { "depth" => 3 },
                             "counterexample" => broken })
    end
    broken = counterexample.merge("replay" => { "status" => "failed", "property_sha256" => "a" * 64 })
    assert_raises(P::InvalidExplorationReport) do
      P.exploration_report({ "method" => "bounded", "result" => "violation", "bounds" => { "depth" => 3 },
                             "counterexample" => broken })
    end
  end

  def test_counterexample_minimization_reduces_actions_and_values_and_reverifies
    replay = lambda do |actions:, values:|
      violated = values.fetch("days") >= 5 ||
                 actions.any? { |action| action["type"] == "approve" && action.fetch("days", 0) >= 5 }
      { "status" => violated ? "violation" : "safe", "violation_signature" => "days>=5" }
    end
    minimized = P.minimize_counterexample(
      actions: [{ "type" => "reject" }, { "type" => "approve", "days" => 9 }, { "type" => "reject" }],
      values: { "days" => 9, "limit" => 10 },
      replay: replay, seed: 3,
      valid_values: ->(values) { values.fetch("days").between?(1, 10) && values.fetch("limit").between?(1, 10) }
    )
    assert_equal "minimized", minimized.fetch("status")
    assert_operator minimized.dig("minimization", "actions_removed"), :>, 0
    assert_operator minimized.dig("minimization", "values_rewritten"), :>, 0
    assert_equal true, minimized.dig("minimization", "reverified")
    assert_operator minimized.dig("values", "days"), :<, 9
    assert_equal "reproduced", minimized.dig("replay", "status")

    document = minimized.merge("replay" => minimized.fetch("replay").merge("property_sha256" => "a" * 64))
    report = P.exploration_report({ "method" => "bounded", "result" => "violation",
                                    "bounds" => { "depth" => 5 }, "counterexample" => document })
    assert_equal "violation", report.fetch("status")
    assert_equal true, report.dig("counterexample", "minimized")
  end

  def test_exploration_oracle_registration_reproduction_and_promotion
    Dir.mktmpdir do |directory|
      File.write(File.join(directory, "artifact.json"), "{\"ok\":true}\n")
      artifact = { "path" => "artifact.json", "sha256" => Digest::SHA256.file(File.join(directory, "artifact.json")).hexdigest }
      registry = P::ExplorationOracleRegistry.new(root: directory)
      registration = registry.register(
        "name" => "counterexample-1", "kind" => "violation",
        "property_sha256" => "a" * 64, "model_sha256" => "b" * 64,
        "artifact" => artifact,
        "replay" => { "command" => [RbConfig.ruby, "-e", "exit 1"], "expected_status" => "failed" }
      )
      assert_equal "registered", registration.fetch("status")
      reproduction = registry.reproduce(registration)
      assert_equal "reproduced", reproduction.fetch("status")
      assert_equal "failed", reproduction.fetch("observed_status")

      promotion = registry.promote(registration, fixture_path: "regression/counterexample.json")
      assert_equal "promoted", promotion.fetch("status")
      assert File.file?(File.join(directory, "regression/counterexample.json"))
      refute registry.promote(registration, fixture_path: "regression/counterexample.json").fetch("status") == "promoted"

      mismatch = registry.register(
        "name" => "wrong-expected", "kind" => "safe",
        "property_sha256" => "a" * 64, "model_sha256" => "b" * 64,
        "replay" => { "command" => [RbConfig.ruby, "-e", "exit 0"], "expected_status" => "failed" }
      )
      assert_equal "mismatch", registry.reproduce(mismatch).fetch("status")
      assert_equal "refused", registry.promote(mismatch, fixture_path: "regression/nope.json").fetch("status")
      assert_raises(P::ExplorationOracleRegistry::RegistrationError) do
        registry.register("name" => "bad", "kind" => "violation", "property_sha256" => "x", "model_sha256" => "b" * 64,
                          "replay" => { "command" => [RbConfig.ruby, "-e", "exit 1"] })
      end
    end
  end

  # -------------------------------------------------------------------
  # TEST-06 / #38: mutation catalog and cohort detection matrix
  # -------------------------------------------------------------------

  def test_mutation_catalog_requires_all_mutation_kinds
    mutants = P::REQUIRED_MUTATION_KINDS.map.with_index do |kind, index|
      { "id" => "m#{index}", "kind" => kind, "file" => "x.rb", "from" => "a", "to" => "b" }
    end
    catalog = P::MutationCatalog.expand("mutants" => mutants)
    assert_equal "complete", catalog.fetch("status")
    assert_empty catalog.dig("kind_coverage", "missing")

    partial = P::MutationCatalog.expand("mutants" => mutants.first(2))
    assert_equal "incomplete", partial.fetch("status")
    assert_includes partial.dig("kind_coverage", "missing"), "transaction"
    allowed = P::MutationCatalog.expand("mutants" => mutants.first(2),
                                       "allowed_missing_kinds" => P::REQUIRED_MUTATION_KINDS - mutants.first(2).map { |m| m["kind"] })
    assert_equal "complete", allowed.fetch("status")
    assert_raises(P::MutationCatalog::CatalogError) do
      P::MutationCatalog.expand("mutants" => [mutants.first.merge("kind" => "invented")])
    end
  end

  def test_mutation_catalog_expands_systematic_operators
    catalog = P::MutationCatalog.expand(
      "required_kinds" => ["boundary"],
      "operators" => [{
        "id_prefix" => "boundary", "kind" => "boundary", "file" => "calc.rb", "occurrences" => 1,
        "cohort" => "holdout",
        "pairs" => [{ "from" => "<", "to" => "<=" }, { "from" => ">", "to" => ">=" }]
      }]
    )
    assert_equal %w[boundary-1 boundary-2], catalog.fetch("mutants").map { |mutant| mutant.fetch("id") }
    assert catalog.fetch("mutants").all? { |mutant| mutant.fetch("cohort") == "holdout" }
  end

  def test_mutation_cohort_matrix_does_not_count_equivalent_or_environment_errors
    Dir.mktmpdir do |directory|
      File.write(File.join(directory, "auth.rb"), "module AuthFixture\n  def self.allowed?(actor, owner)\n    actor == owner\n  end\nend\n")
      File.write(File.join(directory, "normal.rb"), <<~RUBY)
        require "minitest/autorun"
        require_relative "auth"
        class AuthFixtureTest < Minitest::Test
          def test_owner
            assert AuthFixture.allowed?(1, 1)
          end

          def test_other
            refute AuthFixture.allowed?(2, 1)
          end
        end
      RUBY
      File.write(File.join(directory, "trivial.rb"), <<~RUBY)
        require "minitest/autorun"
        class TrivialTest < Minitest::Test
          def test_true
            assert true
          end
        end
      RUBY
      catalog = P::MutationCatalog.expand(
        "required_kinds" => ["authorization"],
        "mutants" => [
          { "id" => "auth-kill", "kind" => "authorization", "file" => "auth.rb", "from" => "actor == owner",
            "to" => "actor != owner", "cohort" => "known_defect" },
          { "id" => "auth-equiv", "kind" => "authorization", "file" => "auth.rb", "from" => "actor == owner",
            "to" => "(actor == owner)", "cohort" => "holdout", "equivalent" => true,
            "equivalence" => { "basis" => "reviewed_argument", "reviewer" => "neutral-review",
                               "rationale" => "parentheses do not change the predicate",
                               "reverified" => true,
                               "artifact" => { "path" => "leave_policy.md", "sha256" => "a" * 64 } } },
          { "id" => "auth-survive", "kind" => "authorization", "file" => "auth.rb", "from" => "actor == owner",
            "to" => "true", "cohort" => "holdout" }
        ]
      )
      cohort = P::MutationCohort.new(directory, timeout_seconds: 15).run(
        mutants: catalog.fetch("mutants"),
        methods: {
          "normal" => { "command" => [RbConfig.ruby, "normal.rb"], "adapter" => "minitest" },
          "trivial" => { "command" => [RbConfig.ruby, "trivial.rb"], "adapter" => "minitest" }
        }
      )
      assert_equal "killed", cohort.dig("detection_matrix", "normal", "auth-kill")
      assert_equal "survived", cohort.dig("detection_matrix", "trivial", "auth-kill")
      assert_equal "equivalent", cohort.fetch("mutants").find { |m| m["id"] == "auth-equiv" }.fetch("classification")
      refute cohort.fetch("mutants").find { |m| m["id"] == "auth-equiv" }.dig("methods", "trivial", "detected")
      assert_equal 1, cohort.dig("metrics", "cohorts", "known_defect", "detected")
      assert_equal 1.0, cohort.dig("metrics", "cohorts", "known_defect", "rate")
      assert_equal 1, cohort.dig("metrics", "cohorts", "holdout", "detected")
      assert_equal 2, cohort.dig("metrics", "cohorts", "holdout", "declared")
      assert_equal 1, cohort.dig("metrics", "cohorts", "holdout", "scored")
      assert_equal 1.0, cohort.dig("metrics", "cohorts", "holdout", "rate")
      assert_equal 2, cohort.dig("metrics", "methods", "normal", "detected")
      assert_equal 0, cohort.dig("metrics", "methods", "trivial", "detected")
      assert_equal "gaps", cohort.fetch("status")

      env = P::MutationCohort.new(directory, timeout_seconds: 5).run(
        mutants: [catalog.fetch("mutants").first],
        methods: { "missing" => { "command" => ["definitely-not-a-real-binary"], "adapter" => "generic" } }
      )
      assert_equal "environment_error", env.dig("mutants", 0, "classification")
      refute env.dig("mutants", 0, "methods", "missing", "detected")
      assert_equal "incomplete", env.fetch("status")
    end
  end
end
