# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "tmpdir"
require_relative "../lib/rails_formal/rspec_expectation_extractor"
require_relative "../tools/spec_workflow"

class RSpecMinitestExtendedExtractorTest < Minitest::Test
  REPO_ROOT = File.expand_path("..", __dir__)
  FIXTURE_DIR = File.join(REPO_ROOT, "test", "fixtures", "rspec_expectation_extractor")
  RSPEC_PATH = File.join(FIXTURE_DIR, "ledger_account_spec.rb")
  MINITEST_PATH = File.join(FIXTURE_DIR, "ledger_account_minitest.rb")
  INPUT_TYPES = { "balance_yen" => { "type" => "integer", "unit" => "JPY" } }.freeze
  REQUIRED_KEYS = %w[
    example_id expectation_id revision source_location source_digest
    setup input_types_and_units operation matcher expected_value observed_value
    state_and_side_effects preconditions stubs_and_mocks
    extraction_status execution_status
  ].freeze

  def test_minitest_example_ids_include_source_identity_not_only_basename
    Dir.mktmpdir("minitest-source-identity-") do |root|
      paths = %w[one two].map do |directory|
        path = File.join(root, directory, "same_test.rb")
        FileUtils.mkdir_p(File.dirname(path))
        klass = "Same#{directory.capitalize}Test"
        File.write(path, <<~RUBY)
          require "minitest/autorun"
          class #{klass} < Minitest::Test
            def test_same_name
              assert_equal true, true
            end
          end
        RUBY
        path
      end

      artifacts = paths.map do |path|
        RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path, repo_root: root)
      end
      assert artifacts.all? { |artifact| artifact.fetch("extractor_sha256").match?(/\A[0-9a-f]{64}\z/) }
      ids = artifacts.map { |artifact| artifact.fetch("expectations").fetch(0).fetch("example_id") }
      assert_equal 2, ids.uniq.length, ids.inspect
    end
  end

  def test_minitest_runtime_timeout_is_unknown_and_never_success
    Dir.mktmpdir("minitest-runtime-timeout-") do |dir|
      path = File.join(dir, "timeout_test.rb")
      File.write(path, <<~'RUBY')
        class TimeoutTest < Minitest::Test
          def test_waits_forever
            sleep 10
            assert_equal 1, 1
          end
        end
      RUBY

      previous_timeout = ENV["RAILS_FORMAL_RUNTIME_TIMEOUT_SECONDS"]
      ENV["RAILS_FORMAL_RUNTIME_TIMEOUT_SECONDS"] = "0.05"
      result = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path, repo_root: dir)
      assert_equal true, result.dig("runtime_probe", "timed_out"), result.inspect
      assert_equal false, result.dig("runtime_probe", "passed")
      assert_equal "unknown", result.fetch("expectations").first.fetch("execution_status")
      assert_equal "runtime observation timed out", result.fetch("expectations").first.fetch("unsupported_reason")
      refute_equal "passed", result.fetch("expectations").first.fetch("execution_status")
      assert_empty result.fetch("expectations").first.fetch("runtime_evidence")
    ensure
      previous_timeout.nil? ? ENV.delete("RAILS_FORMAL_RUNTIME_TIMEOUT_SECONDS") : ENV["RAILS_FORMAL_RUNTIME_TIMEOUT_SECONDS"] = previous_timeout
    end
  end

  def test_runtime_timeout_does_not_wait_for_a_descendant_holding_output_pipes
    Dir.mktmpdir("runtime-descendant-timeout-") do |dir|
      pid_path = File.join(dir, "descendant.pid")
      script = <<~RUBY
        opts = Gem.win_platform? ? {} : { pgroup: true }
        pid = Process.spawn(#{RbConfig.ruby.inspect}, "-e", "sleep 30", **opts)
        File.write(#{pid_path.inspect}, pid.to_s)
        sleep 30
      RUBY
      previous_timeout = ENV["RAILS_FORMAL_RUNTIME_TIMEOUT_SECONDS"]
      # Leave enough time for the Ruby child to start and record the descendant
      # PID before forcing the parent process group to time out.
      ENV["RAILS_FORMAL_RUNTIME_TIMEOUT_SECONDS"] = "0.5"
      started_at = Process.clock_gettime(Process::CLOCK_MONOTONIC)

      _stdout, _stderr, _status, timed_out = RailsFormal::RSpecExpectationExtractor.capture_runtime(
        {}, RbConfig.ruby, "-e", script, chdir: dir
      )

      elapsed = Process.clock_gettime(Process::CLOCK_MONOTONIC) - started_at
      assert_equal true, timed_out
      assert_operator elapsed, :<, 2.0
      refute_equal false, File.file?(pid_path)
    ensure
      if File.file?(pid_path)
        pid = Integer(File.read(pid_path))
        if Gem.win_platform?
          system("taskkill", "/PID", pid.to_s, "/T", "/F", out: File::NULL, err: File::NULL)
        else
          begin
            Process.kill("KILL", -pid)
          rescue Errno::ESRCH
            nil
          end
        end
      end
      previous_timeout.nil? ? ENV.delete("RAILS_FORMAL_RUNTIME_TIMEOUT_SECONDS") : ENV["RAILS_FORMAL_RUNTIME_TIMEOUT_SECONDS"] = previous_timeout
    end
  end

  def test_rspec_runtime_timeout_is_unknown_and_never_success
    Dir.mktmpdir("rspec-runtime-timeout-") do |dir|
      path = File.join(dir, "timeout_spec.rb")
      File.write(path, <<~'RUBY')
        class TimeoutRule
          def self.value = 1
        end
        RSpec.describe TimeoutRule do
          it "waits forever" do
            sleep 10
            expect(TimeoutRule.value).to eq(1)
          end
        end
      RUBY

      previous_timeout = ENV["RAILS_FORMAL_RUNTIME_TIMEOUT_SECONDS"]
      ENV["RAILS_FORMAL_RUNTIME_TIMEOUT_SECONDS"] = "0.05"
      result = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(
        spec_path: path, target_class: "TimeoutRule", target_method: "value", repo_root: REPO_ROOT
      )
      assert_equal true, result.dig("runtime_probe", "timed_out"), result.inspect
      assert_equal false, result.dig("runtime_probe", "observer_complete")
      assert_equal 0, result.dig("counts", "success")
      assert_equal false, result.dig("runtime_probe", "passed")
      assert_equal "unknown", result.fetch("expectations").first.fetch("execution_status")
      assert_equal "runtime observation timed out", result.fetch("expectations").first.fetch("unsupported_reason")
      refute_equal "passed", result.fetch("expectations").first.fetch("execution_status")
      assert_empty result.fetch("expectations").first.fetch("runtime_evidence")
    ensure
      previous_timeout.nil? ? ENV.delete("RAILS_FORMAL_RUNTIME_TIMEOUT_SECONDS") : ENV["RAILS_FORMAL_RUNTIME_TIMEOUT_SECONDS"] = previous_timeout
    end
  end

  def assert_work1_metadata_fields(exps)
    exps.each do |exp|
      REQUIRED_KEYS.each { |k| assert exp.key?(k), "missing required metadata key #{k} in #{exp['expectation_id']}" }
      assert_kind_of Array, exp["setup"], "setup must be an explicit array in #{exp['expectation_id']}"
      assert_kind_of Hash, exp["input_types_and_units"], "input_types_and_units must be an explicit hash in #{exp['expectation_id']}"
      assert_kind_of Array, exp["preconditions"], "preconditions must be an explicit array in #{exp['expectation_id']}"
      assert_kind_of Array, exp["stubs_and_mocks"], "stubs_and_mocks must be an explicit array in #{exp['expectation_id']}"
    end
  end

  def test_extracts_let_subject_before_shared_examples_change_raise_error_and_truthiness
    res = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(
      spec_path: RSPEC_PATH,
      repo_root: REPO_ROOT,
      input_types_and_units: INPUT_TYPES
    )

    assert_equal "rails_formal_rspec_expectation_ir", res["kind"]
    assert_equal "rspec", res["framework"]

    ctx = res.fetch("suite_context")
    assert_includes ctx["lets"].map { |l| l["name"] }, "initial_yen"
    assert_includes ctx["subjects"].map { |s| s["name"] }, "account"
    refute_empty ctx["before_hooks"]
    assert_includes ctx["shared_examples_defined"], "a non-negative balance invariant"
    assert_includes ctx["shared_examples_included"], "a non-negative balance invariant"

    exps = res.fetch("expectations")
    assert_work1_metadata_fields(exps)
    exps.each do |exp|
      assert_equal INPUT_TYPES, exp["input_types_and_units"], "input types must propagate to extended expectations"
    end

    shared_exp = exps.first
    assert_includes shared_exp["setup"].map { |s| s["kind"] }, "let"
    assert_includes shared_exp["setup"].map { |s| s["kind"] }, "subject"
    assert_includes shared_exp["setup"].map { |s| s["kind"] }, "before"

    change_exp = exps.find { |e| e.dig("matcher", "name") == "change" }
    refute_nil change_exp, "must extract block change matcher"
    assert_equal "extracted", change_exp["extraction_status"]
    assert_equal 200, change_exp.dig("matcher", "delta")
    assert_equal true, change_exp.dig("state_and_side_effects", "stateful_block")
    assert_includes change_exp["setup"].map { |s| s["name"] }, "initial_yen"
    assert_includes change_exp["setup"].map { |s| s["name"] }, "account"
    assert_equal [], change_exp["preconditions"]
    assert_equal [], change_exp["stubs_and_mocks"]

    raise_exp = exps.find { |e| e.dig("matcher", "name") == "raise_error" }
    refute_nil raise_exp, "must extract raise_error block matcher"
    assert_equal "extracted", raise_exp["extraction_status"]
    assert_equal "NeutralLedgerAccount::InsufficientFundsError", raise_exp["expected_value"]

    truthy_exp = exps.find { |e| e.dig("matcher", "name") == "be_truthy" }
    refute_nil truthy_exp, "must preserve Ruby truthiness matcher distinct from eq(true)"
    assert_equal "ruby_truthiness_not_strict_bool", truthy_exp.dig("matcher", "truthiness_semantics")

    nil_exp = exps.find { |e| e.dig("matcher", "name") == "eq" && e["expected_value"].nil? }
    refute_nil nil_exp, "must preserve nil expectation"
    assert_equal "passed", nil_exp["execution_status"]
  end

  def test_extracts_minitest_assertions_with_isolated_execution_and_stateful_sequence
    res = RailsFormal::RSpecExpectationExtractor.extract_minitest(
      test_path: MINITEST_PATH,
      repo_root: REPO_ROOT,
      input_types_and_units: INPUT_TYPES
    )

    assert_equal "rails_formal_rspec_expectation_ir", res["kind"]
    assert_equal "minitest", res["framework"]
    assert_equal true, res.dig("runtime_probe", "passed")
    trace_payload = res.dig("runtime_probe", "trace_payload")
    refute_includes JSON.generate(trace_payload), REPO_ROOT
    assert_equal Digest::SHA256.hexdigest(JSON.pretty_generate(trace_payload)), res.dig("runtime_probe", "trace_digest")
    refute_empty res.dig("suite_context", "setup_methods")

    exps = res.fetch("expectations")
    assert_equal 4, exps.length
    assert_work1_metadata_fields(exps)
    exps.each do |exp|
      assert_equal INPUT_TYPES, exp["input_types_and_units"], "input types must propagate to Minitest expectations"
      setup_method = exp["setup"].find { |s| s["kind"] == "setup_method" }
      refute_nil setup_method, "Minitest setup method must be recorded as setup metadata"
      assert_equal "setup", setup_method["name"]
      assert_equal "NeutralLedgerAccountMinitest", setup_method["class"]
      assert_equal [], exp["preconditions"]
      assert_equal [], exp["stubs_and_mocks"]
    end
    assert_equal %w[assert_equal refute_equal assert_nil assert_raises], exps.map { |e| e.dig("matcher", "name") }
    assert exps.all? { |e| e["extraction_status"] == "extracted" && e["execution_status"] == "passed" }
    # Multi-assertion method must preserve stateful sequence ordering rather than splitting into independent rows
    seq_exps = exps.select { |e| e["example_description"] == "test_deposit_and_withdraw_expectations" }
    assert_equal [1, 2, 3], seq_exps.map { |e| e["sequence_index_in_example"] }
    assert seq_exps.all? { |e| e.dig("state_and_side_effects", "preserves_sequential_state") == true }
  end

  def test_minitest_expectation_expressions_are_not_reported_as_extracted
    Dir.mktmpdir("minitest-dynamic-expected") do |dir|
      path = File.join(dir, "dynamic_expected_test.rb")
      File.write(path, <<~RUBY, encoding: "utf-8")
        require "minitest/autorun"

        class DynamicExpectedTest < Minitest::Test
          EXPECTED = 1
          EXPECTED_TEXT = "ok"
          EXPECTED_ERROR = RuntimeError
          EXPECTED_ERROR_ALIAS = EXPECTED_ERROR

          def test_dynamic_expectations
            expected_error = EXPECTED_ERROR
            assert_equal EXPECTED, 1
            assert_includes [1], EXPECTED
            assert_operator 1, :==, EXPECTED
            assert_raises expected_error do
              raise RuntimeError
            end
            assert_raises EXPECTED_ERROR do
              raise RuntimeError
            end
            assert_raises EXPECTED_ERROR_ALIAS do
              raise RuntimeError
            end
            assert_output(/\#{EXPECTED_TEXT}/) { print "ok" }
          end
        end

        class OtherExpectedScope
          EXPECTED_ERROR = ArgumentError
        end
      RUBY

      result = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path, repo_root: REPO_ROOT)
      rows = result.fetch("expectations")
      assert_equal true, result.dig("runtime_probe", "passed"), "the target Minitest cases are genuine passing examples"
      assert_equal 7, rows.length
      resolved_equality = rows.find { |row| row.dig("matcher", "name") == "assert_equal" }
      assert_equal "extracted", resolved_equality.fetch("extraction_status")
      assert_equal 1, resolved_equality.fetch("expected_value")
      assert_equal "source_bound_runtime_assertion_argument", resolved_equality.fetch("expected_value_source")
      assert_equal 1, resolved_equality.dig("runtime_evidence", 0, "expected_argument")
      trace_payload = result.dig("runtime_probe", "trace_payload")
      runtime_environment = result.dig("runtime_probe", "runtime_environment")
      assert_match(/\A[0-9a-f]{64}\z/, runtime_environment.fetch("ruby_executable_sha256"))
      assert_match(/\A[0-9a-f]{64}\z/, runtime_environment.fetch("observer_source_sha256"))
      assert_equal "ruby", runtime_environment.fetch("ruby_engine")
      assert_match(/\A\d+\.\d+/, runtime_environment.fetch("minitest_version"))
      assert_equal runtime_environment.fetch("minitest_version"),
        result.dig("runtime_probe", "trace_payload", "runtime_environment", "minitest_version")
      assert_equal "unchanged", result.dig("runtime_probe", "runtime_environment_status")
      assert SpecWorkflowCli.send(:minitest_runtime_trace_bindings_valid?, [resolved_equality], trace_payload)
      forged = Marshal.load(Marshal.dump(resolved_equality))
      forged["expected_value"] = 2
      refute SpecWorkflowCli.send(:minitest_runtime_trace_bindings_valid?, [forged], trace_payload)
      unresolved_rows = rows.reject do |row|
        row.dig("matcher", "name") == "assert_equal" ||
          (row.dig("matcher", "name") == "assert_raises" && row["expected_value"] == "RuntimeError")
      end
      unresolved_rows.each do |row|
        assert_equal "unsupported_expected_expression", row.fetch("extraction_status"), row.dig("matcher", "name")
        refute_equal "extracted", row.fetch("extraction_status")
        assert_match(/expected expression|literal/, row.fetch("unsupported_reason"))
      end
      alias_rows = rows.select { |row| row.dig("matcher", "name") == "assert_raises" && row["expected_value"] == "RuntimeError" }
      assert_equal 2, alias_rows.length
      assert alias_rows.all? { |row| row["extraction_status"] == "extracted" && row["execution_status"] == "passed" }
    end
  end

  def test_minitest_respond_to_assertions_keep_literal_methods_and_reject_dynamic_method_names
    Dir.mktmpdir("minitest-respond-to") do |dir|
      path = File.join(dir, "respond_to_test.rb")
      File.write(path, <<~RUBY, encoding: "utf-8")
        require "minitest/autorun"

        class RespondToTest < Minitest::Test
          def test_respond_to
            assert_respond_to "word", :upcase
            refute_respond_to "word", :missing
            method_name = :upcase
            assert_respond_to "word", method_name
          end
        end
      RUBY

      result = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path, repo_root: REPO_ROOT)
      rows = result.fetch("expectations")
      assert_equal true, result.dig("runtime_probe", "passed"), result.inspect
      assert_equal %w[assert_respond_to refute_respond_to assert_respond_to], rows.map { |row| row.dig("matcher", "name") }
      assert_equal %w[extracted extracted unsupported_expected_expression], rows.map { |row| row.fetch("extraction_status") }
      assert_equal %w[passed passed passed], rows.map { |row| row.fetch("execution_status") }
      assert_equal({ "type" => "symbol", "name" => "upcase" }, rows[0].fetch("expected_value"))
      assert_equal({ "type" => "symbol", "name" => "missing" }, rows[1].fetch("expected_value"))
    end
  end

  def test_minitest_equality_resolves_dynamic_expected_value_from_bound_runtime_assertion
    Dir.mktmpdir("minitest-runtime-bound-expected-value") do |dir|
      path = File.join(dir, "dynamic_expected_test.rb")
      File.write(path, <<~RUBY, encoding: "utf-8")
        require "minitest/autorun"

        class DynamicExpectedTest < Minitest::Test
          def test_runtime_resolved_expected_value
            expected = 2 + 3
            assert_equal expected, 5
          end
        end
      RUBY

      result = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path, repo_root: REPO_ROOT)
      row = result.fetch("expectations").fetch(0)
      assert_equal true, result.dig("runtime_probe", "passed"), result.inspect
      assert_equal "assert_equal", row.dig("matcher", "name")
      assert_equal "extracted", row.fetch("extraction_status")
      assert_equal "passed", row.fetch("execution_status")
      assert_equal 5, row.fetch("expected_value")
      assert_equal "source_bound_runtime_assertion_argument", row.fetch("expected_value_source")
      assert_equal 5, row.dig("runtime_evidence", 0, "expected_argument")
      assert_equal true, row.dig("runtime_evidence", 0, "expected_argument_serializable")
      assert_equal [true, nil], SpecWorkflowCli.send(:fresh_extractor_evidence?, result, source_path: path)
      missing_framework = result.reject { |key, _value| key == "framework" }
      assert_equal [false, "missing_extractor_framework"], SpecWorkflowCli.send(
        :fresh_extractor_evidence?, missing_framework, source_path: path
      )
      forged_artifact = Marshal.load(Marshal.dump(result))
      forged_artifact.fetch("expectations").first["expected_value"] = 6
      refute SpecWorkflowCli.send(:fresh_extractor_evidence?, forged_artifact, source_path: path).first
      forged_environment = Marshal.load(Marshal.dump(result))
      forged_environment.dig("runtime_probe", "runtime_environment")["ruby_description"] = "forged runtime"
      assert_equal [false, "minitest_runtime_environment_mismatch"], SpecWorkflowCli.send(
        :fresh_extractor_evidence?, forged_environment, source_path: path
      )
    end
  end

  def test_minitest_delta_and_epsilon_assertions_preserve_tolerance_and_unknowns
    Dir.mktmpdir("minitest-delta") do |dir|
      path = File.join(dir, "delta_test.rb")
      File.write(path, <<~RUBY, encoding: "utf-8")
        require "minitest/autorun"

        class DeltaTest < Minitest::Test
          def test_deltas
            assert_in_delta 10, 10.5, 0.5
            refute_in_delta 10, 12, 0.5
            assert_in_epsilon 100, 100.05, 0.001
            tolerance = 0.001
            assert_in_epsilon 100, 100.05, tolerance
          end
        end
      RUBY

      result = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path, repo_root: REPO_ROOT)
      rows = result.fetch("expectations")
      assert_equal true, result.dig("runtime_probe", "passed")
      assert_equal %w[assert_in_delta refute_in_delta assert_in_epsilon assert_in_epsilon], rows.map { |row| row.dig("matcher", "name") }
      assert_equal %w[extracted extracted extracted unsupported_expected_expression], rows.map { |row| row.fetch("extraction_status") }
      assert_equal %w[passed passed passed passed], rows.map { |row| row.fetch("execution_status") }
      assert_equal({ "comparison" => "absolute_delta", "value" => 10, "tolerance" => 0.5 }, rows[0].fetch("expected_value"))
      assert_equal({ "comparison" => "relative_delta", "value" => 100, "tolerance" => 0.001 }, rows[2].fetch("expected_value"))
    end
  end

  def test_minitest_assert_throws_records_literal_tag_and_runtime_value
    Dir.mktmpdir("minitest-throws") do |dir|
      path = File.join(dir, "throws_test.rb")
      File.write(path, <<~RUBY, encoding: "utf-8")
        require "minitest/autorun"

        class ThrowsTest < Minitest::Test
          def test_throws
            assert_throws(:finished) { throw :finished, 42 }
            tag = :finished
            assert_throws(tag) { throw :finished, 42 }
          end
        end
      RUBY

      result = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path, repo_root: REPO_ROOT)
      rows = result.fetch("expectations")
      assert_equal true, result.dig("runtime_probe", "passed")
      assert_equal %w[assert_throws assert_throws], rows.map { |row| row.dig("matcher", "name") }
      assert_equal %w[extracted unsupported_expected_expression], rows.map { |row| row.fetch("extraction_status") }
      assert_equal %w[passed passed], rows.map { |row| row.fetch("execution_status") }
      assert_equal({ "type" => "symbol", "name" => "finished" }, rows[0].fetch("expected_value"))
      assert_equal 42, rows[0].fetch("observed_value")
    end
  end

  def test_minitest_assert_throws_mismatch_keeps_expected_tag_and_failed_runtime
    Dir.mktmpdir("minitest-throws-mismatch") do |dir|
      path = File.join(dir, "throws_mismatch_test.rb")
      File.write(path, <<~RUBY, encoding: "utf-8")
        require "minitest/autorun"

        class ThrowsMismatchTest < Minitest::Test
          def test_wrong_tag
            assert_throws(:finished) { throw :other, 42 }
          end
        end
      RUBY

      result = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path, repo_root: REPO_ROOT)
      row = result.fetch("expectations").fetch(0)
      assert_equal "extracted", row.fetch("extraction_status")
      assert_equal({ "type" => "symbol", "name" => "finished" }, row.fetch("expected_value"))
      assert_equal "failed", row.fetch("execution_status")
      refute_equal "passed", row.fetch("execution_status")
      refute_equal true, result.dig("runtime_probe", "passed")
    end
  end

  def test_minitest_identity_assertions_record_expression_and_object_identity
    Dir.mktmpdir("minitest-identity") do |dir|
      path = File.join(dir, "identity_test.rb")
      File.write(path, <<~RUBY, encoding: "utf-8")
        require "minitest/autorun"

        class IdentityTest < Minitest::Test
          def test_identity
            shared = Object.new
            assert_same shared, shared
            left = Object.new
            right = Object.new
            refute_same left, right
          end
        end
      RUBY

      result = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path, repo_root: REPO_ROOT)
      rows = result.fetch("expectations")
      assert_equal true, result.dig("runtime_probe", "passed")
      assert_equal %w[assert_same refute_same], rows.map { |row| row.dig("matcher", "name") }
      assert_equal %w[extracted extracted], rows.map { |row| row.fetch("extraction_status") }
      assert_equal %w[passed passed], rows.map { |row| row.fetch("execution_status") }
      assert_equal [true, false], rows.map { |row| row.fetch("observed_identity_match") }
      assert_equal "shared", rows[0].dig("operation", "expected_expression")
      assert_equal "shared", rows[0].dig("operation", "actual_expression")
    end
  end

  def test_minitest_assert_raises_accepts_multiple_static_exception_classes
    Dir.mktmpdir("minitest-raises-multiple") do |dir|
      path = File.join(dir, "raises_multiple_test.rb")
      File.write(path, <<~RUBY, encoding: "utf-8")
        require "minitest/autorun"

        class RaisesMultipleTest < Minitest::Test
          def test_expected_exceptions
            assert_raises(ArgumentError, RuntimeError) { raise RuntimeError, "expected" }
            dynamic_class = RuntimeError
            assert_raises(ArgumentError, dynamic_class) { raise RuntimeError }
          end

          def test_exception_outside_multiple_expected_classes_fails
            assert_raises(ArgumentError, TypeError) { raise RuntimeError, "unexpected" }
          end
        end
      RUBY

      result = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path, repo_root: REPO_ROOT)
      rows = result.fetch("expectations")
      refute_equal true, result.dig("runtime_probe", "passed")
      assert_equal [["ArgumentError", "RuntimeError"], nil, ["ArgumentError", "TypeError"]], rows.map { |row| row["expected_value"] }
      assert_equal %w[extracted unsupported_expected_expression extracted], rows.map { |row| row.fetch("extraction_status") }
      assert_equal %w[passed passed failed], rows.map { |row| row.fetch("execution_status") }
      assert_equal "RuntimeError", rows.first.fetch("observed_value")
    end
  end

  def test_integer_constant_arithmetic_is_extracted_without_evaluating_ruby_code
    literal = ->(source) { Prism.parse(source).value.statements.body.fetch(0) }

    assert_equal [true, 1_000_000_000_000], RailsFormal::RSpecExpectationExtractor.extract_literal(literal.call("10 ** 12"))
    assert_equal [true, 18], RailsFormal::RSpecExpectationExtractor.extract_literal(literal.call("2 * 10 - 2"))
    assert_equal false, RailsFormal::RSpecExpectationExtractor.extract_literal(literal.call("10 ** 10000")).first
    assert_equal false, RailsFormal::RSpecExpectationExtractor.extract_literal(literal.call("dangerous_call() + 1")).first
  end

  def test_extended_mock_metadata_and_explicit_unsupported_metadata_are_recorded
    Dir.mktmpdir("rspec-extended-metadata") do |dir|
      spec = File.join(dir, "metadata_spec.rb")
      File.write(spec, <<~RUBY, encoding: "utf-8")
        RSpec.describe "extended metadata" do
          it "records mock dependency as precondition" do
            target = Struct.new(:value).new(1)
            allow(target).to receive(:value).and_return(1)
            expect(target.value).to eq(1)
          end

          it "keeps metadata explicit on unsupported matcher" do
            expect(1).to satisfy { |value| value == 1 }
          end
        end

        RSpec.describe "extended scoped metadata" do
          before do
            @scoped = 1
          end

          it "keeps setup scoped to its own describe" do
            expect(@scoped).to eq(1)
          end
        end

        RSpec.describe "extended without setup" do
          it "keeps explicit empty setup" do
            expect(1).to eq(1)
          end
        end
      RUBY

      res = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(
        spec_path: spec,
        repo_root: REPO_ROOT,
        input_types_and_units: INPUT_TYPES
      )
      exps = res.fetch("expectations")
      assert_equal 4, exps.length
      assert_work1_metadata_fields(exps)

      mock_exp = exps.find { |e| e["example_description"].include?("mock dependency") }
      refute_nil mock_exp
      assert_includes mock_exp["stubs_and_mocks"].map { |m| m["kind"] }, "allow"
      assert_includes mock_exp["stubs_and_mocks"].map { |m| m["kind"] }, "receive"
      assert mock_exp["preconditions"].any? { |p| p.start_with?("mock_dependency:allow@L") },
             "mock dependency must be recorded as an assumption/precondition"
      assert_includes mock_exp["setup"].map { |s| s["kind"] }, "local_setup"
      assert_equal INPUT_TYPES, mock_exp["input_types_and_units"]

      unsup = exps.find { |e| e["example_description"].include?("unsupported matcher") }
      refute_nil unsup
      assert_equal "unsupported_matcher", unsup["extraction_status"]
      refute_empty unsup["unsupported_reason"].to_s
      assert_equal [], unsup["setup"], "no setup statement exists in this example"
      assert_equal [], unsup["preconditions"], "mock metadata must not leak across examples"
      assert_equal [], unsup["stubs_and_mocks"], "stub metadata must not leak across examples"
      assert_equal INPUT_TYPES, unsup["input_types_and_units"]

      scoped = exps.find { |e| e["example_description"].include?("keeps setup scoped") }
      refute_nil scoped
      assert_includes scoped["setup"].map { |s| s["kind"] }, "before", "describe-scoped before hook must be recorded"
      assert_equal "extracted", scoped["extraction_status"]

      no_setup = exps.find { |e| e["example_description"].include?("explicit empty setup") }
      refute_nil no_setup
      assert_equal [], no_setup["setup"], "setup from another describe must not leak into an unrelated describe"
      assert_equal "extracted", no_setup["extraction_status"]
    end
  end

  def test_minitest_setup_and_stub_metadata_are_derived_without_cross_class_leakage
    Dir.mktmpdir("minitest-metadata") do |dir|
      test_path = File.join(dir, "metadata_minitest.rb")
      File.write(test_path, <<~RUBY, encoding: "utf-8")
        # frozen_string_literal: true
        require "minitest/autorun"
        require "minitest/mock"

        class StubMetadataMinitest < Minitest::Test
          def setup
            @value = 1
          end

          def test_stub_metadata
            local_value = 2
            @value.stub(:to_s, "stubbed") do
              assert_equal "stubbed", @value.to_s
            end
          end

          def test_plain_metadata
            assert_equal 2, 1 + 1
          end
        end

        class NoSetupMetadataMinitest < Minitest::Test
          def test_without_setup
            assert_equal 3, 1 + 2
          end
        end
      RUBY

      res = RailsFormal::RSpecExpectationExtractor.extract_minitest(
        test_path: test_path,
        repo_root: REPO_ROOT
      )
      exps = res.fetch("expectations")
      assert_equal 3, exps.length
      assert_work1_metadata_fields(exps)
      assert exps.all? { |e| e["input_types_and_units"] == {} }, "missing input types must stay explicit empty"

      stub_exp = exps.find { |e| e["example_description"] == "test_stub_metadata" }
      refute_nil stub_exp
      assert_includes stub_exp["stubs_and_mocks"].map { |m| m["kind"] }, "stub"
      assert stub_exp["preconditions"].any? { |p| p.start_with?("mock_dependency:stub@L") }
      assert_includes stub_exp["setup"].map { |s| s["kind"] }, "setup_method"
      assert_includes stub_exp["setup"].map { |s| s["kind"] }, "local_setup"
      assert_includes stub_exp["setup"].map { |s| s["excerpt"] }, "local_value = 2"

      plain_exp = exps.find { |e| e["example_description"] == "test_plain_metadata" }
      refute_nil plain_exp
      assert_equal [], plain_exp["preconditions"]
      assert_equal [], plain_exp["stubs_and_mocks"]
      assert_equal ["setup"], plain_exp["setup"].map { |s| s["name"] }

      no_setup_exp = exps.find { |e| e["example_description"] == "test_without_setup" }
      refute_nil no_setup_exp
      assert_equal [], no_setup_exp["setup"], "setup metadata must not leak from another test class"
      assert_equal [], no_setup_exp["preconditions"]
      assert_equal [], no_setup_exp["stubs_and_mocks"]
    end
  end
  def test_messages_are_not_operands_and_same_named_tests_remain_separate
    Dir.mktmpdir do |dir|
      path = File.join(dir, "messages_test.rb")
      File.write(path, <<~RUBY)
        require "minitest/autorun"
        class FirstTest < Minitest::Test
          def test_value
            assert_equal 3, 1 + 2, "sum"
            refute_nil 42, "present"
          end
        end
        class SecondTest < Minitest::Test
          def test_value
            skip "unavailable"
            assert_nil 5, "missing"
          end
        end
      RUBY
      rows = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path).fetch("expectations")
      assert_equal ["1 + 2", "42", "5"], rows.map { |row| row.dig("operation", "raw") }
      assert_equal [3, 42, nil], rows.map { |row| row["observed_value"] }
      assert_equal %w[passed passed skipped], rows.map { |row| row["execution_status"] }
    end
  end

  def test_truthiness_preserves_ruby_values_and_ignores_minitest_internal_assertions
    Dir.mktmpdir do |dir|
      path = File.join(dir, "truthiness_test.rb")
      File.write(path, <<~RUBY)
        require "minitest/autorun"
        class TruthTest < Minitest::Test
          def test_values
            assert 0, "zero is truthy"
            refute nil, "nil is falsey"
            assert_equal true, 10.positive?
            refute_equal false, 42
            assert_nil nil
            refute_nil false
            refute 0
          end
        end
      RUBY
      doc = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path)
      rows = doc.fetch("expectations")
      assert_equal %w[assert refute assert_equal refute_equal assert_nil refute_nil refute], rows.map { |r| r.dig("matcher", "name") }
      assert_equal [0, nil, true, 42, nil, false, 0], rows.map { |r| r["observed_value"] }
      assert_equal [1] * 7, rows.map { |r| r.fetch("runtime_evidence").size }
      assert_equal [true, true], rows.first(2).map { |r| r["expected_value"] }
      assert_equal %w[to not_to], rows.first(2).map { |r| r.dig("matcher", "polarity") }
      assert_equal "failed", rows.last["execution_status"]
      assert_equal 6, doc.dig("counts", "success")
    end
  end

  def test_rspec_be_falsy_is_extracted_with_ruby_falsey_semantics
    Dir.mktmpdir do |dir|
      path = File.join(dir, "falsy_spec.rb")
      File.write(path, <<~'RUBY')
        RSpec.describe "falsey aliases" do
          it("accepts nil as falsey") { expect(nil).to be_falsy }
          it("accepts false as falsey") { expect(false).to be_falsy }
          it("rejects zero as falsey") { expect(0).not_to be_falsy }
          it("rejects empty string as falsey") { expect("").not_to be_falsy }
          it("fails when zero is required to be falsey") { expect(0).to be_falsy }
        end
      RUBY

      result = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(spec_path: path, repo_root: REPO_ROOT)
      rows = result.fetch("expectations")
      assert_equal Array.new(5, "be_falsy"), rows.map { |row| row.dig("matcher", "name") }
      assert_equal Array.new(5, "extracted"), rows.map { |row| row.fetch("extraction_status") }
      assert_equal Array.new(5, "ruby_truthiness_not_strict_bool"),
                   rows.map { |row| row.dig("matcher", "truthiness_semantics") }
      assert_equal [nil, false, 0, "", 0], rows.map { |row| row.fetch("observed_value") }
      assert_equal %w[passed passed passed passed failed], rows.map { |row| row.fetch("execution_status") }
      assert_equal "not_to", rows[2].dig("matcher", "polarity")
      assert_equal "not_to", rows[3].dig("matcher", "polarity")
    end
  end

  def test_minitest_output_assertions_are_extracted_with_runtime_streams
    Dir.mktmpdir do |dir|
      path = File.join(dir, "unsupported_assertions_test.rb")
      File.write(path, <<~RUBY)
        require "minitest/autorun"
        class UnsupportedAssertionsTest < Minitest::Test
          def test_output_and_predicate
            assert_output("marker\\n", /warning/) { puts "marker"; warn "warning" }
            assert_silent { }
            refute_predicate([1], :empty?)
          end
        end
      RUBY

      result = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path)
      expectations = result.fetch("expectations")
      assert_equal %w[assert_output assert_silent refute_predicate], expectations.map { |row| row.dig("matcher", "name") }
      assert_equal ["extracted", "extracted", "extracted"], expectations.map { |row| row["extraction_status"] }
      assert_equal [true, true, true], expectations.map { |row| row.dig("matcher", "supported") }
      assert_equal({ "stdout" => "marker\n", "stderr" => "/warning/" }, expectations.first["expected_value"])
      assert_equal({ "stdout" => "marker\n", "stderr" => "warning\n" }, expectations.first["observed_value"])
      assert_equal 1, expectations.first.fetch("runtime_evidence").length
      assert_equal({ "stdout" => "", "stderr" => "" }, expectations[1]["observed_value"])
      assert_equal true, result.dig("runtime_probe", "passed")
      assert_equal 0, result.dig("counts", "unsupported_matcher")
      assert_equal 3, result.dig("counts", "success")
    end
  end

  def test_minitest_assert_output_keeps_failed_output_as_a_runtime_counterexample
    Dir.mktmpdir do |dir|
      path = File.join(dir, "failed_output_test.rb")
      File.write(path, <<~RUBY)
        require "minitest/autorun"
        class FailedOutputTest < Minitest::Test
          def test_wrong_output
            assert_output("expected\\n") { print "actual\\n" }
          end
        end
      RUBY

      result = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path)
      expectation = result.fetch("expectations").fetch(0)
      assert_equal "extracted", expectation.fetch("extraction_status")
      assert_equal "failed", expectation.fetch("execution_status")
      assert_equal({ "stdout" => "expected\n", "stderr" => nil }, expectation.fetch("expected_value"))
      assert_equal({ "stdout" => "actual\n", "stderr" => "" }, expectation.fetch("observed_value"))
      assert_equal true, expectation.fetch("observation_differs_from_expectation")
      assert_equal false, result.dig("runtime_probe", "passed")
    end
  end

  def test_top_level_unless_assertion_in_unexecuted_branch_is_not_counted_as_passed
    Dir.mktmpdir do |dir|
      path = File.join(dir, "script_unreached_unless.rb")
      File.write(path, <<~RUBY)
        if false
          raise "should be skipped" unless 200 == 200
        end
      RUBY

      result = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path)
      expectation = result.fetch("expectations").fetch(0)
      assert_equal "unless_equal", expectation.dig("matcher", "name")
      refute_equal "passed", expectation.fetch("execution_status")
      assert_equal "not_reached", expectation.fetch("execution_status")
      assert_empty expectation.fetch("runtime_evidence")
      assert_equal 0, result.dig("counts", "success")
      assert_equal 1, result.dig("counts", "not_reached")
    end
  end

  def test_top_level_minitest_output_assertion_captures_runtime_streams
    Dir.mktmpdir do |dir|
      path = File.join(dir, "script_output.rb")
      File.write(path, <<~RUBY)
        require "minitest"
        include Minitest::Assertions
        def assertions = (@assertions ||= 0)
        def assertions=(value)
          @assertions = value
        end
        assert_output("script\\n") { print "script\\n" }
        assert_silent { }
      RUBY

      result = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path)
      expectations = result.fetch("expectations")
      assert_equal %w[assert_output assert_silent], expectations.map { |row| row.dig("matcher", "name") }
      assert_equal %w[extracted extracted], expectations.map { |row| row.fetch("extraction_status") }
      assert_equal %w[passed passed], expectations.map { |row| row.fetch("execution_status") }
      assert_equal({ "stdout" => "script\n", "stderr" => nil }, expectations[0].fetch("expected_value"))
      assert_equal({ "stdout" => "script\n", "stderr" => "" }, expectations[0].fetch("observed_value"))
      assert_equal({ "stdout" => "", "stderr" => "" }, expectations[1].fetch("observed_value"))
      assert_equal [1, 1], expectations.map { |row| row.fetch("runtime_evidence").length }
      assert_equal 2, result.dig("counts", "success")
    end
  end

  def test_top_level_minitest_path_assertions_capture_runtime_evidence
    Dir.mktmpdir do |dir|
      present_path = File.join(dir, "script-present.txt")
      missing_path = File.join(dir, "script-missing.txt")
      File.write(present_path, "present")
      path = File.join(dir, "script_path_assertions.rb")
      File.write(path, <<~RUBY)
        require "minitest"
        include Minitest::Assertions
        def assertions = (@assertions ||= 0)
        def assertions=(value)
          @assertions = value
        end
        assert_path_exists #{present_path.dump}
        refute_path_exists #{missing_path.dump}
      RUBY

      result = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path)
      rows = result.fetch("expectations")
      assert_equal %w[assert_path_exists refute_path_exists], rows.map { |row| row.dig("matcher", "name") }
      assert_equal %w[passed passed], rows.map { |row| row.fetch("execution_status") }, JSON.pretty_generate(rows)
      assert_equal [present_path, missing_path], rows.map { |row| row.dig("operation", "path") }
      assert_equal [true, true], rows.map { |row| row.fetch("expected_value") }
      assert_equal %w[to not_to], rows.map { |row| row.dig("matcher", "polarity") }
      assert_equal 2, rows.sum { |row| row.fetch("runtime_evidence").length }
      assert_equal 2, result.dig("counts", "success")
    end
  end

  def test_top_level_minitest_predicate_assertions_capture_runtime_evidence
    Dir.mktmpdir do |dir|
      path = File.join(dir, "script_predicate_assertions.rb")
      File.write(path, <<~RUBY)
        require "minitest"
        include Minitest::Assertions
        def assertions = (@assertions ||= 0)
        def assertions=(value)
          @assertions = value
        end
        assert_predicate 2, :positive?
        refute_predicate 0, :positive?
        refute_predicate 2, :negative?
        assert_predicate 0, :positive?
      RUBY

      result = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path)
      rows = result.fetch("expectations")
      assert_equal %w[assert_predicate refute_predicate refute_predicate assert_predicate], rows.map { |row| row.dig("matcher", "name") }
      assert_equal %w[passed passed passed failed], rows.map { |row| row.fetch("execution_status") }, JSON.pretty_generate(rows)
      assert_equal %w[positive? positive? negative? positive?], rows.map { |row| row.dig("matcher", "operator") }
      assert_equal %w[to not_to not_to to], rows.map { |row| row.dig("matcher", "polarity") }
      assert_equal [true, true, true, true], rows.map { |row| row.fetch("expected_value") }
      assert_equal 4, rows.sum { |row| row.fetch("runtime_evidence").length }
      assert_equal 3, result.dig("counts", "success")
      assert_equal 1, result.dig("counts", "failed")
    end
  end

  def test_top_level_minitest_output_mismatch_is_runtime_failure
    Dir.mktmpdir do |dir|
      path = File.join(dir, "script_output_failure.rb")
      File.write(path, <<~RUBY)
        require "minitest"
        include Minitest::Assertions
        def assertions = (@assertions ||= 0)
        def assertions=(value)
          @assertions = value
        end
        assert_output("expected\\n") { print "actual\\n" }
      RUBY

      result = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path)
      expectation = result.fetch("expectations").fetch(0)
      assert_equal "extracted", expectation.fetch("extraction_status")
      assert_equal "failed", expectation.fetch("execution_status")
      assert_equal({ "stdout" => "expected\n", "stderr" => nil }, expectation.fetch("expected_value"))
      assert_equal({ "stdout" => "actual\n", "stderr" => "" }, expectation.fetch("observed_value"))
      assert_equal true, expectation.fetch("observation_differs_from_expectation")
      assert_equal false, result.dig("runtime_probe", "passed")
    end
  end

  def test_top_level_minitest_assert_silent_rejects_output
    Dir.mktmpdir do |dir|
      path = File.join(dir, "script_silent_failure.rb")
      File.write(path, <<~RUBY)
        require "minitest"
        include Minitest::Assertions
        def assertions = (@assertions ||= 0)
        def assertions=(value)
          @assertions = value
        end
        assert_silent { print "unexpected\\n" }
      RUBY

      result = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path)
      expectation = result.fetch("expectations").fetch(0)
      assert_equal "assert_silent", expectation.dig("matcher", "name")
      assert_equal "extracted", expectation.fetch("extraction_status")
      assert_equal "failed", expectation.fetch("execution_status")
      assert_equal({ "stdout" => "", "stderr" => "" }, expectation.fetch("expected_value"))
      assert_equal({ "stdout" => "unexpected\n", "stderr" => "" }, expectation.fetch("observed_value"))
      assert_equal false, result.dig("runtime_probe", "passed")
    end
  end

  def test_minitest_spec_equality_expectations_are_observed_and_other_matchers_stay_unsupported
    Dir.mktmpdir do |dir|
      path = File.join(dir, "minitest_spec_expectations_test.rb")
      File.write(path, <<~RUBY)
        require "minitest/autorun"
        require "minitest/spec"

        describe "Spec expectations" do
          it "checks equality and inequality" do
            _(5).must_equal 5
            _(5).wont_equal 7
            _([]).must_be_empty
            _([2]).must_include 2
            _(nil).must_be_nil
            _(5).must_be_kind_of Integer
            _(5).must_be :<, 6
            _([1]).must_respond_to :length
            _("alpha").must_match(/alp/)
            dynamic_expected = 4
            _(4).must_equal dynamic_expected
            assert_equal 3, 1 + 2
          end
        end
      RUBY

      result = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path)
      rows = result.fetch("expectations")
      assert_equal %w[must_equal wont_equal must_be_empty must_include must_be_nil must_be_kind_of must_be must_respond_to must_match must_equal assert_equal], rows.map { |row| row.dig("matcher", "name") }
      assert_equal %w[extracted extracted extracted extracted extracted extracted extracted extracted extracted unsupported_expected_expression extracted], rows.map { |row| row["extraction_status"] }
      assert_equal [5, 5, [], [2], nil, 5, 5, [1], "alpha", 4, 3], rows.map { |row| row["observed_value"] }
      assert_equal [5, 7, true, 2, nil, "Integer", 6, { "type" => "symbol", "name" => "length" }, "/alp/", "dynamic_expected", 3], rows.map { |row| row["expected_value"] }
      assert_equal Array.new(11, "passed"), rows.map { |row| row["execution_status"] }
      assert_equal %w[to not_to to to to to to to to to to], rows.map { |row| row.dig("matcher", "polarity") }
      assert rows.all? { |row| row.fetch("runtime_evidence").one? }
      assert_equal 10, result.dig("counts", "success")
      assert_equal 0, result.dig("counts", "unsupported_matcher")
    end
  end

  def test_unknown_minitest_spec_matcher_is_preserved_as_unsupported_and_not_successful
    Dir.mktmpdir do |dir|
      path = File.join(dir, "unknown_spec_matcher_test.rb")
      File.write(path, <<~'RUBY')
        require "minitest/autorun"
        require "minitest/spec"
        class Minitest::Expectation
          def must_be_bespoke(value)
            value == target
          end
        end
        describe "unknown matcher" do
          it "runs without a registered assertion observer" do
            _(5).must_be_bespoke(5)
          end
        end
      RUBY

      result = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path, repo_root: REPO_ROOT)
      expectation = result.fetch("expectations").fetch(0)

      assert_equal "must_be_bespoke", expectation.dig("matcher", "name")
      assert_equal false, expectation.dig("matcher", "supported")
      assert_equal "unsupported_matcher", expectation.fetch("extraction_status")
      assert_equal "unknown", expectation.fetch("execution_status")
      assert_equal true, expectation.fetch("hypothesis_only")
      assert_empty expectation.fetch("runtime_evidence")
      assert_equal 0, result.dig("counts", "success")
    end
  end

  def test_minitest_spec_failed_equality_keeps_the_runtime_counterexample
    Dir.mktmpdir do |dir|
      path = File.join(dir, "minitest_spec_failed_expectation_test.rb")
      File.write(path, <<~RUBY)
        require "minitest/autorun"
        require "minitest/spec"

        describe "Spec failure" do
          it "preserves the mismatching values" do
            _(5).must_equal 6
          end
        end
      RUBY

      result = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path)
      row = result.fetch("expectations").fetch(0)
      assert_equal false, result.dig("runtime_probe", "passed")
      assert_equal 5, row.fetch("observed_value")
      assert_equal 6, row.fetch("expected_value")
      assert_equal "failed", row.fetch("execution_status")
      assert_equal true, row.fetch("observation_differs_from_expectation")
      assert_equal "extracted", row.fetch("extraction_status")
      refute_empty row.fetch("runtime_evidence")
      assert_equal "must_equal", row.dig("matcher", "name")
    end
  end

  def test_minitest_spec_must_raise_records_expected_and_observed_exception_classes
    Dir.mktmpdir do |dir|
      path = File.join(dir, "minitest_spec_must_raise_test.rb")
      File.write(path, <<~RUBY)
        require "minitest/autorun"
        require "minitest/spec"

        describe "exception expectations" do
          it "captures the raised exception class" do
            _ { raise TypeError, "expected type" }.must_raise TypeError
          end

          it "keeps a class mismatch as a failed observation" do
            _ { raise ArgumentError, "different type" }.must_raise TypeError
          end
        end
      RUBY

      result = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path)
      rows = result.fetch("expectations")
      assert_equal 2, rows.length
      assert_equal ["TypeError", "TypeError"], rows.map { |row| row.fetch("expected_value") }
      assert_equal "TypeError", rows.first.fetch("observed_value")
      assert_equal "ArgumentError", rows.last.fetch("observed_exception")
      assert_equal "different type", rows.last.fetch("observed_exception_message")
      assert_equal "ArgumentError", rows.last.fetch("runtime_evidence").first.fetch("raised_exception_class")
      assert_equal "different type", rows.last.fetch("runtime_evidence").first.fetch("raised_exception_message")
      assert_equal %w[passed failed], rows.map { |row| row.fetch("execution_status") }
      assert_equal [false, true], rows.map { |row| row.fetch("observation_differs_from_expectation") }
      assert rows.all? { |row| row.fetch("extraction_status") == "extracted" }
      assert rows.all? { |row| row.fetch("runtime_evidence").one? }
    end
  end

  def test_minitest_spec_must_throw_preserves_symbol_and_caught_value
    Dir.mktmpdir do |dir|
      path = File.join(dir, "minitest_spec_must_throw_test.rb")
      File.write(path, <<~RUBY)
        require "minitest/autorun"
        require "minitest/spec"

        describe "throw expectations" do
          it "captures the symbol and caught value" do
            _ { throw :finished, 42 }.must_throw :finished
          end
        end
      RUBY

      result = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path)
      row = result.fetch("expectations").fetch(0)
      assert_equal "must_throw", row.dig("matcher", "name")
      assert_equal "extracted", row.fetch("extraction_status")
      assert_equal({ "type" => "symbol", "name" => "finished" }, row.fetch("expected_value"))
      assert_equal 42, row.fetch("observed_value")
      assert_equal "passed", row.fetch("execution_status")
      assert_equal 1, row.fetch("runtime_evidence").length
    end
  end

  def test_minitest_spec_must_be_silent_records_assertion_result
    Dir.mktmpdir do |dir|
      path = File.join(dir, "minitest_spec_must_be_silent_test.rb")
      File.write(path, <<~RUBY)
        require "minitest/autorun"
        require "minitest/spec"

        describe "silence expectations" do
          it "passes for a quiet block" do
            _ { 1 + 1 }.must_be_silent
          end

          it "fails for visible output" do
            _ { puts "visible" }.must_be_silent
          end
        end
      RUBY

      result = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path)
      rows = result.fetch("expectations")
      assert_equal 2, rows.length
      assert rows.all? { |row| row.fetch("extraction_status") == "extracted" }
      assert_equal [true, true], rows.map { |row| row.fetch("expected_value") }
      assert_equal [true, nil], rows.map { |row| row["observed_value"] }
      assert_equal %w[passed failed], rows.map { |row| row.fetch("execution_status") }
      assert_equal [false, true], rows.map { |row| row.fetch("observation_differs_from_expectation") }
      assert rows.all? { |row| row.fetch("runtime_evidence").one? }
    end
  end

  def test_minitest_spec_must_output_records_expected_and_captured_streams
    Dir.mktmpdir do |dir|
      path = File.join(dir, "minitest_spec_must_output_test.rb")
      File.write(path, <<~RUBY)
        require "minitest/autorun"
        require "minitest/spec"

        describe "output expectations" do
          it "captures matching stdout and stderr" do
            _ { puts "ready"; warn "notice" }.must_output(/^ready\\n$/, "notice\\n")
          end

          it "preserves output that violates the expectation" do
            _ { print "wrong" }.must_output "right"
          end
        end
      RUBY

      result = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path)
      rows = result.fetch("expectations")
      assert_equal 2, rows.length
      assert rows.all? { |row| row.fetch("extraction_status") == "extracted" }
      assert_equal [
        { "stdout" => { "type" => "regexp", "pattern" => "/^ready\\n$/" }, "stderr" => "notice\n" },
        { "stdout" => "right", "stderr" => nil }
      ], rows.map { |row| row.fetch("expected_value") }
      assert_equal [true, nil], rows.map { |row| row["observed_value"] }
      assert_equal [
        { "stdout" => "ready\n", "stderr" => "notice\n" },
        { "stdout" => "wrong", "stderr" => "" }
      ], rows.map { |row| row.fetch("observed_output") }
      assert_equal %w[passed failed], rows.map { |row| row.fetch("execution_status") }
      assert rows.all? { |row| row.fetch("runtime_evidence").one? }
    end
  end

  def test_minitest_spec_numeric_tolerance_and_identity_matchers_are_distinguished
    Dir.mktmpdir do |dir|
      path = File.join(dir, "minitest_spec_numeric_and_identity_test.rb")
      File.write(path, <<~RUBY)
        require "minitest/autorun"
        require "minitest/spec"

        describe "numeric and identity expectations" do
          it "accepts a value within absolute delta" do
            _(1.02).must_be_close_to 1.0, 0.03
          end

          it "accepts a value within relative epsilon" do
            _(101.0).must_be_within_epsilon 100.0, 0.02
          end

          it "preserves object identity semantics" do
            _(42).must_be_same_as 42
            _("value").must_be_same_as "value"
          end

          it "supports allowlisted predicate operators" do
            _([]).must_be :empty?
            _([1]).wont_be :empty?
          end

          it "keeps a false predicate assertion failed" do
            _([]).wont_be :empty?
          end
        end
      RUBY

      result = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path)
      rows = result.fetch("expectations")
      assert_equal %w[must_be_close_to must_be_within_epsilon must_be_same_as must_be_same_as must_be wont_be wont_be], rows.map { |row| row.dig("matcher", "name") }
      assert rows.all? { |row| row.fetch("extraction_status") == "extracted" }
      assert_equal [
        { "comparison" => "absolute_delta", "value" => 1.0, "tolerance" => 0.03 },
        { "comparison" => "relative_delta", "value" => 100.0, "tolerance" => 0.02 },
        { "comparison" => "identity", "value" => 42 },
        { "comparison" => "identity", "value" => "value" },
        true,
        true,
        true
      ], rows.map { |row| row.fetch("expected_value") }
      assert_equal [1.02, 101.0, 42, "value", [], [1], []], rows.map { |row| row.fetch("observed_value") }
      assert_equal %w[passed passed passed failed passed passed failed], rows.map { |row| row.fetch("execution_status") }
    end
  end

  def test_minitest_spec_pattern_match_records_only_simple_literal_patterns
    Dir.mktmpdir do |dir|
      path = File.join(dir, "minitest_spec_pattern_match_test.rb")
      File.write(path, <<~RUBY)
        require "minitest/autorun"
        require "minitest/spec"

        describe "pattern expectations" do
          it "accepts the simple array pattern" do
            _ { [1, 2] => [Integer, 2] }.must_pattern_match
          end

          it "keeps pattern mismatch as a failed runtime result" do
            _ { [1, 3] => [Integer, 2] }.must_pattern_match
          end

          it "accepts a negative pattern assertion" do
            _ { [1, 3] => [Integer, 2] }.wont_pattern_match
          end

          it "extracts capture patterns as structural patterns" do
            _ { [1, 2] => [Integer, value] }.must_pattern_match
          end
        end
      RUBY

      result = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path)
      rows = result.fetch("expectations")
      assert_equal 4, rows.length
      assert_equal %w[extracted extracted extracted extracted], rows.map { |row| row.fetch("extraction_status") }
      assert_equal [
        { "kind" => "ruby_pattern", "pattern" => "[Integer, 2]", "subject" => [1, 2] },
        { "kind" => "ruby_pattern", "pattern" => "[Integer, 2]", "subject" => [1, 3] },
        { "kind" => "ruby_pattern", "pattern" => "[Integer, 2]", "subject" => [1, 3] },
        { "kind" => "ruby_pattern", "pattern" => "[Integer, value]", "subject" => [1, 2] }
      ], rows.map { |row| row["expected_value"] }
      assert_equal [true, nil, true, true], rows.map { |row| row["observed_value"] }
      assert_equal %w[to to not_to to], rows.map { |row| row.dig("matcher", "polarity") }
      assert_equal %w[passed failed passed passed], rows.map { |row| row.fetch("execution_status") }
      assert rows.all? { |row| row.fetch("runtime_evidence").one? }
    end
  end

  def test_minitest_spec_path_expectations_capture_path_and_existence_polarity
    Dir.mktmpdir do |dir|
      present_path = File.join(dir, "present.txt")
      missing_path = File.join(dir, "missing.txt")
      File.write(present_path, "present")
      path_literal = ->(value) { value.dump }
      test_path = File.join(dir, "minitest_spec_path_expectations_test.rb")
      File.write(test_path, <<~RUBY)
        require "minitest/autorun"
        require "minitest/spec"

        describe "path expectations" do
          it "recognizes present and absent paths" do
            _(#{path_literal.call(present_path)}).path_must_exist
            _(#{path_literal.call(missing_path)}).path_wont_exist
          end

          it "keeps a polarity mismatch failed" do
            _(#{path_literal.call(present_path)}).path_wont_exist
          end
        end
      RUBY

      result = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: test_path)
      rows = result.fetch("expectations")
      assert_equal 3, rows.length
      assert_equal [
        { "comparison" => "path_exists", "path" => present_path, "exists" => true },
        { "comparison" => "path_exists", "path" => missing_path, "exists" => false },
        { "comparison" => "path_exists", "path" => present_path, "exists" => false }
      ], rows.map { |row| row.fetch("expected_value") }
      assert_equal %w[to not_to not_to], rows.map { |row| row.dig("matcher", "polarity") }
      assert_equal %w[passed passed failed], rows.map { |row| row.fetch("execution_status") }, JSON.pretty_generate(rows)
      assert_equal [false, false, true], rows.map { |row| row.fetch("observation_differs_from_expectation") }
      assert rows.all? { |row| row.fetch("extraction_status") == "extracted" }
      assert rows.all? { |row| row.fetch("runtime_evidence").one? }
    end
  end

  def test_native_minitest_path_assertions_capture_literal_paths_and_failures
    Dir.mktmpdir do |dir|
      present_path = File.join(dir, "native-present.txt")
      missing_path = File.join(dir, "native-missing.txt")
      File.write(present_path, "present")
      test_path = File.join(dir, "native_path_assertions_test.rb")
      File.write(test_path, <<~RUBY)
        require "minitest/autorun"
        class NativePathAssertionsTest < Minitest::Test
          def test_paths
            assert_path_exists #{present_path.dump}
            refute_path_exists #{missing_path.dump}
          end

          def test_path_mismatch
            assert_path_exists #{missing_path.dump}
          end

          def test_dynamic_path_stays_unsupported
            path = #{present_path.dump}
            assert_path_exists path
          end

          def test_dynamic_instance_path_is_observed
            @path = #{present_path.dump}
            assert_path_exists @path
          end

          def test_dynamic_non_string_path_stays_unsupported
            path = 7
            assert_path_exists path
          end
        end
      RUBY

      result = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: test_path)
      rows = result.fetch("expectations")
      assert_equal Array.new(6, "assert_path_exists").tap { |names| names[1] = "refute_path_exists" }, rows.map { |row| row.dig("matcher", "name") }
      assert_equal %w[extracted extracted extracted extracted extracted unsupported_expected_expression], rows.map { |row| row.fetch("extraction_status") }
      assert_equal %w[passed passed failed], rows.take(3).map { |row| row.fetch("execution_status") }, JSON.pretty_generate(rows.take(3))
      assert_equal %w[to not_to to to to to], rows.map { |row| row.dig("matcher", "polarity") }
      assert_equal [present_path, missing_path, missing_path], rows.take(3).map { |row| row.dig("operation", "path") }
      assert_equal({ "kind" => "filesystem_path", "path_expression" => "path" }, rows[3].fetch("operation"))
      assert_equal present_path, rows[3].fetch("observed_value")
      assert_equal({ "kind" => "filesystem_path", "path_expression" => "@path" }, rows[4].fetch("operation"))
      assert_equal present_path, rows[4].fetch("observed_value")
      assert_equal 7, rows.last.fetch("observed_value")
      assert_equal [false, false, true], rows.take(3).map { |row| row.fetch("observation_differs_from_expectation") }
      assert rows.take(3).all? { |row| row.fetch("runtime_evidence").one? }
      assert_equal 1, rows[3].fetch("runtime_evidence").length
      assert_equal 1, rows[4].fetch("runtime_evidence").length
      assert_equal 4, result.dig("counts", "success")
    end
  end

  def test_native_minitest_pattern_assertions_reuse_literal_pattern_subset
    Dir.mktmpdir do |dir|
      test_path = File.join(dir, "native_pattern_assertions_test.rb")
      File.write(test_path, <<~'RUBY')
        require "minitest/autorun"
        class NativePatternAssertionsTest < Minitest::Test
          def test_pattern_matches
            assert_pattern { [1, 2] => [Integer, 2] }
          end

          def test_pattern_mismatch_fails
            assert_pattern { [1, 3] => [Integer, 2] }
          end

          def test_negative_pattern_matches
            refute_pattern { [1, 3] => [Integer, 2] }
          end

          def test_negative_pattern_mismatch_fails
            refute_pattern { [1, 2] => [Integer, 2] }
          end

          def test_capture_pattern_is_retained_as_pattern_structure
            assert_pattern { [1, 2] => [Integer, value] }
          end

          def test_array_rest_capture_is_extracted
            assert_pattern { [1, 2, 3] => [Integer, *rest] }
          end

          def test_array_rest_with_post_pattern_is_extracted
            assert_pattern { [1, "middle", 3] => [Integer, *middle, Integer] }
          end

          def test_hash_pattern_matches
            assert_pattern { { code: 200, message: "ok" } => { code: Integer, message: String } }
          end

          def test_hash_rest_capture_is_extracted
            assert_pattern { { code: 200, extra: "x" } => { code: Integer, **rest } }
          end

          def test_hash_no_rest_rejects_extra_keys
            assert_pattern { { code: 200, extra: "x" } => { code: Integer, **nil } }
          end
        end
      RUBY

      result = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: test_path)
      rows = result.fetch("expectations")
      assert_equal 10, rows.length
      assert_equal Array.new(10, "assert_pattern").tap { |names| names[2] = "refute_pattern"; names[3] = "refute_pattern" }, rows.map { |row| row.dig("matcher", "name") }
      assert_equal Array.new(10, "extracted"), rows.map { |row| row.fetch("extraction_status") }
      assert_equal %w[passed failed passed failed], rows.take(4).map { |row| row.fetch("execution_status") }
      assert_equal %w[to to not_to not_to to to to to to to], rows.map { |row| row.dig("matcher", "polarity") }
      assert_equal({ "kind" => "ruby_pattern", "pattern" => "[Integer, 2]", "subject" => [1, 2] }, rows.first.fetch("expected_value"))
      assert_equal({ "kind" => "ruby_pattern", "pattern" => "[Integer, value]", "subject" => [1, 2] }, rows[4].fetch("expected_value"))
      assert_equal({ "kind" => "ruby_pattern", "pattern" => "[Integer, *middle, Integer]", "subject" => [1, "middle", 3] }, rows[6].fetch("expected_value"))
      assert_equal({ "kind" => "ruby_pattern", "pattern" => "{ code: Integer, message: String }",
        "subject" => { { "type" => "symbol", "name" => "code" } => 200,
                       { "type" => "symbol", "name" => "message" } => "ok" } }, rows[7].fetch("expected_value"))
      assert_equal({ "kind" => "ruby_pattern", "pattern" => "{ code: Integer, **rest }",
        "subject" => { { "type" => "symbol", "name" => "code" } => 200,
                       { "type" => "symbol", "name" => "extra" } => "x" } }, rows[8].fetch("expected_value"))
      assert_equal "failed", rows[9].fetch("execution_status"), "**nil must preserve Ruby's exact-key pattern semantics"
      assert_equal true, rows[9].fetch("observation_differs_from_expectation")
      assert_equal [false, true, false, true], rows.take(4).map { |row| row.fetch("observation_differs_from_expectation") }
      assert rows.take(4).all? { |row| row.fetch("runtime_evidence").one? }
      assert_equal 7, result.dig("counts", "success")
    end
  end

  def test_native_minitest_flunk_is_extracted_as_an_unconditional_negative_assertion
    Dir.mktmpdir do |dir|
      path = File.join(dir, "minitest_flunk_test.rb")
      File.write(path, <<~RUBY)
        require "minitest/autorun"

        class FlunkTest < Minitest::Test
          def test_rejects_unconditionally
            flunk "intentional counterexample"
          end
        end
      RUBY

      result = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path)
      rows = result.fetch("expectations")
      assert_equal 1, rows.length
      row = rows.first
      assert_equal "flunk", row.dig("matcher", "name")
      assert_equal "extracted", row.fetch("extraction_status")
      assert_equal true, row.fetch("expected_value")
      assert_equal false, row.fetch("observed_value")
      assert_equal "failed", row.fetch("execution_status")
    end
  end

  def test_minitest_mock_expect_and_verify_are_recorded_and_runtime_checked
    fixture_dir = File.join(REPO_ROOT, "test", "fixtures", "minitest_mock")
    result = RailsFormal::RSpecExpectationExtractor.extract_minitest(
      test_path: File.join(fixture_dir, "minitest_mock_test.rb"),
      repo_root: fixture_dir
    )

    rows = result.fetch("expectations")
    assert_equal false, result.dig("runtime_probe", "passed")
    assert_equal 3, rows.length
    positive = rows.find { |row| row.fetch("example_description") == "test_expected_call_is_consumed_and_verified" }
    negative = rows.find { |row| row.fetch("example_description") == "test_wrong_arguments_raise_before_the_assertion_and_verification" }
    verify_failure = rows.find { |row| row.fetch("example_description") == "test_unconsumed_expectation_fails_during_verification" }
    refute_nil positive
    refute_nil negative
    refute_nil verify_failure
    assert_equal "extracted", positive.fetch("extraction_status")
    assert_equal "passed", positive.fetch("execution_status")
    assert_equal({ "type" => "symbol", "name" => "ok" }, positive.fetch("observed_value"))
    assert_equal "extracted", negative.fetch("extraction_status")
    assert_equal "not_reached", negative.fetch("execution_status")
    assert_equal "extracted", verify_failure.fetch("extraction_status")
    assert_equal "not_reached", verify_failure.fetch("execution_status")
    [positive, negative, verify_failure].each do |row|
      assert_equal %w[Minitest::Mock.new expect verify], row.fetch("stubs_and_mocks").map { |item| item.fetch("kind") }
      assert_equal 3, row.fetch("preconditions").length
    end
    assert_equal 1, result.dig("counts", "success")
  end

  def test_minitest_spec_wont_matcher_matrix_keeps_negative_polarity_and_runtime_evidence
    Dir.mktmpdir do |dir|
      path = File.join(dir, "minitest_spec_wont_matrix_test.rb")
      File.write(path, <<~RUBY)
        require "minitest/autorun"
        require "minitest/spec"

        describe "negative expectation matrix" do
          it "executes every admitted wont matcher" do
            _(3).wont_be :<, 2
            _(1.0).wont_be_close_to 3.0, 0.1
            _(1.0).wont_be_within_delta 3.0, 0.1
            _(1.0).wont_be_within_epsilon 3.0, 0.1
            _(42).wont_be_same_as 43
            _([1]).wont_be_empty
            _(42).wont_be_instance_of String
            _(42).wont_be_kind_of String
            _(1).wont_be_nil
            _(1).wont_equal 2
            _([1]).wont_include 2
            _("alpha").wont_match(/omega/)
            _([1]).wont_respond_to :missing_method
          end
        end
      RUBY

      result = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path)
      rows = result.fetch("expectations")
      assert_equal 13, rows.length
      assert rows.all? { |row| row.fetch("extraction_status") == "extracted" }
      assert_equal Array.new(13, "not_to"), rows.map { |row| row.dig("matcher", "polarity") }
      assert_equal Array.new(13, "passed"), rows.map { |row| row.fetch("execution_status") }
      assert_equal Array.new(13, false), rows.map { |row| row.fetch("observation_differs_from_expectation") }
      assert_equal Array.new(13) { 1 }, rows.map { |row| row.fetch("runtime_evidence").length }
      assert_equal %w[wont_be wont_be_close_to wont_be_within_delta wont_be_within_epsilon wont_be_same_as wont_be_empty wont_be_instance_of wont_be_kind_of wont_be_nil wont_equal wont_include wont_match wont_respond_to], rows.map { |row| row.dig("matcher", "name") }
    end
  end

  def test_minitest_spec_value_and_expect_aliases_are_extracted
    Dir.mktmpdir do |dir|
      path = File.join(dir, "minitest_spec_expect_aliases_test.rb")
      File.write(path, <<~RUBY)
        require "minitest/autorun"
        require "minitest/spec"

        describe "expectation aliases" do
          it "captures value and expect forms" do
            value(2).must_equal 2
            expect(3).must_equal 3
          end
        end
      RUBY

      rows = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path).fetch("expectations")
      assert_equal 2, rows.length
      assert_equal [2, 3], rows.map { |row| row.fetch("observed_value") }
      assert_equal [2, 3], rows.map { |row| row.fetch("expected_value") }
      assert_equal Array.new(2, "extracted"), rows.map { |row| row.fetch("extraction_status") }
      assert_equal Array.new(2, "passed"), rows.map { |row| row.fetch("execution_status") }
      assert rows.all? { |row| row.fetch("runtime_evidence").one? }
    end
  end

  def test_include_and_assert_includes_keep_independent_membership_and_reject_mismatch
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "include_spec.rb")
      File.write(spec, <<~RUBY)
        RSpec.describe "membership" do
          it "keeps a present member" do
            expect([1, 2, 4]).to include(2)
            expect([1, 2, 4]).to a_collection_including(2)
            expect([1, 2, 4]).not_to a_collection_including(9)
            expect([1, 2, 4]).not_to include(9)
          end

          it "rejects a missing member without rewriting the expected value" do
            expect([1, 2, 4]).to include(9)
          end

          it "keeps a non-literal include argument unsupported" do
            member = 2
            expect([1, 2, 4]).to include(member)
          end

          it "keeps an unsupported matcher unsupported" do
            expect(1).to satisfy { |value| value == 1 }
          end
        end
      RUBY
      rows = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(
        spec_path: spec, repo_root: REPO_ROOT, input_types_and_units: INPUT_TYPES
      ).fetch("expectations")
      present = rows.find { |row| row.dig("operation", "raw") == "[1, 2, 4]" && row["expected_value"] == 2 }
      alias_present = rows.find { |row| row.dig("matcher", "source_name") == "a_collection_including" && row["expected_value"] == 2 }
      alias_absent = rows.find { |row| row.dig("matcher", "source_name") == "a_collection_including" && row["expected_value"] == 9 }
      absent_ok = rows.find { |row| row["expected_value"] == 9 && row.dig("matcher", "polarity") == "not_to" }
      missing = rows.find { |row| row["expected_value"] == 9 && row.dig("matcher", "polarity") == "to" }
      nonlocal = rows.find { |row| row.dig("matcher", "name") == "include" && row["extraction_status"] != "extracted" }
      unsupported = rows.find { |row| row.dig("matcher", "name") == "satisfy" }
      independent = [1, 2, 4]
      assert_equal true, independent.include?(2)
      assert_equal false, independent.include?(9)
      assert_equal "extracted", present["extraction_status"]
      assert_equal [1, 2, 4], present["observed_value"]
      assert_equal "passed", present["execution_status"]
      assert_equal "include", alias_present.dig("matcher", "name")
      assert_equal [2], alias_present["expected_members"]
      assert_equal "passed", alias_present["execution_status"]
      assert_equal "not_to", alias_absent.dig("matcher", "polarity")
      assert_equal "passed", alias_absent["execution_status"]
      assert_equal "passed", absent_ok["execution_status"]
      assert_equal 9, missing["expected_value"]
      assert_equal [1, 2, 4], missing["observed_value"]
      assert_equal "failed", missing["execution_status"]
      refute_equal "passed", missing["execution_status"]
      assert_equal "unsupported_expected_expression", nonlocal["extraction_status"]
      assert_equal "unsupported_matcher", unsupported["extraction_status"]
      refute_equal "extracted", unsupported["extraction_status"]

      path = File.join(dir, "include_test.rb")
      File.write(path, <<~RUBY)
        require "minitest/autorun"
        class IncludeTest < Minitest::Test
          def test_membership
            assert_includes [1, 2, 4], 2
            refute_includes [1, 2, 4], 9
          end

          def test_missing_member
            assert_includes [1, 2, 4], 9
          end
        end
      RUBY
      minitest_rows = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path).fetch("expectations")
      present_mt = minitest_rows.find { |row| row.dig("matcher", "name") == "assert_includes" && row["expected_value"] == 2 }
      absent_mt = minitest_rows.find { |row| row.dig("matcher", "name") == "refute_includes" }
      missing_mt = minitest_rows.find { |row| row.dig("matcher", "name") == "assert_includes" && row["expected_value"] == 9 }
      assert_equal [1, 2, 4], present_mt["observed_value"]
      assert_equal "passed", present_mt["execution_status"]
      assert_equal "passed", absent_mt["execution_status"]
      assert_equal 9, missing_mt["expected_value"]
      assert_equal "failed", missing_mt["execution_status"]
      refute_equal "passed", missing_mt["execution_status"]
    end
  end

  def test_assert_predicate_and_refute_predicate_extract_only_allowlisted_static_names
    Dir.mktmpdir do |dir|
      path = File.join(dir, "predicate_test.rb")
      File.write(path, <<~'RUBY')
        require "minitest/autorun"
        class PredicateAssertionsTest < Minitest::Test
          def self.identity(value) = value

          def test_predicates
            assert_predicate 2, :positive?
            refute_predicate 0, :positive?
            assert_predicate 2, :application_defined?
            assert_predicate PredicateAssertionsTest.identity(2), :positive?
            refute_predicate PredicateAssertionsTest.identity(-2), :positive?
            predicate_name = :nil?
            assert_predicate PredicateAssertionsTest.identity(nil), predicate_name
            assert_predicate "frozen".freeze, :frozen?
            refute_predicate "mutable".dup, :frozen?
            assert_predicate 2, :custom?
          end
        end
        class Integer
          def application_defined? = true
          def custom? = true
        end
      RUBY

      result = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path)
      rows = result.fetch("expectations")

      assert_equal 9, rows.length
      assert_equal [
        "assert_predicate", "refute_predicate", "assert_predicate", "assert_predicate",
        "refute_predicate", "assert_predicate", "assert_predicate", "refute_predicate", "assert_predicate"
      ], rows.map { |row| row.dig("matcher", "name") }
      assert_equal [
        "extracted", "extracted", "unsupported_matcher", "extracted", "extracted",
        "unsupported_matcher", "extracted", "extracted", "unsupported_matcher"
      ], rows.map { |row| row.fetch("extraction_status") }
      assert_equal [
        "positive?", "positive?", "application_defined?", "positive?", "positive?",
        nil, "frozen?", "frozen?", "custom?"
      ], rows.map { |row| row.dig("matcher", "operator") }
      assert_equal ["passed"] * 9, rows.map { |row| row.fetch("execution_status") }
      assert_equal [true, false, true, true, false, true, true, false, true], rows.map { |row| row["observed_value"] }
      extracted_rows = rows.select { |row| row["extraction_status"] == "extracted" }
      assert_equal [false] * 6, extracted_rows.map { |row| row.fetch("observation_differs_from_expectation") }
      frozen_rows = rows.select { |row| row.dig("matcher", "operator") == "frozen?" }
      assert_equal 2, frozen_rows.length
      assert frozen_rows.all? { |row| row.fetch("extraction_status") == "extracted" }
      custom_row = rows.find { |row| row.dig("matcher", "operator") == "custom?" }
      refute_nil custom_row
      assert_equal "unsupported_matcher", custom_row.fetch("extraction_status")
      refute_equal "extracted", custom_row.fetch("extraction_status")
      assert_equal 6, result.dig("counts", "success")
      assert_equal 3, result.dig("counts", "unsupported_matcher")
    end
  end

  def test_multi_member_include_keeps_every_literal_and_follows_rspec_negation
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "include_members_spec.rb")
      File.write(spec, <<~RUBY)
        RSpec.describe "multi membership" do
          it "keeps both present members" do
            expect([1, 2, 4]).to include(2, 4)
          end

          it "rejects a missing second member without dropping it" do
            expect([1, 2, 4]).to include(2, 9)
          end

          it "treats a nested array as one member" do
            expect([[2, 4], 1]).to include([2, 4])
          end

          it "fails not_to when any listed member is present" do
            expect([1, 2, 4]).not_to include(2, 9)
          end

          it "passes not_to only when none of the listed members are present" do
            expect([1, 2, 4]).not_to include(8, 9)
          end

          it "keeps a non-literal second include argument unsupported" do
            member = 4
            expect([1, 2, 4]).to include(2, member)
          end
        end
      RUBY
      rows = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(
        spec_path: spec, repo_root: REPO_ROOT, input_types_and_units: INPUT_TYPES
      ).fetch("expectations")
      both = rows.find { |row| row.dig("matcher", "polarity") == "to" && row["expected_members"] == [2, 4] }
      missing_second = rows.find { |row| row.dig("matcher", "polarity") == "to" && row["expected_members"] == [2, 9] }
      nested = rows.find { |row| row["expected_value"] == [2, 4] && row["expected_members"] == [[2, 4]] }
      partial_not = rows.find { |row| row.dig("matcher", "polarity") == "not_to" && row["expected_members"] == [2, 9] }
      none_not = rows.find { |row| row.dig("matcher", "polarity") == "not_to" && row["expected_members"] == [8, 9] }
      nonlocal = rows.find { |row| row.dig("matcher", "name") == "include" && row["extraction_status"] != "extracted" }

      independent = [1, 2, 4]
      assert_equal true, [2, 4].all? { |member| independent.include?(member) }
      refute [2, 9].all? { |member| independent.include?(member) }
      assert_equal true, [[2, 4], 1].include?([2, 4])
      refute_equal true, independent.include?([2, 4])
      assert_equal true, [2, 9].any? { |member| independent.include?(member) }
      refute [8, 9].any? { |member| independent.include?(member) }

      refute_nil both
      assert_equal [2, 4], both["expected_members"]
      refute_equal 2, both["expected_members"]
      assert_equal [1, 2, 4], both["observed_value"]
      assert_equal "passed", both["execution_status"]
      assert_equal "extracted", both["extraction_status"]

      assert_equal [2, 9], missing_second["expected_members"]
      refute_equal [2], missing_second["expected_members"]
      assert_equal [1, 2, 4], missing_second["observed_value"]
      assert_equal "failed", missing_second["execution_status"]
      refute_equal "passed", missing_second["execution_status"]

      refute_nil nested
      assert_equal "passed", nested["execution_status"]
      refute_equal [2, 4], nested["expected_members"]

      assert_equal "failed", partial_not["execution_status"]
      refute_equal "passed", partial_not["execution_status"]
      assert_equal "passed", none_not["execution_status"]
      assert_equal "unsupported_expected_expression", nonlocal["extraction_status"]
    end
  end

  def test_hash_include_keeps_key_types_and_rejects_missing_or_mistyped_keys
    tagged = ->(name) { { "type" => "symbol", "name" => name } }
    hash_obs = lambda do |pairs|
      { "type" => "hash", "entries" => pairs.map { |key, value| { "key" => key, "value" => value } } }
    end
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "hash_include_spec.rb")
      File.write(spec, <<~RUBY)
        RSpec.describe "hash include" do
          it "keeps both symbol keys" do
            expect({ a: 1, b: 2 }).to include(:a, :b)
          end

          it "rejects a string key against a symbol-key hash" do
            expect({ a: 1, b: 2 }).to include("a")
          end

          it "rejects a symbol key against a string-key hash" do
            expect({ "a" => 1 }).to include(:a)
          end

          it "rejects a missing second key without dropping it" do
            expect({ a: 1, b: 2 }).to include(:a, :c)
          end

          it "fails not_to when any listed key is present" do
            expect({ a: 1, b: 2 }).not_to include(:a, :c)
          end

          it "keeps a matching key-value pair" do
            expect({ a: 1, b: 2 }).to include(a: 1)
          end
        end
      RUBY
      rows = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(
        spec_path: spec, repo_root: REPO_ROOT, input_types_and_units: INPUT_TYPES
      ).fetch("expectations")
      both = rows.find { |row| row["expected_members"] == [tagged.call("a"), tagged.call("b")] }
      string_on_symbol = rows.find { |row| row["expected_members"] == ["a"] }
      symbol_on_string = rows.find { |row| row["expected_members"] == [tagged.call("a")] && row.dig("operation", "raw") == '{ "a" => 1 }' }
      missing_second = rows.find { |row| row["expected_members"] == [tagged.call("a"), tagged.call("c")] }
      partial_not = rows.find { |row| row.dig("matcher", "polarity") == "not_to" && row["expected_members"] == [tagged.call("a"), tagged.call("c")] }
      pair_hash = hash_obs.call([[tagged.call("a"), 1]])
      pair = rows.find { |row| row["expected_members"] == [pair_hash] }

      independent = { a: 1, b: 2 }
      assert_equal true, independent.include?(:a) && independent.include?(:b)
      refute independent.include?("a")
      refute({ "a" => 1 }.include?(:a))
      refute independent.include?(:c)
      assert_equal true, independent.include?(:a)

      refute_nil both
      assert_equal [tagged.call("a"), tagged.call("b")], both["expected_members"]
      refute_equal %w[a b], both["expected_members"]
      assert_equal hash_obs.call([[tagged.call("a"), 1], [tagged.call("b"), 2]]), both["observed_value"]
      refute_nil both["observed_value"]
      assert_equal "passed", both["execution_status"]
      refute both["observation_differs_from_expectation"]

      assert_equal "failed", string_on_symbol["execution_status"]
      assert_equal ["a"], string_on_symbol["expected_members"]
      refute_equal "passed", string_on_symbol["execution_status"]
      assert_equal hash_obs.call([[tagged.call("a"), 1], [tagged.call("b"), 2]]), string_on_symbol["observed_value"]

      refute_nil symbol_on_string
      assert_equal "failed", symbol_on_string["execution_status"]
      assert_equal [tagged.call("a")], symbol_on_string["expected_members"]
      refute_equal ["a"], symbol_on_string["expected_members"]

      assert_equal [tagged.call("a"), tagged.call("c")], missing_second["expected_members"]
      assert_equal "failed", missing_second["execution_status"]
      refute_equal "passed", missing_second["execution_status"]
      assert_equal "failed", partial_not["execution_status"]
      refute_nil pair
      assert_equal "extracted", pair["extraction_status"]
      assert_equal "passed", pair["execution_status"]
      refute pair["observation_differs_from_expectation"]

      path = File.join(dir, "hash_include_test.rb")
      File.write(path, <<~RUBY)
        require "minitest/autorun"
        class HashIncludeTest < Minitest::Test
          def test_symbol_key
            assert_includes({ a: 1, b: 2 }, :a)
          end

          def test_string_key_mismatch
            assert_includes({ a: 1, b: 2 }, "a")
          end
        end
      RUBY
      minitest_rows = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path).fetch("expectations")
      present_mt = minitest_rows.find { |row| row["expected_members"] == [tagged.call("a")] }
      mismatch_mt = minitest_rows.find { |row| row["expected_members"] == ["a"] }
      refute_nil present_mt
      assert_equal hash_obs.call([[tagged.call("a"), 1], [tagged.call("b"), 2]]), present_mt["observed_value"]
      assert_equal "passed", present_mt["execution_status"]
      assert_equal "failed", mismatch_mt["execution_status"]
      refute_equal "passed", mismatch_mt["execution_status"]
    end
  end

  def test_hash_include_pairs_keep_keys_and_values_and_reject_mismatches
    tagged = ->(name) { { "type" => "symbol", "name" => name } }
    hash_obs = lambda do |pairs|
      { "type" => "hash", "entries" => pairs.map { |key, value| { "key" => key, "value" => value } } }
    end
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "hash_include_pair_spec.rb")
      File.write(spec, <<~RUBY)
        RSpec.describe "hash include pairs" do
          it "keeps a matching pair" do
            expect({ a: 1, b: 2 }).to include(a: 1)
          end

          it "rejects a wrong value without rewriting it" do
            expect({ a: 1, b: 2 }).to include(a: 2)
          end

          it "rejects a missing key" do
            expect({ b: 2 }).to include(a: 1)
          end

          it "rejects a symbol pair against a string-key hash" do
            expect({ "a" => 1 }).to include(a: 1)
          end

          it "keeps a matching string-key pair" do
            expect({ "a" => 1 }).to include("a" => 1)
          end

          it "requires every listed pair" do
            expect({ a: 1, b: 2 }).to include(a: 1, b: 9)
          end

          it "fails not_to when the pair is present" do
            expect({ a: 1 }).not_to include(a: 1)
          end

          it "passes not_to when the value differs" do
            expect({ a: 1 }).not_to include(a: 2)
          end

          it "keeps a symbol value distinct from a string value" do
            expect({ status: :ok }).to include(status: "ok")
          end

          it "requires an exact hash element in an array" do
            expect([{ a: 1, b: 2 }]).to include(a: 1)
          end
        end
      RUBY
      rows = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(
        spec_path: spec, repo_root: REPO_ROOT, input_types_and_units: INPUT_TYPES
      ).fetch("expectations")
      pair = hash_obs.call([[tagged.call("a"), 1]])
      wrong = hash_obs.call([[tagged.call("a"), 2]])
      string_pair = hash_obs.call([["a", 1]])
      both = hash_obs.call([[tagged.call("a"), 1], [tagged.call("b"), 9]])
      string_value = hash_obs.call([[tagged.call("status"), "ok"]])
      matching = rows.find { |row| row["expected_members"] == [pair] && row.dig("operation", "raw") == "{ a: 1, b: 2 }" && row.dig("matcher", "polarity") == "to" }
      wrong_value = rows.find { |row| row["expected_members"] == [wrong] && row.dig("matcher", "polarity") == "to" }
      missing = rows.find { |row| row["expected_members"] == [pair] && row.dig("operation", "raw") == "{ b: 2 }" }
      symbol_on_string = rows.find { |row| row["expected_members"] == [pair] && row.dig("operation", "raw") == '{ "a" => 1 }' }
      string_ok = rows.find { |row| row["expected_members"] == [string_pair] }
      partial = rows.find { |row| row["expected_members"] == [both] }
      not_present = rows.find { |row| row["expected_members"] == [pair] && row.dig("matcher", "polarity") == "not_to" }
      not_absent = rows.find { |row| row["expected_members"] == [wrong] && row.dig("matcher", "polarity") == "not_to" }
      mistyped_value = rows.find { |row| row["expected_members"] == [string_value] }
      array_row = rows.find { |row| row["expected_members"] == [pair] && row.dig("operation", "raw") == "[{ a: 1, b: 2 }]" }

      independent = { a: 1, b: 2 }
      assert_equal 1, independent[:a]
      refute_equal 2, independent[:a]
      refute({ "a" => 1 }.key?(:a))
      refute_equal :ok, "ok"
      refute [{ a: 1, b: 2 }].include?({ a: 1 })

      refute_nil matching
      assert_equal "extracted", matching["extraction_status"]
      assert_equal [pair], matching["expected_members"]
      refute_equal [tagged.call("a")], matching["expected_members"]
      assert_equal hash_obs.call([[tagged.call("a"), 1], [tagged.call("b"), 2]]), matching["observed_value"]
      assert_equal "passed", matching["execution_status"]
      refute matching["observation_differs_from_expectation"]

      refute_nil wrong_value
      assert_equal [wrong], wrong_value["expected_members"]
      assert_equal "failed", wrong_value["execution_status"]
      refute_equal "passed", wrong_value["execution_status"]

      refute_nil missing
      assert_equal "failed", missing["execution_status"]
      refute_equal "passed", missing["execution_status"]

      refute_nil symbol_on_string
      assert_equal "failed", symbol_on_string["execution_status"]
      refute_equal "passed", symbol_on_string["execution_status"]

      refute_nil string_ok
      assert_equal "passed", string_ok["execution_status"]

      refute_nil partial
      assert_equal [both], partial["expected_members"]
      assert_equal "failed", partial["execution_status"]
      refute_equal "passed", partial["execution_status"]

      refute_nil not_present
      assert_equal "failed", not_present["execution_status"]
      refute_equal "passed", not_present["execution_status"]
      refute_nil not_absent
      assert_equal "passed", not_absent["execution_status"]

      refute_nil mistyped_value
      assert_equal [string_value], mistyped_value["expected_members"]
      refute_equal [hash_obs.call([[tagged.call("status"), tagged.call("ok")]])], mistyped_value["expected_members"]
      assert_equal "failed", mistyped_value["execution_status"]

      refute_nil array_row
      assert_equal "failed", array_row["execution_status"]
      refute_equal "passed", array_row["execution_status"]
    end
  end

  def test_array_include_keeps_symbol_and_string_members_distinct
    tagged = ->(name) { { "type" => "symbol", "name" => name } }
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "array_symbol_include_spec.rb")
      File.write(spec, <<~RUBY)
        RSpec.describe "array symbol include" do
          it "keeps a present symbol member" do
            expect([:ok, :ng]).to include(:ok)
          end

          it "rejects a string member against a symbol array" do
            expect([:ok, :ng]).to include("ok")
          end

          it "rejects a symbol member against a string array" do
            expect(["ok", "ng"]).to include(:ok)
          end

          it "keeps both present symbol members" do
            expect([:ok, :ng]).to include(:ok, :ng)
          end

          it "rejects a missing second symbol without dropping it" do
            expect([:ok, :ng]).to include(:ok, :missing)
          end
        end
      RUBY
      rows = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(
        spec_path: spec, repo_root: REPO_ROOT, input_types_and_units: INPUT_TYPES
      ).fetch("expectations")
      present = rows.find { |row| row["expected_members"] == [tagged.call("ok")] && row.dig("operation", "raw") == "[:ok, :ng]" && row.dig("matcher", "polarity") == "to" }
      string_on_symbol = rows.find { |row| row["expected_members"] == ["ok"] }
      symbol_on_string = rows.find { |row| row["expected_members"] == [tagged.call("ok")] && row.dig("operation", "raw") == '["ok", "ng"]' }
      both = rows.find { |row| row["expected_members"] == [tagged.call("ok"), tagged.call("ng")] }
      missing_second = rows.find { |row| row["expected_members"] == [tagged.call("ok"), tagged.call("missing")] }

      independent = [:ok, :ng]
      assert_equal true, independent.include?(:ok)
      refute independent.include?("ok")
      refute ["ok", "ng"].include?(:ok)
      refute independent.include?(:missing)

      refute_nil present
      assert_equal [tagged.call("ok")], present["expected_members"]
      refute_equal ["ok"], present["expected_members"]
      assert_equal [tagged.call("ok"), tagged.call("ng")], present["observed_value"]
      refute_equal %w[ok ng], present["observed_value"]
      assert_equal "passed", present["execution_status"]
      refute present["observation_differs_from_expectation"]

      assert_equal ["ok"], string_on_symbol["expected_members"]
      assert_equal [tagged.call("ok"), tagged.call("ng")], string_on_symbol["observed_value"]
      assert_equal "failed", string_on_symbol["execution_status"]
      refute_equal "passed", string_on_symbol["execution_status"]

      refute_nil symbol_on_string
      assert_equal %w[ok ng], symbol_on_string["observed_value"]
      assert_equal "failed", symbol_on_string["execution_status"]
      refute_equal [tagged.call("ok")], symbol_on_string["observed_value"]

      assert_equal [tagged.call("ok"), tagged.call("ng")], both["expected_members"]
      assert_equal "passed", both["execution_status"]
      assert_equal [tagged.call("ok"), tagged.call("missing")], missing_second["expected_members"]
      assert_equal "failed", missing_second["execution_status"]
      refute_equal "passed", missing_second["execution_status"]

      path = File.join(dir, "array_symbol_include_test.rb")
      File.write(path, <<~RUBY)
        require "minitest/autorun"
        class ArraySymbolIncludeTest < Minitest::Test
          def test_symbol_member
            assert_includes([:ok, :ng], :ok)
          end

          def test_string_member_mismatch
            assert_includes([:ok, :ng], "ok")
          end
        end
      RUBY
      minitest_rows = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path).fetch("expectations")
      present_mt = minitest_rows.find { |row| row["expected_members"] == [tagged.call("ok")] }
      mismatch_mt = minitest_rows.find { |row| row["expected_members"] == ["ok"] }
      refute_nil present_mt
      assert_equal [tagged.call("ok"), tagged.call("ng")], present_mt["observed_value"]
      assert_equal "passed", present_mt["execution_status"]
      assert_equal "failed", mismatch_mt["execution_status"]
      refute_equal "passed", mismatch_mt["execution_status"]
    end
  end

  def test_eq_keeps_symbol_and_string_literals_distinct
    tagged = ->(name) { { "type" => "symbol", "name" => name } }
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "eq_symbol_spec.rb")
      File.write(spec, <<~RUBY)
        RSpec.describe "symbol equality" do
          it "keeps a matching symbol" do
            expect(:ok).to eq(:ok)
          end

          it "rejects a string against a symbol" do
            expect(:ok).to eq("ok")
          end

          it "rejects a symbol against a string" do
            expect("ok").to eq(:ok)
          end

          it "keeps a matching string" do
            expect("ok").to eq("ok")
          end
        end
      RUBY
      rows = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(
        spec_path: spec, repo_root: REPO_ROOT, input_types_and_units: INPUT_TYPES
      ).fetch("expectations")
      symbol_eq = rows.find { |row| row["expected_value"] == tagged.call("ok") && row.dig("operation", "raw") == ":ok" }
      string_on_symbol = rows.find { |row| row["expected_value"] == "ok" && row.dig("operation", "raw") == ":ok" }
      symbol_on_string = rows.find { |row| row["expected_value"] == tagged.call("ok") && row.dig("operation", "raw") == '"ok"' }
      string_eq = rows.find { |row| row["expected_value"] == "ok" && row.dig("operation", "raw") == '"ok"' }

      assert_equal true, :ok == :ok
      refute :ok == "ok"
      refute "ok" == :ok

      refute_nil symbol_eq
      assert_equal tagged.call("ok"), symbol_eq["expected_value"]
      refute_equal "ok", symbol_eq["expected_value"]
      assert_equal tagged.call("ok"), symbol_eq["observed_value"]
      refute_equal "ok", symbol_eq["observed_value"]
      assert_equal "passed", symbol_eq["execution_status"]
      refute symbol_eq["observation_differs_from_expectation"]

      refute_nil string_on_symbol
      assert_equal "ok", string_on_symbol["expected_value"]
      assert_equal tagged.call("ok"), string_on_symbol["observed_value"]
      assert_equal "failed", string_on_symbol["execution_status"]
      refute_equal "passed", string_on_symbol["execution_status"]

      refute_nil symbol_on_string
      assert_equal tagged.call("ok"), symbol_on_string["expected_value"]
      assert_equal "ok", symbol_on_string["observed_value"]
      assert_equal "failed", symbol_on_string["execution_status"]

      refute_nil string_eq
      assert_equal "ok", string_eq["expected_value"]
      assert_equal "ok", string_eq["observed_value"]
      assert_equal "passed", string_eq["execution_status"]

      path = File.join(dir, "eq_symbol_test.rb")
      File.write(path, <<~RUBY)
        require "minitest/autorun"
        class EqSymbolTest < Minitest::Test
          def test_symbol
            assert_equal :ok, :ok
          end

          def test_string_against_symbol
            assert_equal "ok", :ok
          end
        end
      RUBY
      minitest_rows = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path).fetch("expectations")
      present_mt = minitest_rows.find { |row| row["expected_value"] == tagged.call("ok") }
      mismatch_mt = minitest_rows.find { |row| row["expected_value"] == "ok" }
      refute_nil present_mt
      assert_equal tagged.call("ok"), present_mt["observed_value"]
      assert_equal "passed", present_mt["execution_status"]
      assert_equal "failed", mismatch_mt["execution_status"]
      refute_equal "passed", mismatch_mt["execution_status"]
    end
  end

  def test_be_a_and_minitest_class_checks_keep_independent_class_names_and_reject_mismatch
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "class_spec.rb")
      File.write(spec, <<~RUBY)
        RSpec.describe "class checks" do
          it "keeps a matching class" do
            expect(1).to be_a(Integer)
            expect(1).not_to be_a(String)
            expect(true).to be_a(TrueClass)
          end

          it "rejects a wrong class without rewriting the expected class" do
            expect(1).to be_a(String)
          end

          it "keeps a non-constant class argument unsupported" do
            klass = Integer
            expect(1).to be_a(klass)
          end

          it "keeps an unsupported matcher unsupported" do
            expect(1).to satisfy { |value| value == 1 }
          end
        end
      RUBY
      rows = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(
        spec_path: spec, repo_root: REPO_ROOT, input_types_and_units: INPUT_TYPES
      ).fetch("expectations")
      integer_row = rows.find { |row| row.dig("matcher", "name") == "be_a" && row["expected_value"] == "Integer" && row.dig("matcher", "polarity") == "to" && row["execution_status"] == "passed" }
      string_neg = rows.find { |row| row["expected_value"] == "String" && row.dig("matcher", "polarity") == "not_to" }
      bool_row = rows.find { |row| row["expected_value"] == "TrueClass" }
      wrong = rows.find { |row| row["expected_value"] == "String" && row.dig("matcher", "polarity") == "to" }
      nonlocal = rows.find { |row| row.dig("matcher", "name") == "be_a" && row["extraction_status"] != "extracted" }
      unsupported = rows.find { |row| row.dig("matcher", "name") == "satisfy" }
      independent = 1
      assert_equal "Integer", independent.class.name
      refute_equal "String", independent.class.name
      assert_equal "TrueClass", true.class.name
      assert_equal "extracted", integer_row["extraction_status"]
      assert_equal 1, integer_row["observed_value"]
      assert_equal "passed", integer_row["execution_status"]
      assert_equal "passed", string_neg["execution_status"]
      assert_equal true, bool_row["observed_value"]
      assert_equal "passed", bool_row["execution_status"]
      assert_equal "String", wrong["expected_value"]
      assert_equal 1, wrong["observed_value"]
      assert_equal "failed", wrong["execution_status"]
      refute_equal "passed", wrong["execution_status"]
      assert_equal "unsupported_expected_expression", nonlocal["extraction_status"]
      assert_equal "unsupported_matcher", unsupported["extraction_status"]
      refute_equal "extracted", unsupported["extraction_status"]

      path = File.join(dir, "class_test.rb")
      File.write(path, <<~RUBY)
        require "minitest/autorun"
        class ClassCheckTest < Minitest::Test
          def test_matching_class
            assert_instance_of Integer, 1
            assert_kind_of Numeric, 1
            refute_instance_of String, 1
          end

          def test_wrong_class
            assert_instance_of String, 1
          end
        end
      RUBY
      minitest_rows = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path).fetch("expectations")
      instance_row = minitest_rows.find { |row| row.dig("matcher", "name") == "assert_instance_of" && row["expected_value"] == "Integer" }
      kind_row = minitest_rows.find { |row| row.dig("matcher", "name") == "assert_kind_of" }
      refute_row = minitest_rows.find { |row| row.dig("matcher", "name") == "refute_instance_of" }
      wrong_mt = minitest_rows.find { |row| row.dig("matcher", "name") == "assert_instance_of" && row["expected_value"] == "String" }
      assert_equal 1, instance_row["observed_value"]
      assert_equal "passed", instance_row["execution_status"]
      assert_equal "Numeric", kind_row["expected_value"]
      assert_equal "passed", kind_row["execution_status"]
      assert_equal "passed", refute_row["execution_status"]
      assert_equal "String", wrong_mt["expected_value"]
      assert_equal "failed", wrong_mt["execution_status"]
      refute_equal "passed", wrong_mt["execution_status"]
    end
  end

  def test_prefix_suffix_and_empty_checks_keep_independent_observations_and_reject_mismatch
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "prefix_spec.rb")
      File.write(spec, <<~RUBY)
        RSpec.describe "prefix suffix empty" do
          it "keeps matching prefix suffix and empty values" do
            expect("alpha").to start_with("al")
            expect("alpha").to end_with("ha")
            expect([]).to be_empty
            expect("alpha").not_to start_with("zz")
          end

          it "rejects a missing prefix without rewriting the expected value" do
            expect("alpha").to start_with("zz")
          end

          it "keeps a non-literal prefix unsupported" do
            prefix = "al"
            expect("alpha").to start_with(prefix)
          end

          it "keeps an unsupported matcher unsupported" do
            expect(1).to satisfy { |value| value == 1 }
          end
        end
      RUBY
      rows = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(
        spec_path: spec, repo_root: REPO_ROOT, input_types_and_units: INPUT_TYPES
      ).fetch("expectations")
      prefix_row = rows.find { |row| row.dig("matcher", "name") == "start_with" && row["expected_value"] == "al" && row.dig("matcher", "polarity") == "to" }
      suffix_row = rows.find { |row| row.dig("matcher", "name") == "end_with" }
      empty_row = rows.find { |row| row.dig("matcher", "name") == "be_empty" }
      absent_ok = rows.find { |row| row["expected_value"] == "zz" && row.dig("matcher", "polarity") == "not_to" }
      missing = rows.find { |row| row["expected_value"] == "zz" && row.dig("matcher", "polarity") == "to" }
      nonlocal = rows.find { |row| row.dig("matcher", "name") == "start_with" && row["extraction_status"] != "extracted" }
      unsupported = rows.find { |row| row.dig("matcher", "name") == "satisfy" }
      independent = "alpha"
      assert_equal true, independent.start_with?("al")
      assert_equal true, independent.end_with?("ha")
      assert_equal false, independent.start_with?("zz")
      assert_equal true, [].empty?
      assert_equal "extracted", prefix_row["extraction_status"]
      assert_equal "alpha", prefix_row["observed_value"]
      assert_equal "passed", prefix_row["execution_status"]
      assert_equal "passed", suffix_row["execution_status"]
      assert_equal [], empty_row["observed_value"]
      assert_equal "passed", empty_row["execution_status"]
      assert_equal "passed", absent_ok["execution_status"]
      assert_equal "zz", missing["expected_value"]
      assert_equal "alpha", missing["observed_value"]
      assert_equal "failed", missing["execution_status"]
      refute_equal "passed", missing["execution_status"]
      assert_equal "unsupported_expected_expression", nonlocal["extraction_status"]
      assert_equal "unsupported_matcher", unsupported["extraction_status"]
      refute_equal "extracted", unsupported["extraction_status"]

      path = File.join(dir, "empty_test.rb")
      File.write(path, <<~RUBY)
        require "minitest/autorun"
        class EmptyTest < Minitest::Test
          def test_empty
            assert_empty []
            refute_empty [1]
          end

          def test_non_empty
            assert_empty [1]
          end
        end
      RUBY
      minitest_rows = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path).fetch("expectations")
      empty_mt = minitest_rows.find { |row| row.dig("matcher", "name") == "assert_empty" && row["execution_status"] == "passed" }
      nonempty_ok = minitest_rows.find { |row| row.dig("matcher", "name") == "refute_empty" }
      nonempty_bad = minitest_rows.find { |row| row.dig("matcher", "name") == "assert_empty" && row["execution_status"] == "failed" }
      assert_equal [], empty_mt["observed_value"]
      assert_equal "passed", empty_mt["execution_status"]
      assert_equal [1], nonempty_ok["observed_value"]
      assert_equal "passed", nonempty_ok["execution_status"]
      assert_equal [1], nonempty_bad["observed_value"]
      assert_equal "failed", nonempty_bad["execution_status"]
      refute_equal "passed", nonempty_bad["execution_status"]
    end
  end

  def test_match_and_assert_match_keep_independent_regex_observations_and_reject_mismatch
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "match_spec.rb")
      File.write(spec, <<~RUBY)
        RSpec.describe "regex match" do
          it "keeps a matching literal pattern" do
            expect("ok").to match(/ok/)
            expect("ok").not_to match(/zz/)
          end

          it "rejects a missing pattern without rewriting the expected value" do
            expect("ok").to match(/zz/)
          end

          it "keeps a non-literal pattern unsupported" do
            pattern = /ok/
            expect("ok").to match(pattern)
          end

          it "keeps an unsupported matcher unsupported" do
            expect(1).to satisfy { |value| value == 1 }
          end
        end
      RUBY
      rows = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(
        spec_path: spec, repo_root: REPO_ROOT, input_types_and_units: INPUT_TYPES
      ).fetch("expectations")
      matched = rows.find { |row| row.dig("matcher", "name") == "match" && row["expected_value"] == "/ok/" && row.dig("matcher", "polarity") == "to" }
      absent_ok = rows.find { |row| row["expected_value"] == "/zz/" && row.dig("matcher", "polarity") == "not_to" }
      missing = rows.find { |row| row["expected_value"] == "/zz/" && row.dig("matcher", "polarity") == "to" }
      nonlocal = rows.find { |row| row.dig("matcher", "name") == "match" && row["extraction_status"] != "extracted" }
      unsupported = rows.find { |row| row.dig("matcher", "name") == "satisfy" }
      independent = "ok"
      assert_equal true, independent.match?(/ok/)
      assert_equal false, independent.match?(/zz/)
      assert_equal "extracted", matched["extraction_status"]
      assert_equal "ok", matched["observed_value"]
      assert_equal "passed", matched["execution_status"]
      assert_equal "passed", absent_ok["execution_status"]
      assert_equal "/zz/", missing["expected_value"]
      assert_equal "ok", missing["observed_value"]
      assert_equal "failed", missing["execution_status"]
      refute_equal "passed", missing["execution_status"]
      assert_equal "unsupported_expected_expression", nonlocal["extraction_status"]
      assert_equal "unsupported_matcher", unsupported["extraction_status"]
      refute_equal "extracted", unsupported["extraction_status"]

      path = File.join(dir, "match_test.rb")
      File.write(path, <<~RUBY)
        require "minitest/autorun"
        class MatchTest < Minitest::Test
          def test_match
            assert_match(/ok/, "ok")
            refute_match(/zz/, "ok")
          end

          def test_missing_pattern
            assert_match(/zz/, "ok")
          end
        end
      RUBY
      minitest_rows = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path).fetch("expectations")
      present_mt = minitest_rows.find { |row| row.dig("matcher", "name") == "assert_match" && row["expected_value"] == "/ok/" }
      absent_mt = minitest_rows.find { |row| row.dig("matcher", "name") == "refute_match" }
      missing_mt = minitest_rows.find { |row| row.dig("matcher", "name") == "assert_match" && row["expected_value"] == "/zz/" }
      assert_equal "ok", present_mt["observed_value"]
      assert_equal "passed", present_mt["execution_status"]
      assert_equal "passed", absent_mt["execution_status"]
      assert_equal "/zz/", missing_mt["expected_value"]
      assert_equal "ok", missing_mt["observed_value"]
      assert_equal "failed", missing_mt["execution_status"]
      refute_equal "passed", missing_mt["execution_status"]
    end
  end

  def test_contain_exactly_keeps_independent_unordered_members_and_reject_mismatch
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "contain_exactly_spec.rb")
      File.write(spec, <<~RUBY)
        RSpec.describe "unordered collection" do
          it "keeps a permutation of the expected members" do
            expect([2, 1]).to contain_exactly(1, 2)
            expect([2, 1]).to match_array([1, 2])
            expect([2, 1]).to containing_exactly(1, 2)
            expect([2, 1]).to a_collection_containing_exactly(1, 2)
            expect([1, 2, 3]).not_to contain_exactly(1, 2)
          end

          it "rejects an extra member without rewriting the expected members" do
            expect([1, 2, 3]).to contain_exactly(1, 2)
          end

          it "keeps a non-literal member unsupported" do
            member = 2
            expect([2, 1]).to contain_exactly(1, member)
          end

          it "keeps an unsupported matcher unsupported" do
            expect(1).to satisfy { |value| value == 1 }
          end
        end
      RUBY
      rows = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(
        spec_path: spec, repo_root: REPO_ROOT, input_types_and_units: INPUT_TYPES
      ).fetch("expectations")
      perm = rows.find { |row| row.dig("matcher", "name") == "contain_exactly" && row["expected_value"] == [1, 2] && row.dig("matcher", "polarity") == "to" && row["execution_status"] == "passed" }
      match_array = rows.find { |row| row.dig("matcher", "name") == "match_array" }
      containing_exactly = rows.find { |row| row.dig("matcher", "name") == "containing_exactly" }
      collection_containing_exactly = rows.find { |row| row.dig("matcher", "name") == "a_collection_containing_exactly" }
      extra_ok = rows.find { |row| row["expected_value"] == [1, 2] && row.dig("matcher", "polarity") == "not_to" }
      extra = rows.find { |row| row.dig("operation", "raw") == "[1, 2, 3]" && row.dig("matcher", "name") == "contain_exactly" && row.dig("matcher", "polarity") == "to" }
      nonlocal = rows.find { |row| row.dig("matcher", "name") == "contain_exactly" && row["extraction_status"] != "extracted" }
      unsupported = rows.find { |row| row.dig("matcher", "name") == "satisfy" }
      independent = [2, 1]
      assert_equal true, independent.tally == [1, 2].tally
      refute_equal true, [1, 2, 3].tally == [1, 2].tally
      refute_equal [1, 2], independent
      assert_equal "extracted", perm["extraction_status"]
      assert_equal [1, 2], perm["expected_value"]
      assert_equal [2, 1], perm["observed_value"]
      assert_equal "passed", perm["execution_status"]
      assert_equal [1, 2], match_array["expected_value"]
      assert_equal [2, 1], match_array["observed_value"]
      assert_equal "passed", match_array["execution_status"]
      [containing_exactly, collection_containing_exactly].each do |alias_row|
        assert_equal "extracted", alias_row["extraction_status"]
        assert_equal [1, 2], alias_row["expected_value"]
        assert_equal [2, 1], alias_row["observed_value"]
        assert_equal "passed", alias_row["execution_status"]
      end
      assert_equal "passed", extra_ok["execution_status"]
      assert_equal [1, 2], extra["expected_value"]
      assert_equal [1, 2, 3], extra["observed_value"]
      assert_equal "failed", extra["execution_status"]
      refute_equal "passed", extra["execution_status"]
      assert_equal "unsupported_expected_expression", nonlocal["extraction_status"]
      assert_equal "unsupported_matcher", unsupported["extraction_status"]
      refute_equal "extracted", unsupported["extraction_status"]

      path = File.join(dir, "ordered_array_test.rb")
      File.write(path, <<~RUBY)
        require "minitest/autorun"
        class OrderedArrayTest < Minitest::Test
          def test_ordered_equality
            assert_equal [1, 2], [1, 2]
          end

          def test_permutation_is_not_ordered_equality
            assert_equal [1, 2], [2, 1]
          end
        end
      RUBY
      minitest_rows = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path).fetch("expectations")
      ordered = minitest_rows.find { |row| row.dig("matcher", "name") == "assert_equal" && row["execution_status"] == "passed" }
      permuted = minitest_rows.find { |row| row.dig("matcher", "name") == "assert_equal" && row["observed_value"] == [2, 1] }
      assert_equal [1, 2], ordered["expected_value"]
      assert_equal [1, 2], ordered["observed_value"]
      assert_equal "passed", ordered["execution_status"]
      assert_equal [1, 2], permuted["expected_value"]
      assert_equal [2, 1], permuted["observed_value"]
      assert_equal "failed", permuted["execution_status"]
      refute_equal "passed", permuted["execution_status"]
    end
  end

  def test_table_driven_samples_keep_symbol_and_string_values_distinct
    Dir.mktmpdir do |dir|
      tagged = ->(name) { { "type" => "symbol", "name" => name } }
      spec = File.join(dir, "table_symbol_spec.rb")
      File.write(spec, <<~RUBY)
        class Status
          def self.kind(value) = value
        end
        RSpec.describe Status do
          it "uses each row" do
            [[:ok, :ok], ["ok", "ok"]].each do |input, expected|
              expect(Status.kind(input)).to eq(expected)
            end
          end
        end
      RUBY
      independent = Class.new { def self.kind(value) = value }
      assert_equal :ok, independent.kind(:ok)
      assert_equal "ok", independent.kind("ok")
      refute_equal independent.kind(:ok), independent.kind("ok")
      refute :ok == "ok"

      rspec_row = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "Status", target_method: "kind", repo_root: REPO_ROOT
      ).fetch("expectations").first
      rspec_samples = Array(rspec_row["runtime_evidence"]).map { |event| event["sample"] }
      assert_equal "passed", rspec_row["execution_status"]
      assert_equal 2, rspec_samples.length
      refute_includes rspec_samples, nil
      assert_equal({ "args" => [tagged.call("ok")], "expected" => tagged.call("ok") }, rspec_samples[0])
      refute_equal({ "args" => ["ok"], "expected" => "ok" }, rspec_samples[0])
      assert_equal({ "args" => ["ok"], "expected" => "ok" }, rspec_samples[1])
      refute_equal({ "args" => [tagged.call("ok")], "expected" => tagged.call("ok") }, rspec_samples[1])

      path = File.join(dir, "table_symbol_test.rb")
      File.write(path, <<~RUBY)
        require "minitest/autorun"
        class Status
          def self.kind(value) = value
        end
        class StatusTest < Minitest::Test
          def test_rows
            [[:ok, :ok], ["ok", "ok"]].each do |input, expected|
              assert_equal expected, Status.kind(input)
            end
          end
        end
      RUBY
      minitest_row = RailsFormal::RSpecExpectationExtractor.extract_minitest(
        test_path: path, target_class: "Status", target_method: "kind", repo_root: REPO_ROOT
      ).fetch("expectations").first
      minitest_samples = Array(minitest_row["runtime_evidence"]).map { |event| event["sample"] }
      assert_equal "passed", minitest_row["execution_status"]
      assert_equal 2, minitest_samples.length
      refute_includes minitest_samples, nil
      assert_equal({ "args" => [tagged.call("ok")], "expected" => tagged.call("ok") }, minitest_samples[0])
      refute_equal({ "args" => ["ok"], "expected" => "ok" }, minitest_samples[0])
      assert_equal({ "args" => ["ok"], "expected" => "ok" }, minitest_samples[1])
    end
  end

  def test_minitest_does_not_confirm_expectations_when_source_changes_during_execution
    Dir.mktmpdir do |dir|
      path = File.join(dir, "self_modifying_test.rb")
      File.write(path, <<~RUBY)
        require "minitest/autorun"
        class SelfModifyingTest < Minitest::Test
          def test_value
            File.write(__FILE__, "# changed after extraction\\n")
            assert_equal 2, 1 + 1
          end
        end
      RUBY

      result = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path, repo_root: REPO_ROOT)
      row = result.fetch("expectations").find { |expectation| expectation.dig("matcher", "name") == "assert_equal" }
      refute_nil row
      refute_equal "passed", row["execution_status"], "runtime evidence must not confirm a different source revision"
      assert_equal "source_changed_during_observation", result.dig("runtime_probe", "observation_status")
    end
  end

  def test_rspec_does_not_confirm_expectations_when_source_changes_during_execution
    Dir.mktmpdir do |dir|
      path = File.join(dir, "self_modifying_spec.rb")
      File.write(path, <<~RUBY)
        class StableValue
          def self.value = 2
        end
        RSpec.describe StableValue do
          it "changes its source after extraction" do
            File.write(__FILE__, "# changed after extraction\\n")
            expect(StableValue.value).to eq(2)
          end
        end
      RUBY

      result = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: path, target_class: "StableValue", target_method: "value", repo_root: REPO_ROOT
      )
      row = result.fetch("expectations").find { |expectation| expectation.dig("matcher", "name") == "eq" }
      refute_nil row
      refute_equal "passed", row["execution_status"], "runtime evidence must not confirm a different source revision"
      assert_equal "source_changed_during_observation", result.dig("runtime_probe", "observation_status")
    end
  end

  def test_extended_rspec_does_not_confirm_expectations_when_source_changes_during_execution
    Dir.mktmpdir do |dir|
      path = File.join(dir, "self_modifying_extended_spec.rb")
      File.write(path, <<~RUBY)
        class StableExtendedValue
          def self.value = 2
        end
        RSpec.describe StableExtendedValue do
          it "changes its source after extraction" do
            File.write(__FILE__, "# changed after extraction\\n")
            expect(StableExtendedValue.value).to eq(2)
          end
        end
      RUBY

      result = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(
        spec_path: path, target_class: "StableExtendedValue", target_method: "value", repo_root: REPO_ROOT
      )
      row = result.fetch("expectations").find { |expectation| expectation.dig("matcher", "name") == "eq" }
      refute_nil row
      refute_equal "passed", row["execution_status"]
      assert_equal "unknown", row["execution_status"]
      assert_empty row.fetch("runtime_evidence")
      assert_equal "source_changed_during_observation", result.dig("runtime_probe", "observation_status")
      assert_equal 0, result.dig("counts", "success")
    end
  end

  def test_have_attributes_keeps_named_fields_and_rejects_wrong_values
    tagged = ->(name) { { "type" => "symbol", "name" => name } }
    observed = {
      "type" => "hash",
      "entries" => [
        { "key" => tagged.call("n"), "value" => 1 },
        { "key" => tagged.call("label"), "value" => "ok" }
      ]
    }
    pair = { "type" => "hash", "entries" => [{ "key" => tagged.call("n"), "value" => 1 }] }
    wrong = { "type" => "hash", "entries" => [{ "key" => tagged.call("n"), "value" => 2 }] }
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "have_attributes_spec.rb")
      File.write(spec, <<~RUBY)
        Point = Struct.new(:n, :label)
        RSpec.describe "have_attributes" do
          it "keeps a matching attribute and extra fields" do
            expect(Point.new(1, "ok")).to have_attributes(n: 1)
          end

          it "rejects a wrong attribute value" do
            expect(Point.new(1, "ok")).to have_attributes(n: 2)
          end

          it "keeps a non-literal attribute unsupported" do
            expected = 1
            expect(Point.new(1, "ok")).to have_attributes(n: expected)
          end

          it "keeps satisfy unsupported" do
            expect(1).to satisfy { |value| value == 1 }
          end
        end
      RUBY
      independent = Struct.new(:n, :label).new(1, "ok")
      assert_equal 1, independent.n
      refute_equal 2, independent.n
      require "rspec/expectations"
      probe = Class.new { include RSpec::Matchers }.new
      probe.expect(independent).to probe.have_attributes(n: 1)
      bad = false
      begin
        probe.expect(independent).to probe.have_attributes(n: 2)
      rescue RSpec::Expectations::ExpectationNotMetError
        bad = true
      end
      assert bad

      rows = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(
        spec_path: spec, repo_root: REPO_ROOT, input_types_and_units: INPUT_TYPES
      ).fetch("expectations")
      matching = rows.find { |row| row.dig("matcher", "name") == "have_attributes" && row["expected_value"] == pair }
      mistyped = rows.find { |row| row.dig("matcher", "name") == "have_attributes" && row["expected_value"] == wrong }
      nonlocal = rows.find { |row| row.dig("matcher", "name") == "have_attributes" && row["extraction_status"] != "extracted" }
      unsupported = rows.find { |row| row.dig("matcher", "name") == "satisfy" }

      refute_nil matching
      assert_equal "extracted", matching["extraction_status"]
      assert_equal pair, matching["expected_value"]
      refute_equal wrong, matching["expected_value"]
      assert_equal observed, matching["observed_value"]
      refute_equal 1, matching["observed_value"]
      assert_equal "passed", matching["execution_status"]
      refute matching["observation_differs_from_expectation"]

      refute_nil mistyped
      assert_equal wrong, mistyped["expected_value"]
      refute_equal pair, mistyped["expected_value"]
      assert_equal observed, mistyped["observed_value"]
      assert_equal "failed", mistyped["execution_status"]
      refute_equal "passed", mistyped["execution_status"]

      refute_nil nonlocal
      assert_equal "unsupported_expected_expression", nonlocal["extraction_status"]
      refute_equal "extracted", nonlocal["extraction_status"]
      assert_equal "unsupported_matcher", unsupported["extraction_status"]
      refute_equal "extracted", unsupported["extraction_status"]

      work1 = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "Point", target_method: "new", repo_root: REPO_ROOT
      ).fetch("expectations")
      work1_ok = work1.find { |row| row.dig("matcher", "name") == "have_attributes" && row["expected_value"] == pair }
      work1_bad = work1.find { |row| row.dig("matcher", "name") == "have_attributes" && row["expected_value"] == wrong }
      refute_nil work1_ok
      assert_equal "extracted", work1_ok["extraction_status"]
      assert_equal observed, work1_ok["observed_value"]
      assert_equal "passed", work1_ok["execution_status"]
      refute_nil work1_bad
      assert_equal "failed", work1_bad["execution_status"]
      refute_equal "passed", work1_bad["execution_status"]
    end
  end

  def test_script_expect_response_extracts_literal_status_and_keeps_failures_unsuccessful
    Dir.mktmpdir("minitest-expect-response") do |dir|
      helper = <<~'RB'
        def expect_response(action, method, query, user, status, body = nil)
          raise "expected 200, got #{status}" unless status == 200
          raise "unexpected body" if body && body != { "ok" => true }
          status
        end
      RB
      pos = File.join(dir, "pos_test.rb")
      File.write(pos, helper + "expect_response(:balance, \"GET\", \"id=1\", nil, 200, { \"ok\" => true })\n")
      neg = File.join(dir, "neg_test.rb")
      File.write(neg, helper + "expect_response(:balance, \"GET\", \"id=1\", nil, 401)\n")
      body = File.join(dir, "body_test.rb")
      File.write(body, helper + "expect_response(:balance, \"GET\", \"id=1\", nil, 200, { \"ok\" => false })\n")
      dyn = File.join(dir, "dyn_test.rb")
      File.write(dyn, helper + "wanted = 200\nexpect_response(:balance, \"GET\", \"id=1\", nil, wanted)\n")

      assert_equal true, 200 == 200
      refute_equal true, 401 == 200
      refute_equal({ "ok" => true }, { "ok" => false })
      pos_row = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: pos, repo_root: REPO_ROOT).fetch("expectations").first
      neg_row = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: neg, repo_root: REPO_ROOT).fetch("expectations").first
      body_row = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: body, repo_root: REPO_ROOT).fetch("expectations").first
      dyn_row = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: dyn, repo_root: REPO_ROOT).fetch("expectations").first

      assert_equal "extracted", pos_row["extraction_status"]
      refute_equal "unsupported_matcher", pos_row["extraction_status"]
      assert_equal 200, pos_row["expected_value"]
      refute_equal 401, pos_row["expected_value"]
      assert_equal 200, pos_row["observed_value"]
      assert_equal "passed", pos_row["execution_status"]
      assert_equal "failed", neg_row["execution_status"]
      refute_equal "passed", neg_row["execution_status"]
      assert_equal "failed", body_row["execution_status"]
      refute_equal "passed", body_row["execution_status"]
      refute_equal "extracted", dyn_row["extraction_status"]
      assert_equal "unsupported_expected_expression", dyn_row["extraction_status"]
    end
  end

end
