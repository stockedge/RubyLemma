# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require "fileutils"
require_relative "../lib/rails_formal/rspec_expectation_extractor"

# G0 negative tests for expectation reachability evidence.
# A statically visible expectation inside a branch that is not taken must not
# receive runtime success evidence, and mutating only the branch condition must
# flip the reachability/outcome of exactly that expectation.
class RspecReachabilityEvidenceTest < Minitest::Test
  REPO_ROOT = File.expand_path("..", __dir__)
  RAILS_DIR = File.join(REPO_ROOT, "rails_example")
  RUBY34 = File.file?("C:/Ruby34-x64/bin/ruby.exe") ? "C:/Ruby34-x64/bin/ruby.exe" : RbConfig.ruby

  RSPEC_TEMPLATE = <<~RUBY
    RSpec.describe "reachability evidence" do
      it "observes only the executed expectation" do
        expect(1 + 1).to eq(2)
        expect(1 + 1).to eq(3) if %<condition>s
      end
    end
  RUBY

  MINITEST_TEMPLATE = <<~RUBY
    # frozen_string_literal: true
    require "minitest/autorun"

    class ReachabilityMinitestFixture < Minitest::Test
      def test_observes_only_the_executed_assertion
        assert_equal 2, 1 + 1
        assert_equal 3, 1 + 1 if %<condition>s
      end
    end
  RUBY

  def write_spec(dir, condition)
    path = File.join(dir, "reachability_spec.rb")
    File.write(path, format(RSPEC_TEMPLATE, condition: condition), encoding: "utf-8")
    path
  end

  def write_minitest(dir, condition)
    path = File.join(dir, "reachability_minitest.rb")
    File.write(path, format(MINITEST_TEMPLATE, condition: condition), encoding: "utf-8")
    path
  end

  def assert_explicit_metadata(exps)
    %w[setup input_types_and_units preconditions stubs_and_mocks].each do |key|
      assert exps.all? { |e| e.key?(key) }, "every expectation must carry explicit #{key}"
    end
    assert exps.all? { |e| e["setup"].is_a?(Array) }
    assert exps.all? { |e| e["input_types_and_units"].is_a?(Hash) }
    assert exps.all? { |e| e["preconditions"].is_a?(Array) }
    assert exps.all? { |e| e["stubs_and_mocks"].is_a?(Array) }
  end

  def test_rspec_if_false_keeps_static_candidate_without_success_evidence
    Dir.mktmpdir("rspec-reach-false") do |dir|
      spec = write_spec(dir, "false")
      res = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec,
        target_class: "ReachabilityDummy",
        target_method: "value",
        repo_root: REPO_ROOT
      )

      exps = res.fetch("expectations")
      assert_equal 2, exps.length, "both statically visible expects must remain candidates"
      assert_explicit_metadata(exps)
      executed, unexecuted = exps

      assert_equal "extracted", executed["extraction_status"]
      assert_equal "passed", executed["execution_status"], "only the executed expectation has success evidence"
      assert_equal 2, executed["observed_value"]
      assert_equal 1, executed.fetch("runtime_evidence").length
      assert_equal 1, executed.dig("runtime_evidence", 0, "iteration")

      assert_equal "extracted", unexecuted["extraction_status"], "unreached static candidate is not dropped"
      assert_equal "not_reached", unexecuted["execution_status"]
      assert_equal true, unexecuted["hypothesis_only"]
      assert_nil unexecuted["observed_value"]
      assert_equal "not_observed", unexecuted["observation_status"]
      assert_equal false, unexecuted["observation_differs_from_expectation"]
      assert_empty unexecuted.fetch("runtime_evidence")
      refute_nil unexecuted["source_location"]["line"], "original source location must be retained"
      refute_empty unexecuted["unsupported_reason"].to_s

      counts = res.fetch("counts")
      assert_equal 2, counts["static_candidates"]
      assert_equal 1, counts["runtime_confirmed"]
      assert_equal 1, counts["success"]
      assert_equal 1, counts["passed"]
      assert_equal 1, counts["not_reached"]
      assert_equal "executed", res["spec_execution_status"]
    end
  end

  def test_rspec_condition_true_mutation_fails_only_the_second_expectation
    Dir.mktmpdir("rspec-reach-true") do |dir|
      spec = write_spec(dir, "true")
      res = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec,
        target_class: "ReachabilityDummy",
        target_method: "value",
        repo_root: REPO_ROOT
      )

      exps = res.fetch("expectations")
      assert_equal 2, exps.length
      first, second = exps

      assert_equal "passed", first["execution_status"]
      assert_equal "failed", second["execution_status"]
      assert_equal 3, second["expected_value"]
      assert_equal 2, second["observed_value"]
      assert_equal true, second["observation_differs_from_expectation"]
      assert_equal "observed", second["observation_status"]
      assert_equal 1, first.dig("runtime_evidence", 0, "iteration")
      assert_equal 1, second.dig("runtime_evidence", 0, "iteration")

      assert_equal 2, res.dig("counts", "static_candidates")
      assert_equal 2, res.dig("counts", "runtime_confirmed")
      assert_equal 1, res.dig("counts", "success")
      assert_equal 1, res.dig("counts", "failed")
      refute_equal 0, res.dig("runtime_probe", "exit_code")
    end
  end

  def test_rspec_runtime_condition_not_just_static_literal
    false_condition = "ReachabilityDummy.respond_to?(:approvable?) && false"
    Dir.mktmpdir("rspec-runtime-false") do |dir|
      spec = write_spec(dir, false_condition)
      res = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec,
        target_class: "ReachabilityDummy",
        target_method: "value",
        repo_root: REPO_ROOT
      )
      exps = res.fetch("expectations")
      assert_equal "passed", exps[0]["execution_status"]
      assert_equal "not_reached", exps[1]["execution_status"]
      assert_nil exps[1]["observed_value"]
      assert_equal 1, res.dig("counts", "runtime_confirmed")
    end

    true_condition = "[1, 2].sum == 3"
    Dir.mktmpdir("rspec-runtime-true") do |dir|
      spec = write_spec(dir, true_condition)
      res = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec,
        target_class: "ReachabilityDummy",
        target_method: "value",
        repo_root: REPO_ROOT
      )
      exps = res.fetch("expectations")
      assert_equal "passed", exps[0]["execution_status"]
      assert_equal "failed", exps[1]["execution_status"]
      assert_equal 2, res.dig("counts", "runtime_confirmed")
      assert_equal 1, res.dig("counts", "failed")
    end
  end

  def test_minitest_if_false_keeps_static_candidate_without_success_evidence
    Dir.mktmpdir("minitest-reach-false") do |dir|
      test_path = write_minitest(dir, "false")
      res = RailsFormal::RSpecExpectationExtractor.extract_minitest(
        test_path: test_path,
        repo_root: REPO_ROOT
      )

      exps = res.fetch("expectations")
      assert_equal 2, exps.length
      assert_explicit_metadata(exps)
      executed, unexecuted = exps
      assert_equal "passed", executed["execution_status"]
      assert_equal 1, executed.fetch("runtime_evidence").length

      assert_equal "not_reached", unexecuted["execution_status"]
      assert_equal true, unexecuted["hypothesis_only"]
      assert_nil unexecuted["observed_value"]
      assert_equal "not_observed", unexecuted["observation_status"]
      assert_empty unexecuted.fetch("runtime_evidence")
      refute_nil unexecuted["source_location"]["line"]

      counts = res.fetch("counts")
      assert_equal 2, counts["static_candidates"]
      assert_equal 1, counts["runtime_confirmed"]
      assert_equal 1, counts["success"]
      assert_equal 1, counts["passed"]
      assert_equal 1, counts["not_reached"]
    end
  end

  def test_minitest_condition_true_mutation_fails_only_the_second_assertion
    Dir.mktmpdir("minitest-reach-true") do |dir|
      test_path = write_minitest(dir, "true")
      res = RailsFormal::RSpecExpectationExtractor.extract_minitest(
        test_path: test_path,
        repo_root: REPO_ROOT
      )
      exps = res.fetch("expectations")
      assert_equal 2, exps.length
      assert_equal "passed", exps[0]["execution_status"]
      assert_equal "failed", exps[1]["execution_status"]
      assert_equal 2, res.dig("counts", "runtime_confirmed")
      assert_equal 1, res.dig("counts", "failed")
      assert_equal false, res.dig("runtime_probe", "passed")
      refute_equal 0, res.dig("runtime_probe", "exit_code")
    end
  end

  def test_minitest_runtime_condition_not_just_static_literal
    Dir.mktmpdir("minitest-runtime-false") do |dir|
      test_path = write_minitest(dir, "\"[1, 2].sum == 4\" && false")
      # Use an expression whose truth value is only known while the test runs.
      source = File.read(test_path, encoding: "utf-8").sub(
        "assert_equal 3, 1 + 2 if \"[1, 2].sum == 4\" && false",
        "condition_value = [1, 2].sum == 4\n        assert_equal 3, 1 + 1 if condition_value"
      )
      File.write(test_path, source, encoding: "utf-8")
      res = RailsFormal::RSpecExpectationExtractor.extract_minitest(
        test_path: test_path,
        repo_root: REPO_ROOT
      )
      exps = res.fetch("expectations")
      assert_equal "passed", exps[0]["execution_status"]
      assert_equal "not_reached", exps[1]["execution_status"]
      assert_equal 1, res.dig("counts", "runtime_confirmed")
    end
  end

  def test_observation_does_not_change_result_or_side_effects
    Dir.mktmpdir("rspec-observer-noninterference") do |dir|
      side_effect = File.join(dir, "side_effect.log")
      spec = File.join(dir, "noninterference_spec.rb")
      File.write(spec, <<~RUBY, encoding: "utf-8")
        RSpec.describe "observer non-interference" do
          it "evaluates each expect and side effect exactly once" do
            calls = 0
            value = begin
              calls += 1
              calls
            end
            expect(value).to eq(1)
            expect(calls).to eq(1)
            File.open(ENV.fetch("REACHABILITY_SIDE_EFFECT"), "a") { |f| f.write("run\\n") }
          end
        end
      RUBY

      plain_env = {
        "BUNDLE_GEMFILE" => File.join(RAILS_DIR, "Gemfile"),
        "REACHABILITY_SIDE_EFFECT" => side_effect
      }
      plain_out, plain_err, plain_st = Open3.capture3(
        plain_env, RUBY34, "-rbundler/setup", "-S", "rspec", "--format", "json", spec,
        chdir: RAILS_DIR
      )
      assert plain_st.success?, "plain RSpec must pass: #{plain_out} #{plain_err}"
      plain_lines = File.readlines(side_effect, chomp: true)

      File.delete(side_effect)
      ENV["REACHABILITY_SIDE_EFFECT"] = side_effect
      begin
        observed = RailsFormal::RSpecExpectationExtractor.observe_isolated_rspec(
          spec_path: spec,
          target_class: "ReachabilityDummy",
          target_method: "value",
          repo_root: REPO_ROOT
        )
      ensure
        ENV.delete("REACHABILITY_SIDE_EFFECT")
      end
      observed_lines = File.readlines(side_effect, chomp: true)

      assert_equal 0, observed["exit_code"]
      assert_equal plain_st.exitstatus, observed["exit_code"]
      assert_equal 1, plain_lines.length
      assert_equal plain_lines, observed_lines
      assert_equal "passed", observed.fetch("examples").first["status"]
    end
  end
end
