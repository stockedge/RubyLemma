# frozen_string_literal: true

require "digest"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"

# Independent expectation test for the AXON-04 neutral candidate exchange
# fixture. Expected outcomes come only from expectations.json; the implementation
# is exercised through the public CLI subprocess.
class Axon04IndependentExpectationTest < Minitest::Test
  ROOT = File.expand_path("../../../..", __dir__)
  FIXTURE = __dir__
  PLAN = File.join(FIXTURE, "plan.json")
  RESPONSES = File.join(FIXTURE, "recorded_responses.json")
  EXPECTATIONS = JSON.parse(File.read(File.join(FIXTURE, "expectations.json"), encoding: "utf-8"))
  PLAN_DOCUMENT = JSON.parse(File.read(PLAN, encoding: "utf-8"))

  EXPECTATIONS.fetch("scenarios").each do |scenario_id, providers|
    providers.each do |provider_id, expected|
      define_method("test_#{scenario_id}_#{provider_id.tr('-', '_')}") do
        stdout, stderr, status = Open3.capture3(
          RbConfig.ruby, "tools/candidate_exchange.rb", "replay",
          "--plan", PLAN, "--responses", RESPONSES,
          "--scenario", scenario_id, "--provider-id", provider_id,
          chdir: ROOT
        )
        assert_equal expected.fetch("exit_code"), status.exitstatus,
                     "scenario=#{scenario_id} provider=#{provider_id} stderr=#{stderr}"
        document = JSON.parse(stdout)

        assert_equal expected.fetch("status"), document.fetch("status")
        assert_equal expected.fetch("reason"), document.fetch("reason")
        assert_equal expected.fetch("attempts"), document.dig("usage", "attempts")
        assert_equal expected.fetch("outcomes"), document.fetch("attempts").map { |row| row.fetch("outcome") }
        assert_equal expected.fetch("failure_reasons"),
                     document.fetch("failures").map { |row| row.fetch("reason") }
        if expected.fetch("accepted_candidate_sha256").nil?
          assert_nil document.fetch("accepted_candidate_sha256")
          assert_nil document.fetch("accepted_candidate")
        else
          assert_equal expected.fetch("accepted_candidate_sha256"), document.fetch("accepted_candidate_sha256")
          refute_nil document.fetch("accepted_candidate")
        end
        assert_equal expected.fetch("provider_kind"), document.dig("provider", "kind")
        assert_equal expected.fetch("execution_modes"), document.fetch("execution_modes")
        assert_equal expected.fetch("real_model_execution"), document.fetch("real_model_execution")
        assert_equal expected.fetch("offline_reproduction"), document.fetch("offline_reproduction")
        assert_equal expected.fetch("total_cost_units"), document.dig("usage", "cost_units")
        if expected.fetch("total_elapsed_ms").nil?
          assert_operator document.dig("usage", "elapsed_ms"), :>=, 0
        else
          assert_equal expected.fetch("total_elapsed_ms"), document.dig("usage", "elapsed_ms")
        end
        assert_in_delta expected.fetch("candidate_acceptance_rate"),
                        document.dig("generator_metrics", "candidate_acceptance_rate"), 1e-12

        (expected["failure_counterexamples"] || {}).each do |attempt, counterexample|
          failure = document.fetch("failures").find { |row| row.fetch("attempt") == attempt.to_i }
          refute_nil failure, "missing failure attempt #{attempt}"
          assert_equal counterexample, failure.fetch("counterexample")
        end
      end
    end
  end

  def test_checker_snapshot_digests_match_independent_expectations
    EXPECTATIONS.fetch("checker_files").each do |relative, expected|
      actual = File.binread(File.join(ROOT, relative)).then { |data| Digest::SHA256.hexdigest(data) }
      assert_equal expected, actual, relative
    end
    assert_equal EXPECTATIONS.fetch("checker_files"),
                 PLAN_DOCUMENT.dig("checker", "files")
  end

  def test_plan_declares_recorded_responses_as_offline_not_real_model_execution
    recorded = JSON.parse(File.read(RESPONSES, encoding: "utf-8"))
    assert_equal false, recorded.fetch("real_model_execution")
    assert_equal "recorded_offline", recorded.fetch("execution_mode")
  end
end
