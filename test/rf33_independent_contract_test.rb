# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/rf33_independent_contract"
require_relative "../lib/rails_formal/request_portfolio"

class Rf33IndependentContractTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  PORTFOLIO = RailsFormal::VerificationPortfolio
  RUNNER = PORTFOLIO.const_get(:RequestRunner, false)

  def observed_result
    Dir.mktmpdir("rf33-independent") do |dir|
      path = File.join(dir, "observations.json")
      env = { "RF33_RESULTS" => path }
      output, status = Open3.capture2e(env, RbConfig.ruby, "test/rf33_request_replay_test.rb",
                                       "--name", "test_replay_live_rails_requests_in_quint", "--seed", "33",
                                       chdir: ROOT)
      assert status.success?, output.lines.last(20).join
      assert File.file?(path), "the real Rails/Quint run must publish its output"
      return JSON.parse(File.binread(path))
    end
  end

  def test_real_seeded_rows_match_oracle_and_negative_controls_are_rejected
    result = observed_result
    portfolio_runner = RUNNER.new
    report = portfolio_runner.send(:verify_independent_observations!, result)
    assert_equal "observations_match", report.fetch("status")
    assert_equal false, report.fetch("close_allowed")
    assert_equal false, report.fetch("attestation")
    assert_equal 32, report.fetch("histories")
    assert_equal 160, report.fetch("calls")
    assert_operator report.fetch("created"), :>, 0
    assert_operator report.fetch("replayed"), :>, 0
    assert_operator report.fetch("conflicted"), :>, 0

    bad_retry = Marshal.load(Marshal.dump(result))
    conflict = bad_retry.fetch("traces").flatten.find { |row| row.fetch("status") == 409 }
    conflict["status"] = 200
    assert_raises(PORTFOLIO::InvalidPlan) { portfolio_runner.send(:verify_independent_observations!, bad_retry) }

    bad_quint = Marshal.load(Marshal.dump(result))
    bad_quint.fetch("quint")[0][1] = 409
    assert_raises(PORTFOLIO::InvalidPlan) { portfolio_runner.send(:verify_independent_observations!, bad_quint) }

    missing_quint = Marshal.load(Marshal.dump(result))
    missing_quint.fetch("commands").reject! { |row| row.fetch("argv").any? { |arg| arg.start_with?("--seed=33") } }
    assert_raises(PORTFOLIO::InvalidPlan) { portfolio_runner.send(:verify_independent_observations!, missing_quint) }

    wrong_rails = Marshal.load(Marshal.dump(result))
    rails_command = wrong_rails.fetch("commands").find { |row| row.fetch("argv").include?("spec/request_idempotency_property_spec.rb") }
    rails_command.fetch("argv")[rails_command.fetch("argv").index("spec/request_idempotency_property_spec.rb")] =
      "spec/unrelated_property_spec.rb"
    assert_includes rails_command.fetch("argv"), "33"
    assert_raises(PORTFOLIO::InvalidPlan) { portfolio_runner.send(:verify_independent_observations!, wrong_rails) }

    wrong_quint = Marshal.load(Marshal.dump(result))
    quint_command = wrong_quint.fetch("commands").find { |row| row.fetch("argv")[1] == "run" }
    quint_command.fetch("argv")[1] = "inspect"
    assert_includes quint_command.fetch("argv"), "--seed=33"
    assert_raises(PORTFOLIO::InvalidPlan) { portfolio_runner.send(:verify_independent_observations!, wrong_quint) }
  end
end
