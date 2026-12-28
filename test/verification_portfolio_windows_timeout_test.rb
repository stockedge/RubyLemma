# frozen_string_literal: true

require "minitest/autorun"
require "rbconfig"
require_relative "../lib/rails_formal/verification_portfolio"

class VerificationPortfolioWindowsTimeoutTest < Minitest::Test
  def test_permission_denial_returns_finite_unknown_timeout
    runner = RailsFormal::VerificationPortfolio::MutationRunner.new(Dir.pwd)
    spec = { "command" => [RbConfig.ruby, "-e", "sleep 0.5"], "adapter" => "generic" }
    started = Process.clock_gettime(Process::CLOCK_MONOTONIC)

    result = with_process_kill(->(_signal, _pid) { raise Errno::EPERM }) do
      runner.send(:run_method, spec, timeout_seconds: 0.05)
    end

    elapsed = Process.clock_gettime(Process::CLOCK_MONOTONIC) - started
    assert_operator elapsed, :<, 0.4
    assert_equal "unknown", result.fetch("classification")
    assert_equal "timeout", result.fetch("reason")
    assert_equal "permission_denied", result.dig("structured", "termination")
    assert_nil result.fetch("exit_status")
    sleep 0.6
  end

  def test_inherited_pipes_do_not_turn_an_exited_parent_into_a_success
    runner = RailsFormal::VerificationPortfolio::MutationRunner.new(Dir.pwd)
    script = 'spawn(RbConfig.ruby, "-e", "sleep 3", out: STDOUT, err: STDERR)'
    spec = { "command" => [RbConfig.ruby, "-rrbconfig", "-e", script], "adapter" => "generic" }
    result = runner.send(:run_method, spec, timeout_seconds: 1)

    assert_equal 0, result.fetch("exit_status")
    assert_equal "unknown", result.fetch("classification")
    assert_equal "timeout", result.fetch("reason")
    assert_operator result.fetch("duration_seconds"), :<, 2.5
  end

  private

  def with_process_kill(replacement)
    spawn = Process.method(:spawn)
    Process.define_singleton_method(:spawn) do |*args, **options|
      raise Errno::EACCES if args.first == "taskkill"

      spawn.call(*args, **options)
    end
    original = Process.method(:kill)
    Process.define_singleton_method(:kill, &replacement)
    yield
  ensure
    Process.define_singleton_method(:spawn, spawn)
    Process.define_singleton_method(:kill, original)
  end
end
