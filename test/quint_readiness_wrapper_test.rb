# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "socket"
require_relative "../lib/rails_formal/verification_portfolio"

# Opt-in launcher checks for the local Windows wrapper. The integration case
# requires the exact npm lockfile install and the locally pinned Apalache.
class QuintReadinessWrapperTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  WRAPPER = File.join(ROOT, "tools/quint-readiness.cmd")
  MODEL = File.join(ROOT, "test/fixtures/quint/exploration_small.qnt")
  VIOLATION_MODEL = File.join(ROOT, "test/fixtures/quint/exploration_small_violation.qnt")
  QUINT_CLI = File.join(ROOT, "tools/quint/node_modules/.bin/quint.cmd")
  APALACHE = File.join(Dir.home, ".quint/apalache-dist-0.62.4/apalache/bin/apalache-mc.bat")

  def wrapper_available?
    File.file?(QUINT_CLI) && File.file?(APALACHE)
  end

  def run_wrapper(*args)
    Open3.capture3(WRAPPER, *args, chdir: ROOT)
  end

  def test_version_delegates_to_the_pinned_quint_cli_without_starting_apalache
    skip "pinned Quint 0.35.0 is not installed" unless File.file?(QUINT_CLI)

    stdout, stderr, status = run_wrapper("--version")

    assert status.success?, stderr
    assert_equal "0.35.0", stdout.strip
    assert_empty stderr
  end

  def test_malformed_server_endpoint_fails_closed
    skip "pinned Quint/Apalache are not installed" unless wrapper_available?

    _stdout, stderr, status = run_wrapper("verify", MODEL, "--backend=apalache", "--server-endpoint=not-an-endpoint")

    refute status.success?
    assert_includes stderr, "unsupported server endpoint"
  end

  def test_busy_endpoint_is_not_reused_or_killed
    skip "pinned Quint/Apalache are not installed" unless wrapper_available?

    TCPServer.open("127.0.0.1", 0) do |server|
      port = server.addr.fetch(1)
      _stdout, stderr, status = run_wrapper("verify", MODEL, "--backend=apalache", "--server-endpoint=127.0.0.1:#{port}")

      refute status.success?
      assert_includes stderr, "refusing to use already occupied endpoint"
      assert server.fileno >= 0, "the wrapper must leave the caller's listener open"
    end
  end

  def test_tlc_backend_waits_for_owned_server_and_returns_its_graph_result
    skip "pinned Quint 0.35.0 is not installed" unless File.file?(QUINT_CLI)

    stdout, stderr, status = run_wrapper("verify", MODEL, "--backend=tlc")
    output = stdout + stderr

    assert status.success?, output
    assert_includes output, "[TLC] Running TLC model checker..."
    assert_includes output, "Model checking completed. No error has been found."
    assert_match(/3 distinct states found/, output)
    assert_includes output, "[ok] No violation found"
    port = output[/The Apalache server is running on port (\d+)/, 1]
    refute_nil port, output
    assert_raises(SystemCallError) { TCPSocket.new("127.0.0.1", Integer(port)) }
  end

  def test_real_apalache_readiness_and_bounded_output
    skip "set QUINT_READINESS_INTEGRATION=1 to start the pinned Apalache server" unless ENV["QUINT_READINESS_INTEGRATION"] == "1"
    skip "pinned Quint 0.35.0 / Apalache 0.62.4 are not installed" unless wrapper_available?

    stdout, stderr, status = run_wrapper("verify", MODEL, "--backend=apalache", "--max-steps=2")
    output = stdout + stderr

    assert status.success?, output
    assert_includes output, "[ok] No violation found"
    assert_includes output, "APALACHE version: 0.62.4"
    assert_includes output, "The Apalache server is running on port"
    assert_includes output, "PASS #13: BoundedChecker"
    assert_match(/State 2:/, output)
    parsed = RailsFormal::VerificationPortfolio.parse_bounded_output(status.exitstatus, output,
                                                                     timed_out: false, depth: 2)
    assert_equal "safe", parsed.fetch("result")
    assert_equal 3, parsed.dig("coverage", "states")
    assert_equal 3, parsed.dig("coverage", "transitions")
    assert_equal "tool", parsed.dig("coverage", "source")
    port = output[/The Apalache server is running on port (\d+)/, 1]
    refute_nil port, output
    assert_raises(SystemCallError) { TCPSocket.new("127.0.0.1", Integer(port)) }
    # The server log reports the actual bounded trace levels. This test does
    # not turn them into a count of the full reachable state graph.
  end

  def test_real_counterexample_still_fails_and_owned_server_is_cleaned_up
    skip "set QUINT_READINESS_INTEGRATION=1 to start the pinned Apalache server" unless ENV["QUINT_READINESS_INTEGRATION"] == "1"
    skip "pinned Quint 0.35.0 / Apalache 0.62.4 are not installed" unless wrapper_available?

    stdout, stderr, status = run_wrapper("verify", VIOLATION_MODEL, "--backend=apalache", "--max-steps=2")
    output = stdout + stderr

    refute status.success?, output
    parsed = RailsFormal::VerificationPortfolio.parse_bounded_output(status.exitstatus, output,
                                                                     timed_out: false, depth: 2)
    assert_equal "violation", parsed.fetch("result"), output
    assert_match(/Invariant .* is violated|\[violation\]|The outcome is:\s*Error|Found an issue/i, output)
    port = output[/The Apalache server is running on port (\d+)/, 1]
    refute_nil port, output
    assert_raises(SystemCallError) { TCPSocket.new("127.0.0.1", Integer(port)) }
  end
end
