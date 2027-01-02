# frozen_string_literal: true

require "minitest/autorun"
require "rbconfig"
require_relative "../lib/ml50/native_batch"

class ML50LocalTimeoutTest < Minitest::Test
  SDK = ML50::AdapterSDK
  BATCH = ML50::NativeBatch
  FACTOR_ENV = SDK::LOCAL_TIMEOUT_FACTOR_ENV

  def with_factor(value)
    previous = ENV[FACTOR_ENV]
    value.nil? ? ENV.delete(FACTOR_ENV) : ENV[FACTOR_ENV] = value
    yield
  ensure
    previous.nil? ? ENV.delete(FACTOR_ENV) : ENV[FACTOR_ENV] = previous
  end

  def capture_timeout_budget
    original = Timeout.method(:timeout)
    observed = []
    Timeout.define_singleton_method(:timeout) do |seconds, &block|
      observed << seconds
      block.call
    end
    yield observed
  ensure
    Timeout.define_singleton_method(:timeout, original)
  end

  def test_implicit_budgets_scale_and_explicit_budgets_do_not
    with_factor("4") do
      assert_equal 40, SDK.resolve_timeout_seconds(nil, default_seconds: 10)
      assert_equal 240_000, SDK.resolve_timeout_ms(nil, default_ms: 60_000)
      assert_equal 7, SDK.resolve_timeout_seconds(7, default_seconds: 10)
      assert_equal 321, SDK.resolve_timeout_ms(321, default_ms: 60_000)
    end
  end

  def test_factor_is_bounded_and_explicit_limits_ignore_it
    %w[0 11 1.5 ten].each do |invalid|
      with_factor(invalid) do
        assert_raises(ArgumentError) { SDK.resolve_timeout_seconds(nil, default_seconds: 10) }
        assert_equal 123, SDK.resolve_timeout_ms(123, default_ms: 60_000)
      end
    end
    with_factor(nil) { assert_equal 1, SDK.local_timeout_factor }
    with_factor("10") { assert_equal 10, SDK.local_timeout_factor }
  end

  def test_sandbox_uses_scaled_default_and_preserves_explicit_timeout
    with_factor("3") do
      capture_timeout_budget do |observed|
        result = SDK.run_sandboxed([RbConfig.ruby, "-e", "exit 0"])
        assert_equal "ok", result.fetch("status")
        assert_equal [30], observed
      end

      capture_timeout_budget do |observed|
        result = SDK.run_sandboxed([RbConfig.ruby, "-e", "exit 0"], timeout_seconds: 0.75)
        assert_equal "ok", result.fetch("status")
        assert_equal [0.75], observed
      end
    end
  end

  def test_native_batch_logs_actual_opt_in_budget
    rows = [{ "unit" => 4, "qty" => 5 }]
    with_factor("2") do
      result = BATCH.run("ruby", ["unit * qty", "0", "0", "0"], rows)
      assert_equal "ok", result.fetch("status")
      assert_equal ["timeout_ms" => 120_000, "timeout_factor" => 2],
                   result.fetch("commands").map { |command| command.slice("timeout_ms", "timeout_factor") }
    end
  end

  def test_native_batch_explicit_timeout_ignores_factor_and_is_not_relabelled
    rows = [{ "unit" => 4, "qty" => 5 }]
    with_factor("10") do
      result = BATCH.run("ruby", ["unit * qty", "0", "0", "0"], rows, timeout_ms: 15_000)
      assert_equal "ok", result.fetch("status")
      refute result.fetch("commands").first.key?("timeout_ms")
      refute result.fetch("commands").first.key?("timeout_factor")
    end
  end
end
