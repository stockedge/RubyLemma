# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/ml50ir/common"
require_relative "../lib/ml50ir/hardware"

class Ml50irHardwareTest < Minitest::Test
  ROOT = ML50IR::ROOT
  FIXTURES = File.join(ROOT, "test", "fixtures", "ml50ir")

  def setup
    @cases = ML50IR.read_json(File.join(FIXTURES, "hardware_cases.json"))
  end

  def test_four_valued_logic_table
    @cases.fetch("logic_table").each do |entry|
      observed = case entry.fetch("op")
                 when "and" then ML50IR::Hardware.and4(entry.fetch("a").to_sym, entry.fetch("b").to_sym)
                 when "or" then ML50IR::Hardware.or4(entry.fetch("a").to_sym, entry.fetch("b").to_sym)
                 when "not" then ML50IR::Hardware.not4(entry.fetch("a").to_sym)
                 end
      assert_equal entry.fetch("expected").to_sym, observed, entry.inspect
    end
  end

  def test_delta_cycle_settling_and_combinational_loop
    env, stabilized = ML50IR::Hardware.settle(10, ML50IR::Hardware::ACYCLIC_GATES,
                                              ML50IR::Hardware::ACYCLIC_INIT)
    assert stabilized, "acyclic netlist must settle"
    assert_equal :l0, ML50IR::Hardware.env_get(env, 1)
    assert_equal :l0, ML50IR::Hardware.env_get(env, 2)

    _loop_env, loop_stabilized = ML50IR::Hardware.settle(4, ML50IR::Hardware::LOOP_GATES,
                                                         ML50IR::Hardware::LOOP_INIT)
    refute loop_stabilized, "combinational loop must exhaust fuel, not report success"
  end

  def test_multiple_drivers_are_unsupported
    result = ML50IR::Hardware.analyze_drivers(ML50IR::Hardware::MULTI_DRIVER_GATES)
    assert_equal "unsupported", result.fetch("status")
    assert_match(/multiple drivers/, result.fetch("reason"))
    assert_equal "ok", ML50IR::Hardware.analyze_drivers(ML50IR::Hardware::ACYCLIC_GATES).fetch("status")
  end

  def test_plc_scan_cycle_and_safety_invariant
    outputs = ML50IR::Hardware.scan_trace(ML50IR::Hardware.initial_plc,
                                          ML50IR::Hardware::PLC_INPUTS).map(&:output)
    assert_equal @cases.dig("plc", "expected_outputs"), outputs
    assert ML50IR::Hardware.scan_preserves_invariant?, "output must imply input && safety in every scan"
    assert @cases.dig("plc", "invariant_expected")
  end

  def test_update_order_is_observable
    sync = ML50IR::Hardware.sync_step(ML50IR::Hardware.two_state0)
    async = ML50IR::Hardware.async_step(ML50IR::Hardware.two_state0)
    assert_equal false, sync.a
    assert_equal true, sync.b
    assert_equal false, async.a
    assert_equal false, async.b
    refute_equal sync, async
    assert ML50IR::Hardware.update_order_differs?
  end

  def test_unsupported_constructs_are_explicit
    @cases.fetch("unsupported").each do |construct|
      result = ML50IR::Hardware.construct_support(construct)
      assert_equal "unsupported", result.fetch("status"), construct
      refute_empty result.fetch("reason")
    end
    assert_equal "ok", ML50IR::Hardware.construct_support("sequential").fetch("status")
  end

  def test_hardware_and_vendor_simulator_claims_are_separate
    guarantee = ML50IR::Hardware.neutral_guarantee
    refute guarantee.fetch("hardware_verified")
    refute guarantee.fetch("vendor_simulator_verified")
    assert guarantee.fetch("neutral_reference_simulator_verified")

    status = ML50IR::Hardware.vendor_simulator_status(ML50IR.toolchain)
    assert_includes %w[blocked available_but_not_integrated], status.fetch("status")
    refute_equal "verified", status.fetch("status")
  end

  def test_lean_executable_fixture_reports
    result = ML50IR.run(["lake", "env", "lean", "test/ml50ir_lean_check.lean"], timeout: 240, chdir: ROOT)
    assert result.success?, result.stderr
    %w[
      hardware-acyclic-ok hardware-loop-ok hardware-plc-ok hardware-update-order-ok
    ].each { |report| assert_includes result.stdout, report }
  end
end
