# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/ml50ir/common"
require_relative "../lib/ml50ir/external"

class Ml50irExternalTest < Minitest::Test
  def self.runner
    @runner ||= ML50IR::ExternalRunner.new.run_all
  end

  def runner
    self.class.runner
  end

  def check(id)
    runner.checks.find { |entry| entry.fetch("id") == id } ||
      flunk("missing external check #{id}")
  end

  def test_z3_adapter_real_solver_answers_and_unknown
    if runner.toolchain.dig("wsl_z3", "available")
      assert_equal "verified", check("z3.range_guard_valid").fetch("verdict")
      assert_equal "violated", check("z3.false_claim_sat").fetch("verdict")
      assert_equal "unknown", check("z3.unknown_propagation").fetch("verdict")
    else
      %w[z3.range_guard_valid z3.false_claim_sat z3.unknown_propagation].each do |id|
        assert_equal "unavailable", check(id).fetch("verdict")
      end
    end
  end

  def test_c_sanitizer_adapter
    if runner.toolchain.dig("wsl_gcc", "available")
      assert_equal "verified", check("c.safe.asan").fetch("verdict")
      assert_equal "verified", check("c.uaf.asan").fetch("verdict")
      assert_equal "verified", check("c.oob.asan").fetch("verdict")
      assert_equal "verified", check("c.double_free.asan").fetch("verdict")
    else
      assert_equal "unavailable", check("c.safe.asan").fetch("verdict")
    end
    assert_equal "unavailable", check("c.uninit.native_detector").fetch("verdict"),
                 "ASan does not detect uninitialised reads; do not claim it does"
  end

  def test_rust_borrow_adapter
    if runner.toolchain.dig("rustc", "available")
      assert_equal "verified", check("rust.safe.compile").fetch("verdict")
      assert_equal "verified", check("rust.borrow_rejection").fetch("verdict")
      assert_match(/E0382/, check("rust.borrow_rejection").fetch("detail"))
    else
      assert_equal "unavailable", check("rust.safe.compile").fetch("verdict")
    end
  end

  def test_lean_kernel_adapter
    return unless runner.toolchain.dig("lean", "available")

    assert_equal "verified", check("lean.memory_theorems").fetch("verdict")
    assert_equal "verified", check("lean.refinement_theorems").fetch("verdict")
  end

  def test_blocked_candidates_are_unavailable_and_not_verified
    {
      "aeneas.charon.available" => "aeneas",
      "k.available" => "k",
      "llvm.available" => "llvm",
      "swipl.available" => "swipl",
      "ghc.available" => "ghc",
      "iverilog.available" => "iverilog",
      "verilator.available" => "verilator",
      "yosys.available" => "yosys"
    }.each do |id, tool|
      available = runner.toolchain.dig(tool, "available")
      entry = check(id)
      if available
        refute_equal "unavailable", entry.fetch("verdict")
      else
        assert_equal "unavailable", entry.fetch("verdict"), id
      end
      refute_equal "verified", entry.fetch("verdict") unless available
    end
  end

  def test_gates_fail_closed_on_unknown_timeout_and_unavailable
    gates = runner.evidence.fetch("gates")
    assert_equal "verified", gates.fetch("memory_safe_c")
    assert_equal "verified", gates.fetch("refinement_c")
    assert_equal "unavailable", gates.fetch("memory_uninit_native")
    assert_equal "unavailable", gates.fetch("refinement_aeneas")
    assert_equal "unavailable", gates.fetch("logic_native_prolog")
    assert_equal "unavailable", gates.fetch("logic_native_haskell")
    refute_equal "verified", gates.fetch("hardware_vendor_simulator")
    assert_equal "timeout", gates.fetch("timeout_propagation")
    assert_equal "unknown", gates.fetch("unknown_propagation")
  end

  def test_evidence_binds_commands_versions_and_hashes
    runner.checks.each do |entry|
      assert entry["id"].is_a?(String)
      assert entry["command"].is_a?(String), entry["id"]
      assert entry["trust"].is_a?(String), entry["id"]
      assert entry["timeout_ms"].is_a?(Integer), entry["id"]
      assert_equal 64, entry.fetch("output_sha256").length, entry["id"]
    end
    refute_empty runner.toolchain.fetch("ruby").fetch("version")
    assert runner.toolchain.fetch("lean").key?("available")
    assert runner.toolchain.fetch("rustc").key?("available")
  end

  def test_timeout_and_unknown_are_recorded_as_such
    assert_equal "timeout", check("synthetic.timeout").fetch("verdict")
    assert_equal "unknown", check("synthetic.unknown").fetch("verdict")
    assert_match(/synthetic/, check("synthetic.timeout").fetch("detail"))
  end

  def test_no_verified_check_uses_an_absent_tool
    registry = {
      "aeneas.charon.available" => "aeneas",
      "k.available" => "k",
      "llvm.available" => "llvm",
      "swipl.available" => "swipl",
      "ghc.available" => "ghc"
    }
    registry.each do |id, tool|
      next if runner.toolchain.dig(tool, "available")

      refute_equal "verified", check(id).fetch("verdict"), id
    end
  end
end
