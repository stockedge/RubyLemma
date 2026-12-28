# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/ml50ir/common"

class Ml50irLeanTest < Minitest::Test
  ROOT = ML50IR::ROOT
  CHECK = File.join(ROOT, "test", "ml50ir_lean_check.lean")

  def test_lake_builds_the_ml50ir_library
    ML50IR.ensure_lean_built!
    assert File.file?(ML50IR::BUILD_OLEAN), "ML50IR.olean must exist after lake build"
  end

  def test_kernel_check_has_no_sorry_and_reports_cross_implementation_fixtures
    ML50IR.ensure_lean_built!
    result = ML50IR.run(["lake", "env", "lean", CHECK], timeout: 240, chdir: ROOT)
    assert result.success?, result.stderr
    output = result.stdout

    refute_includes output, "sorryAx", "ML50 IR proofs must not depend on sorry"
    refute_includes output, "Lean.ofReduceBool", "fixture checks must not use native_decide as a proof"

    %w[
      ML50IR.Memory.read_ok_implies_initialized
      ML50IR.Memory.alias_symmetric
      ML50IR.Memory.move_twice_fails
      ML50IR.Functional.captureFixture
      ML50IR.Functional.lazy_to_eager_rejected
      ML50IR.Hardware.and4_comm
      ML50IR.Hardware.scan_preserves_safety_invariant
      ML50IR.Refinement.readback_compile
      ML50IR.Refinement.compile_sound
      ML50IR.External.gate_not_verified_of_unknown
    ].each { |name| assert_includes output, name }

    %w[
      hardware-acyclic-ok hardware-loop-ok hardware-plc-ok hardware-update-order-ok
    ].each { |report| assert_includes output, report }
    assert_includes output, "some (ML50IR.Memory.UB.useAfterMove)"
    assert_includes output, '["a", "b"]'
    assert_includes output, '["b", "a"]'
  end

  def test_axiom_audit_contains_only_standard_axioms
    ML50IR.ensure_lean_built!
    result = ML50IR.run(["lake", "env", "lean", CHECK], timeout: 240, chdir: ROOT)
    assert result.success?, result.stderr
    axiom_lines = result.stdout.lines.grep(/depends on axioms/)
    refute_empty axiom_lines, "expected #print axioms output"
    axiom_lines.each do |line|
      refute_includes line, "sorryAx"
      refute_includes line, "ofReduceBool"
      assert_match(/propext|Quot\.sound|Classical\.choice/, line)
    end
  end
end
