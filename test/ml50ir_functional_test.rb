# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/ml50ir/common"
require_relative "../lib/ml50ir/functional"

class Ml50irFunctionalTest < Minitest::Test
  ROOT = ML50IR::ROOT
  FIXTURES = File.join(ROOT, "test", "fixtures", "ml50ir")

  def setup
    @cases = ML50IR.read_json(File.join(FIXTURES, "functional_cases.json"))
  end

  def test_ruby_reference_checks_match_expected
    (@cases.fetch("lambda") + @cases.fetch("prolog")).each do |entry|
      observed = ML50IR::Functional.public_send(entry.fetch("check"))
      assert_equal entry.fetch("expected"), observed, entry["id"]
    end
  end

  def test_lean_executable_checks_agree
    result = ML50IR.run(["lake", "env", "lean", "ML50IR/Functional.lean"], timeout: 180, chdir: ROOT)
    assert result.success?, result.stderr
    lines = result.stdout.lines.map(&:strip)
    assert_equal 13, lines.count("true"), "expected 13 executable Lean checks to be true, got #{lines.inspect}"
    assert_includes lines, '["a", "b"]'
    assert_includes lines, '["b", "a"]'
  end

  def test_lowering_contract_rejects_lazy_to_eager_without_thunks
    @cases.fetch("lowering").each do |entry|
      source = entry.fetch("source").to_sym
      target = entry.fetch("target").to_sym
      observed = if entry["thunks"]
                   ML50IR::Functional.lowering_allowed_with_thunks(source, target, entry["thunks"])
                 else
                   ML50IR::Functional.lowering_allowed(source, target)
                 end
      assert_equal entry.fetch("expected"), observed, entry.inspect
    end

    refute ML50IR::Functional.lowering_allowed(:lazy, :eager)
    refute ML50IR::Functional.lowering_allowed_with_thunks(:lazy, :eager, false)
    assert ML50IR::Functional.lowering_allowed_with_thunks(:lazy, :eager, true)
  end

  def test_solution_order_and_divergence_are_distinct
    a = ML50IR::Functional.solution_names(ML50IR::Functional.solve(ML50IR::Functional.p_a,
                                                                   ML50IR::Functional.query_p, 20), 0)
    b = ML50IR::Functional.solution_names(ML50IR::Functional.solve(ML50IR::Functional.p_b,
                                                                   ML50IR::Functional.query_p, 20), 0)
    assert_equal %w[a b], a
    assert_equal %w[b a], b
    refute_equal a, b

    loop_result = ML50IR::Functional.solve(ML50IR::Functional.loop_program, [ML50IR::Functional.patom("loop")], 5)
    assert loop_result.fetch("exhausted"), "closed world must distinguish divergence from no solutions"

    missing = ML50IR::Functional.solve(ML50IR::Functional.p_a, [ML50IR::Functional.patom("missing")], 20)
    assert_empty missing.fetch("solutions")
    refute missing.fetch("exhausted")

    assert ML50IR::Functional.occurrences_check, "occurs check must reject X = f(X)"
    assert ML50IR::Functional.atom_distinct
  end

  def test_native_prolog_haskell_differential_is_blocked_not_verified
    status = ML50IR::Functional.native_status(ML50IR.toolchain)
    assert_equal "blocked", status.fetch("status")
    assert_match(/swipl|ghc/, status.fetch("reason"))
    refute_equal "verified", status.fetch("status")
    refute status.key?("proof"), "blocked native differential must not carry a proof claim"
  end

  def test_strategy_does_not_eagerly_lower_lazy_source
    assert ML50IR::Functional.strategy_distinguishes,
           "CBN must terminate on the Omega fixture while CBV must not"
    assert ML50IR::Functional.capture_fixture,
           "capture-avoiding substitution must differ from the naive one"
  end
end
