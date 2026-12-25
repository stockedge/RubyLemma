# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/ml50_control_flow"

class ML50ControlFlowTest < Minitest::Test
  CFG = ML50::ControlFlow

  def source(body, guard: "0 < x", post: "y")
    "def evaluate(x, y)\n  while #{guard}\n    #{body}\n  end\n  #{post}\nend\n"
  end

  def reject(code)
    assert_raises(CFG::Unsupported, code) { CFG.new(code) }
  end

  def test_scalar_assignments_preserve_read_order
    loop_ir = CFG.new(source("x = x - 1\ny = y + x"))
    assert_equal "(.set .x (.sub (.ref .x) (.lit (1))) (.set .y (.add (.ref .y) (.ref .x)) (.back)))",
                 loop_ir.body
  end

  def test_aliases_and_heap_mutations_are_rejected
    ["x[0] = y", "y.value = x", "x << y", "x.replace(y)", "y = x.dup",
     "z = x", "x = [y]", "@x = y", "x, y = y, x", "y = -> { x }",
     "x = x.tap { |a| a.clear }", "y = binding.local_variable_get(:x)"].each do |body|
      reject(source(body))
    end
  end

  def test_unmodelled_ruby_semantics_fail_closed
    ["x", "0", "nil", "(x = x - 1) < 0", "x < 2 && y < 3", "x < y rescue false"].each do |guard|
      reject(source("x = x - 1", guard: guard))
    end
    ["break y", "next", "return", "return x, y", "x = x / 2", "x = x % 2",
     "x += 2", "if 0 < x then break else return y end", "raise", "x = 2.5"].each do |body|
      reject(source(body))
    end
    reject(source("break", post: "unknown"))
    reject(source("break") + "evaluate(1,2)\n")
    reject(source("break").sub("x, y", "x, y = 2"))
    reject("def evaluate(x, y)\n x = x - 1 while 0 < x\n y\nend")
  end

  def test_replay_and_mutant
    report = ML50::ControlFlowReplay.new.run
    assert_equal 420, report[:finite_native_comparisons]
    assert_equal 11, report[:axioms].size
    refute_match(/sorryAx/, report[:axioms].join)
    assert_equal({ input: [1, -4], original: -3, mutant: -2 }, report[:counterexample])
    assert_equal "unknown for all fuel", report[:infinite_model]
  end
end
