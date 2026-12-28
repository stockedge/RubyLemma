# frozen_string_literal: true
require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_loop_state"

class GenLoopStateTest < Minitest::Test
  def test_while_zero_iterations_matches_cruby_state
    Dir.mktmpdir do |dir|
      src = "x=0; y=5; while x>0; y+=1; x-=1; end; y"
      result = RubyVM::InstructionSequence.compile(src).eval
      proof = RailsFormal::GenLoopState.check([src], dir, expected: [result])

      assert_equal 5, result
      assert_equal "proved", proof["status"], proof.inspect
    end
  end

  def test_while_multiple_iterations_matches_cruby_state
    Dir.mktmpdir do |dir|
      src = "x=0; y=0; while x<4; y+=x; x+=1; end; y"
      result = RubyVM::InstructionSequence.compile(src).eval
      proof = RailsFormal::GenLoopState.check([src], dir, expected: [result])

      assert_equal 6, result
      assert_equal "proved", proof["status"], proof.inspect
    end
  end

  def test_iteration_budget
    Dir.mktmpdir do |dir|
      [63,64,65].each do |n|
        src = "x=0; while x<#{n}; x+=1; end; x"
        actual = RubyVM::InstructionSequence.compile(src).eval
        proof = RailsFormal::GenLoopState.check([src],dir,expected:[actual])
        assert_equal(n <= 64 ? "proved" : "unknown",proof["status"],proof.inspect)
      end
    end
  end

  def test_until_and_nested
    Dir.mktmpdir do |dir|
      cases = ["x=3; until x<=0; x-=1; end; x",
               "x=0; until x==0; x+=1; end; x",
               "x=0; while x<2; y=0; while y<2; y+=1; end; x+=1; end; x+y"]
      actual = cases.map { |s| RubyVM::InstructionSequence.compile(s).eval }
      assert_equal [0,0,4],actual
      proof = RailsFormal::GenLoopState.check(cases,dir,expected:actual)
      assert_equal "proved",proof["status"],proof.inspect
    end
  end

  def test_if_inside_while_matches_cruby_state
    Dir.mktmpdir do |dir|
      src = "x=0; y=0; while x<5; if x%2==0; y+=x; else; y+=1; end; x+=1; end; y"
      result = RubyVM::InstructionSequence.compile(src).eval
      proof = RailsFormal::GenLoopState.check([src], dir, expected: [result])

      assert_equal 8, result
      assert_equal "proved", proof["status"], proof.inspect
    end
  end

  def test_tampered_bytecode_preserving_result_but_changing_local_is_unknown
    Dir.mktmpdir do |dir|
      src = "x=0; y=0; while x<3; y+=x; x+=1; end; x"
      tampered = RubyVM::InstructionSequence.compile(
        "x=0; y=10; while x<3; y+=x; x+=1; end; x"
      )
      proof = RailsFormal::GenLoopState.check([src], dir, compiled: [tampered])

      assert_equal 3, RubyVM::InstructionSequence.compile(src).eval
      assert_equal 3, tampered.eval
      assert_equal "unknown", proof["status"], proof.inspect
    end
  end

  def test_infinite_loop_is_unknown_without_evaluating_it
    Dir.mktmpdir do |dir|
      src = "x=0; while x>=0; x+=1; end; x"
      proof = RailsFormal::GenLoopState.check([src], dir)

      assert_equal "unknown", proof["status"], proof.inspect
    end
  end
end
