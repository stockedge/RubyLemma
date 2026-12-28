# frozen_string_literal: true
require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_loop_control"

class GenLoopControlTest < Minitest::Test
  def test_while_with_break_and_next_matches_cruby
    Dir.mktmpdir do |dir|
      src = "x=0; y=0; while x<8; x+=1; next if x==2; break if x==5; y+=x; end; y"
      result = RubyVM::InstructionSequence.compile(src).eval
      proof = RailsFormal::GenLoopControl.check([src], dir, expected: [result])

      assert_equal 8, result
      assert_equal "proved", proof["status"], proof.inspect
    end
  end

  def test_nested_while_inner_break_matches_cruby
    Dir.mktmpdir do |dir|
      src = "x=0; y=0; while x<3; z=0; while z<5; z+=1; break if z==2; y+=1; end; x+=1; end; y"
      result = RubyVM::InstructionSequence.compile(src).eval
      proof = RailsFormal::GenLoopControl.check([src], dir, expected: [result])

      assert_equal 3, result
      assert_equal "proved", proof["status"], proof.inspect
    end
  end

  def test_until_with_next_matches_cruby
    Dir.mktmpdir do |dir|
      src = "x=0; y=0; until x>=5; x+=1; next if x==2; y+=x; end; y"
      result = RubyVM::InstructionSequence.compile(src).eval
      proof = RailsFormal::GenLoopControl.check([src], dir, expected: [result])

      assert_equal 13, result
      assert_equal "proved", proof["status"], proof.inspect
    end
  end

  def test_tampered_bytecode_preserving_return_but_changing_local_is_unknown
    Dir.mktmpdir do |dir|
      src = "x=0; y=0; while x<8; y+=x; x+=1; break if x==3; end; x"
      tampered = RubyVM::InstructionSequence.compile(
        "x=0; y=10; while x<8; y+=x; x+=1; break if x==3; end; x"
      )
      proof = RailsFormal::GenLoopControl.check([src], dir, compiled: [tampered])

      assert_equal 3, RubyVM::InstructionSequence.compile(src).eval
      assert_equal 3, tampered.eval
      assert_includes proof.fetch("diagnostic"), "error"
      assert_equal "unknown", proof["status"], proof.inspect
    end
  end

  def test_break_with_value_is_unsupported
    Dir.mktmpdir do |dir|
      src = "x=0; while x<5; x+=1; break 42; end; x"
      result = RubyVM::InstructionSequence.compile(src).eval
      proof = RailsFormal::GenLoopControl.check([src], dir, expected: [result])

      assert_equal 1, result
      assert_equal "unknown", proof["status"], proof.inspect
    end
  end
end
