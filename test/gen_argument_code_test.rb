# frozen_string_literal: true
require "minitest/autorun"
require_relative "../lib/rails_formal/gen_argument_code"

class GenArgumentCodeTest < Minitest::Test
  def decode(src,actual=src,&capture)
    block = Prism.parse(src).value.statements.body.first.block
    frame = nil
    RubyVM::InstructionSequence.compile(actual).each_child { |c| frame = c.to_a }
    catch(:unsupported) { RailsFormal::GenArgumentCode.program(block,frame,&capture) }
  end

  def test_program_preserves_operand_order
    src = "it { x=4;expect(x).to probe(x+1) }"
    changed = src.sub("x+1","1+x")
    assert_equal [".load 0",".push (1)",".add"],decode(src)
    refute_equal decode(src),decode(changed)
    assert_nil decode(src,changed)
    assert_nil decode(src,src.sub("probe","other"))
    assert_nil decode(src,src.sub(".to ",".not_to "))
  end

  def test_nested_guard_checks_even_the_skipped_operand
    src = "it { x=0; expect(x).to probe((x==0 || 6/x>1) && x>=0 ? 1 : 2) }"
    raw = nil
    code = decode(src) { |ops,_| raw = ops }
    assert_equal [".dup",".pop"],raw.select { |op| %w[.dup .pop].include?(op) }
    refute_includes code,".dup"
    refute_includes code,".pop"
    assert_includes code,".div"
    assert_nil decode(src,src.sub("6/x","7/x"))
    assert_nil decode(src,src.sub("||","&&"))
  end

  def test_branch_and_multiple_arguments
    src = "it { x=4; expect(x).to_not probe(x>0 ? x : -x, 2) }"
    ops = decode(src)
    assert_includes ops,".brFalse 6"
    assert_includes ops,".jump 8"
    assert_equal ".push (2)",ops.last
  end
end
