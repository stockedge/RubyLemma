# frozen_string_literal: true
require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_branch_state"

class GenBranchStateTest < Minitest::Test
  def test_assignments_inside_if_else_match_cruby_state_afterward
    Dir.mktmpdir do |dir|
      programs = [
        "x=0; if x<0 then y=4 else y=7 end; y",
        "x=2; if x>0 then x=9 else x=3 end; x",
        "x=0; if x==0 then x=5 else x=8 end; 42"
      ]
      results = programs.map { |src| RubyVM::InstructionSequence.compile(src).eval }
      proof = RailsFormal::GenBranchState.check(programs, dir, expected: results)

      assert_equal "proved", proof["status"], proof.inspect
    end
  end

  def test_nested_conditions_and_increment_match_cruby_state_afterward
    Dir.mktmpdir do |dir|
      programs = [
        "x=0; if x>0 then y=1; x+=y else x-=2 end; x",
        "x=1; if x>0 then y=3; x+=y else x-=2 end; x",
        "x=1; if x>0 then x+=1 end; x",
        "x=2; y=0; if x>0 then if x<3 then y=10 else y=20 end else y=30 end; y",
        "x=1; if x>0 then x+=4 else x+=8 end; x",
        "x=4; y=0; if x>2 then if x<5 then y+=3 else y+=7 end else y+=11 end; y"
      ]
      results = programs.map { |src| RubyVM::InstructionSequence.compile(src).eval }
      proof = RailsFormal::GenBranchState.check(programs, dir, expected: results)

      assert_equal "proved", proof["status"], proof.inspect
    end
  end

  def test_uninitialized_local_and_branch_errors
    Dir.mktmpdir do |dir|
      src = "x=0; if x>0 then y=2 end; y"
      assert_nil RubyVM::InstructionSequence.compile(src).eval
      assert_equal "unknown",RailsFormal::GenBranchState.check([src],dir)["status"]
      src = "x=0; if x==0 then y=1/x else y=7 end; y"
      assert_raises(ZeroDivisionError) { RubyVM::InstructionSequence.compile(src).eval }
      assert_equal "unknown",RailsFormal::GenBranchState.check([src],dir)["status"]
      valid = src.sub("x==0","x>0")
      assert_equal "proved",RailsFormal::GenBranchState.check([valid],dir,expected:[7])["status"]
    end
  end

  def test_tampered_compiled_branch_that_changes_post_branch_state_is_unknown
    Dir.mktmpdir do |dir|
      src = "x=0; if x<0 then x=4 else x=7 end; 42"
      tampered = RubyVM::InstructionSequence.compile(
        "x=0; if x<0 then x=4 else x=8 end; 42"
      )
      proof = RailsFormal::GenBranchState.check([src], dir, compiled: [tampered])

      assert_includes proof.fetch("diagnostic"), "error"
      assert_equal "unknown", proof["status"], proof.inspect
    end
  end
end
