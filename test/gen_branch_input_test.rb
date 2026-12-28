# frozen_string_literal: true
require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_branch_input"

class GenBranchInputTest < Minitest::Test
  def test_branches
    Dir.mktmpdir do |dir|
      programs = [-3,0,4].product(%w[< <= > >= ==]).map do |x,op|
        "x=#{x}; y=x #{op} 0 ? -x : x+1; y*2"
      end
      programs << "x=0; if x==0 then 3 else 7/x end"
      programs << "x=2; y=if x>0 then x<3 ? 9 : 4 else 6 end; y"
      results = programs.map { |src| RubyVM::InstructionSequence.compile(src).eval }
      proof = RailsFormal::GenBranchInput.check(programs,dir,expected:results)
      assert_equal "proved",proof["status"],proof.inspect
    end
  end

  def test_inequality_short_circuit
    guards = ["x!=0 && 6/x>1","(x!=0 || x<0) && 6/x>1","x!=1 || 6/x>1"]
    sources = [-2,0,1,3,9].product(guards).map { |x,g| "x=#{x}; y=#{g} ? 1 : 0; y" }
    values = sources.map { |src| RubyVM::InstructionSequence.compile(src).eval }
    assert_equal [0,0,1, 0,0,1, 1,1,1, 1,1,1, 0,0,1],values
    Dir.mktmpdir do |dir|
      proof = RailsFormal::GenBranchInput.check(sources,dir,expected:values)
      assert_equal "proved",proof["status"],proof.inspect
      # Choose x=1 so the changed branch returns a different value.
      src = sources.fetch(6)
      changed = RubyVM::InstructionSequence.compile(src.sub("!=","=="))
      assert_equal "unknown",RailsFormal::GenBranchInput.check([src],dir,compiled:[changed])["status"]
    end
  end

  def test_inequality_call_data
    eq = {mid: :==,flag:16,orig_argc:1}
    ne = eq.merge(mid: :!=)
    assert_equal ".neq",RailsFormal::GenBranchInput.comparison_op([:opt_neq,eq,ne])
    [[eq],[ne,eq],[eq,eq],[eq.merge(flag:20),ne],[eq,ne.merge(orig_argc:0)]].each do |args|
      assert_throws(:unsupported) { RailsFormal::GenBranchInput.comparison_op([:opt_neq,*args]) }
    end
  end

  def test_negated_short_circuit_guards
    guards = ["!(x==0) && 6/x>1","!(x<0 || x==0) && 6/x>1",
              "(!(x>0) || 6/x>1) && x<5","!!(x<0 || x>3)"]
    inputs = [-2,0,2,7].product(guards).map { |x,g| "x=#{x}; y=#{g} ? 1 : 0; y" }
    values = inputs.map { |src| RubyVM::InstructionSequence.compile(src).eval }
    assert_equal [0,0,1,1, 0,0,1,0, 1,1,1,0, 0,0,0,1],values
    Dir.mktmpdir do |dir|
      proof = RailsFormal::GenBranchInput.check(inputs,dir,expected:values)
      assert_equal "proved",proof["status"],proof.inspect
      text = File.binread(File.join(dir,proof["file"]))
      assert text.include?(".flipFlag")
      changed = text.sub(".flipFlag,", ".dup,")
      refute_equal text,changed
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_flag.lean",changed)["status"]
      assert_equal "unknown",RailsFormal::GenBranchInput.check(["x=1; !x ? 1 : 2"],dir)["status"]
    end
  end

  def test_boolean_jump_in_short_circuit
    guards = ["(x==0 ? x<1 : 6/x>1) && x>=0",
              "x<0 || (unless x==0 then 6/x>1 else x<1 end)",
              "(if x<0 then x<1 elsif x==0 then x>0 else 6/x>1 end) || x>5"]
    inputs = [-2,0,2,4,7].product(guards).map { |x,g| "x=#{x}; y=#{g} ? 1 : 0; y" }
    values = inputs.map { |src| RubyVM::InstructionSequence.compile(src).eval }
    assert_equal [0,1,1, 1,1,0, 1,1,1, 0,0,0, 0,0,1],values
    Dir.mktmpdir do |dir|
      proof = RailsFormal::GenBranchInput.check(inputs,dir,expected:values)
      assert_equal "proved",proof["status"],proof.inspect
      source = inputs.fetch(3)
      changed = RubyVM::InstructionSequence.compile(source.sub("x<1","x>1"))
      assert_equal "unknown",RailsFormal::GenBranchInput.check([source],dir,compiled:[changed])["status"]
      [source.sub("x<1","42"),source.sub("x<1","1/x>0")].each do |bad|
        assert_equal "unknown",RailsFormal::GenBranchInput.check([bad],dir)["status"]
      end
    end
  end

  def test_inactive_instructions_must_match_recompilation
    src = "x=0; y=(x==0 || 6/x>1) && x>=0 ? 1 : 2; y"
    Dir.mktmpdir do |dir|
      other_path = RubyVM::InstructionSequence.compile(src,"other.rb","other.rb",41)
      ok = RailsFormal::GenBranchInput.check([src],dir,compiled:[other_path],expected:[1])
      assert_equal "proved",ok["status"],ok.inspect
      [src.sub("6/x","9/x"),src.sub(": 2",": 99"),src.sub(">1","<1")].each do |bad|
        changed = RubyVM::InstructionSequence.compile(bad)
        assert_equal 1,changed.eval
        proof = RailsFormal::GenBranchInput.check([src],dir,compiled:[changed],expected:[1])
        assert_equal "unknown",proof["status"]
        assert_includes proof["diagnostic"],"is false"
      end
    end
  end

  def test_bad_branch
    Dir.mktmpdir do |dir|
      src = "x=0; y=x<0 ? 4 : 7; x"
      other = RubyVM::InstructionSequence.compile(src.sub("<","<="))
      proof = RailsFormal::GenBranchInput.check([src],dir,compiled:[other])
      assert_equal "unknown",proof["status"]
      assert_includes proof["diagnostic"],"error"
      ["x=0; x==0 ? 1/x : 3","x=1; x>0 ? 3 : foo","x=2; while x>0; x-=1; end; x"].each do |bad|
        assert_equal "unknown",RailsFormal::GenBranchInput.check([bad],dir)["status"]
      end
    end
  end
end
