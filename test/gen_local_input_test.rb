# frozen_string_literal: true
require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_local_input"

class GenLocalInputTest < Minitest::Test
  def test_local_programs
    Dir.mktmpdir do |dir|
      programs = (-4..4).to_a.product([-3,-1,1,3]).map do |x,y|
        "a=#{x}; b=a; a += #{y}; c=-(a * 2); b + c / (#{y}) - a % (#{y})"
      end
      programs << "x=2; y=x; x *= 5"
      results = programs.map { |src| RubyVM::InstructionSequence.compile(src).eval }
      proof = RailsFormal::GenLocalInput.check(programs,dir)
      assert_equal "proved",proof["status"],proof.inspect
      assert_equal results,proof["values"]
    end
  end

  def test_wrong_store_and_wrong_read
    Dir.mktmpdir do |dir|
      ["x=2;y=x;x=8;y","x=2;y=x;x=7;x"].each do |src|
        result = RailsFormal::GenLocalInput.check(["x=2;y=x;x=7;y"],dir,
          compiled:[RubyVM::InstructionSequence.compile(src)])
        assert_equal "unknown",result["status"]
        assert_includes result["diagnostic"],"error"
      end
    end
  end

  def test_invalid
    Dir.mktmpdir do |dir|
      ["x=x+1;x","x=1/0;x=3;x","a=foo;a","x=1; if x then 4 end","x=1; x **= 2"].each do |src|
        refute_equal "proved",RailsFormal::GenLocalInput.check([src],dir)["status"],src
      end
    end
  end
end
