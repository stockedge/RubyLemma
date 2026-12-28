# frozen_string_literal: true
require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_input_bytecode"

class GenInputBytecodeTest < Minitest::Test
  def test_runtime_and_changed_compilation
    Dir.mktmpdir do |dir|
      expressions = (-4..4).to_a.product([-3,-1,1,3]).map do |x,y|
        "-((#{x}) / (#{y})) + (#{x}) % (#{y}) * 2 - +(1 + 0)"
      end
      values = expressions.map { |src| RubyVM::InstructionSequence.compile(src).eval }
      result = RailsFormal::GenInputBytecode.check(expressions,dir)
      assert_equal "proved", result["status"],result.inspect
      lean = File.binread(File.join(dir,result["file"]))
      values.each_with_index { |v,i| assert_includes lean,"def runtimeInput#{i} : Int := #{v}\n" }
      other = RubyVM::InstructionSequence.compile("7 % -3")
      changed = RailsFormal::GenInputBytecode.check(["7 / -3"],dir,compiled:[other])
      assert_equal "unknown",changed["status"]
      assert_includes changed["diagnostic"],"error"
    end
  end

  def test_unsupported_inputs
    Dir.mktmpdir do |dir|
      [[],["7 / 0"],["1; 2"],["foo(1)"],["1 +"],["2 ** 3"]].each do |inputs|
        assert_equal "unknown",RailsFormal::GenInputBytecode.check(inputs,dir)["status"],inputs.inspect
      end
    end
  end
end
