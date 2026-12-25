require "minitest/autorun"
require "tmpdir"
require "rspec/expectations"
require_relative "../lib/rails_formal/gen_audit"

class GenBooleanReturnTest < Minitest::Test
  SRC = <<~RUBY
    def within(x,y) = x >= 0 && x < y
    def outside(x,y) = x < 0 || x >= y
    def mixed(x,y) = x > 0 && (x == y || y < 0)
    def grouped(x,y) = (x < 0 || x == y) && y < 4
    RSpec::Matchers.define(:window) { |n| match { |x| x >= 0 && x < n } }
  RUBY

  def scan(src)
    RailsFormal::GenSourceAudit.new.tap { |s| s.scan(src,"boolean_return_spec.rb") }
  end

  def test_boolean_returns
    s = scan(SRC)
    assert_equal 5,s.direct_inputs.size
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(s,dir)
      assert_equal ["proved"]*5,s.proofs.map { |r,*| r["status"] }
      assert_equal 5,File.read(File.join(dir,"translation0.lean")).scan(/^theorem sharedPaths/).size
    end
    obj = Class.new { include RSpec::Matchers; class_eval(SRC) }.new
    [-2**70,-5,-1,0,1,2,3,4,6,2**70].repeated_permutation(2) do |x,y|
      inside = (0...y).cover?(x)
      assert_equal inside,obj.within(x,y)
      assert_equal !inside,obj.outside(x,y)
      assert_equal (x.positive? && (y.negative? || y==x)),obj.mixed(x,y)
      assert_equal (y<=3 && (x.negative? || x==y)),obj.grouped(x,y)
      assert_equal inside,obj.window(y).matches?(x)
    end
  end

  def test_non_boolean_operands_are_not_boolean_returns
    ["x && y", "x || y", "x > 0 && y", "x < 0 || y"].each do |expr|
      audit = scan("def choose(x,y) = #{expr}")
      assert_empty audit.direct_inputs,expr
      assert_empty audit.proofs,expr
    end
  end

  def test_duplicate_stack_mutations
    [:dup,:pop,:branchunless].each do |op|
      s = scan(SRC.lines.last)
      insns = s.direct_inputs.fetch(0).last
      before = Marshal.dump(s.proofs.first.drop(1))
      index = insns.index { |ins| Array === ins && ins.first == op }
      insns[index] = op == :branchunless ? [:branchif,insns[index].last] : [:nop]
      Dir.mktmpdir do |dir|
        RailsFormal::GenAudit.source_proof(s,dir)
        assert_equal "unknown",s.proofs.first.first["status"]
        assert_equal before,Marshal.dump(s.proofs.first.drop(1))
      end
    end
  end
end
