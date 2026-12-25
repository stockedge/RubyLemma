require "minitest/autorun"
require "tmpdir"
require "rspec/expectations"
require_relative "../lib/rails_formal/gen_audit"

class GenIntegerStepsTest < Minitest::Test
  SRC = <<~RUBY
    def advance(x) = x.succ.next
    def scale(x) = x << 3
    def signed(x) = x << -2
    def down(x) = x >> 1
    def reverse(x) = x >> -4
    def choose(x) = x.succ < 0 ? x << 0 : x.next
    def local(x); y = x.succ; y << 7; end
    RSpec::Matchers.define(:step_to) do |expected|
      match { |x| (x.succ << 2) == expected }
    end
  RUBY

  def test_integer_translation
    scan = RailsFormal::GenSourceAudit.new
    scan.scan(SRC,"steps.rb")
    assert_equal 8,scan.proofs.size
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenAudit.source_proof(scan,dir)
      assert_equal ["proved"]*8,scan.proofs.map { |entry,| entry["status"] },result.inspect
    end
    obj = Class.new { include RSpec::Matchers; class_eval(SRC) }.new
    [-(2**120)-1,-9,-2,-1,0,1,2,7,2**120].each do |n|
      assert_equal n+2,obj.advance(n)
      assert_equal n*8,obj.scale(n)
      assert_equal n.div(4),obj.signed(n)
      assert_equal n.div(2),obj.down(n)
      assert_equal n*16,obj.reverse(n)
      assert_equal n < -1 ? n : n+1,obj.choose(n)
      assert_equal (n+1)*128,obj.local(n)
      assert obj.step_to((n+1)*4).matches?(n)
      refute obj.step_to(n*4).matches?(n)
    end
  end

  def test_boundary_counts
    scan = RailsFormal::GenSourceAudit.new
    scan.scan("def wide(x)=x << 4096\ndef narrow(x)=x << -4096\n","boundary.rb")
    assert_equal 2,scan.proofs.size
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(scan,dir)
      assert_equal %w[proved proved],scan.proofs.map { |entry,| entry["status"] }
    end
    assert_equal [2**4096,"times"],RailsFormal::GenBranch.normalize(
      RailsFormal::GenBranch.expand_integer_ops([[:putobject,4096],[:opt_ltlt,{mid: :<<,flag:16,orig_argc:1}]]))
    op = [:opt_ltlt,{mid: :<<,flag:16,orig_argc:1}]
    [[[:putobject,-4097],op],[[:putobject,1],:label_3,op],[[:getlocal_WC_0,3],op],[op]].each do |code|
      assert_raises(ArgumentError) { RailsFormal::GenBranch.expand_integer_ops(code) }
    end
  end

  def test_reject_unmodeled_calls
    scan = RailsFormal::GenSourceAudit.new
    scan.scan("def a(x,y)=x << y\ndef b(x)=x&.succ\ndef c(x)=x << 4097\ndef d(x)=x.succ(1)\n","bad.rb")
    assert_empty scan.proofs
    [[:opt_succ,{mid: :next,flag:16,orig_argc:0}],[:opt_ltlt,{mid: :<<,flag:0,orig_argc:1}],
     [:opt_succ,nil],[:opt_ltlt,{mid: :<<,flag:16,orig_argc:0}]].each do |bad|
      assert_raises(ArgumentError) { RailsFormal::GenBranch.expand_integer_ops([[:putobject,2],bad]) }
    end
  end
end
