require "minitest/autorun"
require "tmpdir"
require "rspec/expectations"
require_relative "../lib/rails_formal/gen_audit"

class GenInequalityTest < Minitest::Test
  SRC = <<~RUBY
    RSpec::Matchers.define(:differ_by) do |target|
      match { |x| delta = x - target; delta != 0 }
    end
    RSpec::Matchers.define(:exclude_at) do |i,v|
      match { |xs| xs[i] != v }
    end
    def distinct(x,y) = x != y
    def choose(x) = x != 2 ? x + 1 : x
    def present(xs,i) = xs[i] != nil
    def other_length(x) = x.length != 3
  RUBY

  def test_translation
    scan = RailsFormal::GenSourceAudit.new
    scan.scan(SRC,"inequality.rb")
    assert_equal 6,scan.proofs.size
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenAudit.source_proof(scan,dir)
      assert_equal ["proved"]*6,scan.proofs.map { |r| r.first["status"] },result.inspect
    end
    obj = Class.new { include RSpec::Matchers; class_eval(SRC) }.new
    [-2,0,2,2**100].repeated_permutation(2) do |x,y|
      assert_equal !(x == y),obj.differ_by(y).matches?(x)
      assert_equal !(x == y),obj.distinct(x,y)
      xs = [nil,y,0]
      assert_equal !(xs[x] == y),obj.exclude_at(x,y).matches?(xs) if x.abs < 100
    end
  end

  def test_both_dispatch_records_required
    eq = {mid: :==,flag:16,orig_argc:1}
    ne = eq.merge(mid: :!=)
    decoder = RailsFormal::GenBranch
    assert_equal :!=,decoder.comparison_method([:opt_neq,eq,ne])
    [[ne,eq],[eq],[eq,ne.merge(flag:0)],[eq.merge(orig_argc:2),ne],[nil,ne],[eq,ne,eq]].each do |args|
      assert_nil decoder.comparison_method([:opt_neq,*args])
    end
  end
end
