require "minitest/autorun"
require "tmpdir"
require "rspec/expectations"
require_relative "../lib/rails_formal/gen_audit"

class GenNotTest < Minitest::Test
  SOURCE = <<~RUBY
    RSpec::Matchers.define(:not_below) do |limit|
      match { |x| !(x < limit) }
    end
    RSpec::Matchers.define(:not_odd) do
      match { |x| !x.odd? }
    end
    def truth(x) = !!x
    def invert(x) = !(x * 3)
    def outside(x) = !x.between?(-2, 3)
    def choose(x) = !(x < 3) ? x : 0
    def double_guard(x) = !!x.odd? ? 1 : 2
    def twice(x) = !!(x != 0)
  RUBY

  def test_integer_truth_and_negated_predicates
    scan = RailsFormal::GenSourceAudit.new
    scan.scan(SOURCE,"negated.rb")
    assert_equal 8,scan.proofs.size
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenAudit.source_proof(scan,dir)
      assert_equal ["proved"]*8,scan.proofs.map { |r| r.first["status"] },result.inspect
    end
    obj = Class.new { include RSpec::Matchers; class_eval(SOURCE) }.new
    (-5..5).each do |x|
      assert_equal(x >= 3 ? x : 0,obj.choose(x))
      assert_equal(x.even? ? 2 : 1,obj.double_guard(x))
      assert_equal true,obj.truth(x)
      assert_equal false,obj.invert(x)
      assert_equal x < -2 || x > 3,obj.outside(x)
      assert_equal x != 0,obj.twice(x)
      assert_equal x.even?,obj.not_odd.matches?(x)
      assert_equal x >= 1,obj.not_below(1).matches?(x)
    end
  end

  def test_bad_dispatch
    [{mid: :~,flag:16,orig_argc:0},{mid: :!,flag:16,orig_argc:1},{mid: :!,flag:0,orig_argc:0}].each do |info|
      assert_nil RailsFormal::GenBranch.decode([[:getlocal_WC_0,3],[:opt_not,info],[:leave]])
    end
  end
end
