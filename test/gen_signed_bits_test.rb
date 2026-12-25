require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenSignedBitsTest < Minitest::Test
  def test_wrong_dispatch_is_rejected
    [:opt_and,:opt_or].each do |op|
      bad = [op,{mid: :+,flag: 16,orig_argc: 1}]
      assert_raises(ArgumentError) { RailsFormal::GenBranch.normalize([bad]) }
      assert_nil RailsFormal::GenBytecode.arithmetic([[:putobject,1],[:putobject,2],bad],:getlocal_WC_0,3)
    end
  end

  def test_signed_integer_bytecode
    scan = RailsFormal::GenSourceAudit.new
    scan.scan(<<~RUBY,"masks.rb")
      def mask(x) = (x & -7) | 3
      def combine(x,y) = x | (y & x)
      def local(x)
        t = x & 255
        t | -16
      end
      def unsafe(x) = x & nil
      def other(x) = x | "str"
      def common(x) = x & [1,2]
    RUBY
    assert_equal 3,scan.proofs.size
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenAudit.source_proof(scan,dir)
      assert_equal "proved",result.fetch("certificates").fetch(0).fetch("status"),result.inspect
      code = File.binread(File.join(dir,"translation0.lean"))
      code << "\nexample : GenRuby.run (-17) bytecode0 [] = some [-21] := by decide"
      values = [-(2**130+5),-17,-1,0,1,19,2**130+9]
      values.product(values).each do |a,b|
        code << "\nexample : GenRuby.intAnd (#{a}) (#{b}) = (#{a & b}) := by decide"
        code << "\nexample : GenRuby.intOr (#{a}) (#{b}) = (#{a | b}) := by decide"
      end
      diff = RailsFormal::GenAudit.verify(dir,"diff.lean",code)
      assert_equal "proved",diff["status"],diff.inspect
    end
  end
end
