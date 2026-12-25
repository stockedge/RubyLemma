require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenStrideTest < Minitest::Test
  SRC = <<~RUBY
    def up(n,k); step=k.abs+1; i=0; while i<n; i+=step; end; i; end
    def down(n,k); until n<=0; n-=k.abs+1; end; n; end
    def grow(n,k); step=k.abs+1; i=0; while i<n; step+=1; i+=step; end; i; end
  RUBY

  def check(src)
    audit = RailsFormal::GenSourceAudit.new
    audit.scan(src,"stride.rb")
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit,dir)
      audit.units.first["methods"].map { |m| m["status"] }
    end
  end

  def test_positive_stride
    assert_equal ["proved"]*3,check(SRC)
    obj = Class.new { class_eval(SRC) }.new
    (-3..20).to_a.product([-5,-1,0,1,3]).each do |n,k|
      step = k.abs+1
      count = ([n,0].max+step-1)/step
      assert_equal count*step,obj.up(n,k)
      assert_equal n-count*step,obj.down(n,k)
      sums = (0..[n,0].max).map { |i| i*step+i*(i+1)/2 }
      assert_equal sums.find { |s| s>=n },obj.grow(n,k)
    end
  end

  def test_mixed_methods_and_final_zero
    assert_equal %w[proved unknown proved],check(<<~RUBY)
      def finish(n); while n>0; n-=n; end; n; end
      def unsafe(n,k); while n>0; n-=k; end; n; end
      def ok(n); n+1; end
    RUBY
  end

  def test_no_implicit_positivity
    assert_equal ["unknown"]*3,check(<<~RUBY)
      def raw(n,k); while n>0; n-=k; end; n; end
      def zero(n,k); k=k.abs; while n>0; n-=k; end; n; end
      def shrink(n,k); k=k.abs+1; while n>0; k-=1; n-=k; end; n; end
    RUBY
  end
end
