require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenLocalsTest < Minitest::Test
  def scan(src)
    RailsFormal::GenSourceAudit.new.tap { |s| s.scan(src,"locals.rb") }
  end

  def test_updates_and_slot_order
    src = <<~RUBY
      def mix(a,b); x=a+b; a=x-b; x*=a; x+a; end
      def flip(x); y=-x; z=y.abs; y+=z; y%3; end
      def overwrite(a,b); a=b-a; b=a*2; b-a; end
    RUBY
    s = scan(src)
    assert_equal 3,s.proofs.size
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(s,dir)
      assert_equal ["proved"]*3,s.proofs.map { |r| r.first["status"] }
    end
    target = Class.new { class_eval(src) }.new
    (-4..4).each do |a|
      assert_equal ([0,-2*a].max % 3),target.flip(a)
      (-4..4).each do |b|
        assert_equal a*(a+b+1),target.mix(a,b)
        assert_equal b-a,target.overwrite(a,b)
      end
    end
  end

  def test_parallel_rhs_uses_old_frame
    src = "def exchange(a,b); a,b=b,a; a-b; end"
    audit = scan(src)
    assert_equal 1,audit.proofs.size
    obj = Class.new { class_eval(src) }.new
    [-5,0,3].product([-7,0,8]).each { |a,b| assert_equal b-a,obj.exchange(a,b) }
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit,dir)
      assert_equal "proved",audit.proofs.first.first["status"]
      assert_equal ["swap"],audit.proofs.first.last.delete(["swap"])
      RailsFormal::GenAudit.source_proof(audit,dir)
      assert_equal "unknown",audit.proofs.first.first["status"]
    end
  end

  def test_unsupported_and_mutated_store
    %w[x=foo(a) x=x+1 x=a/0 x=@v x=1.5].each do |rhs|
      assert_empty scan("def invalid(a); #{rhs}; x+1; end").proofs
    end
    s = scan("def adjust(a,b); x=a-b; x*2; end")
    row,_,ops = s.proofs.fetch(0)
    store = ops.find { |op| op.first == "store" }
    assert_equal ["store",2],store
    store[1] = 0
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(s,dir)
      assert_equal "unknown",row["status"]
    end
  end
end
