require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenLoopTest < Minitest::Test
  SRC = <<~RUBY
    def sum(n); a=0; while n>0; a+=n; n-=1; end; a; end
    def scale(n); i=0; a=1; while i<n; a*=2; i+=1; end; a; end
    def stride(n); while n>=2; n-=2; end; n; end
  RUBY
  def scan(src)
    RailsFormal::GenSourceAudit.new.tap { |s| s.scan(src,"loop.rb") }
  end

  def test_terminating
    audit = scan(SRC)
    assert_equal 3,audit.proofs.size
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit,dir)
      assert_equal ["proved"]*3,audit.proofs.map { |row| row.first["status"] }
    end
    obj = Class.new { class_eval(SRC) }.new
    (-4..16).each do |n|
      assert_equal (1..n).sum,obj.sum(n)
      assert_equal 2**[n,0].max,obj.scale(n)
      assert_equal n<0 ? n : n%2,obj.stride(n)
    end
  end

  def test_until_and_corruption
    src = "def next_odd(n); i=1; until i>n; i+=2; end; i; end"
    audit = scan(src)
    assert_equal 1,audit.proofs.size
    target = Class.new { class_eval(src) }.new
    (-3..15).each { |n| assert_equal [1,2*((n+1)/2)+1].max,target.next_odd(n) }
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit,dir)
      row,_,ops = audit.proofs.first
      assert_equal "proved",row["status"]
      ops[2] = "lt"
      RailsFormal::GenAudit.source_proof(audit,dir)
      assert_equal "unknown",row["status"]
    end
    assert_empty scan("def f(i,n); while i<n; n+=1; i+=1; end; i; end").proofs
  end

  def test_backedge_and_nonprogress
    ["n+=1","n-=0","n=n","break","n-=1; n+=2"].each do |body|
      assert_empty scan("def f(n); while n>0; #{body}; end; n; end").proofs
    end
    seq = RubyVM::InstructionSequence.compile(SRC.lines.first).to_a
    RailsFormal::GenSourceAudit.sequences(seq) do |s|
      next unless s[9] == :method
      body = s[13]
      body.find { |ins| Array === ins && ins.first == :branchif }[1] = body.grep(Symbol).last
      node = Prism.parse(SRC.lines.first).value.statements.body.first
      assert_nil RailsFormal::GenSourceAudit.new.translation(node,s)
    end
  end
end
