require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenLocalBranchesTest < Minitest::Test
  SRC = <<~RUBY
    def distance(a,b); d=a>b ? a-b : b-a; d+1; end
    def maximum(a,b); y=unless a<=b then a else b end; y*2; end
    def signed(a,b); x=a+b; y=x==0 ? 7 : x; z=y<0 ? -y : y; z-1; end
  RUBY

  def test_forward_jumps
    audit = RailsFormal::GenSourceAudit.new
    audit.scan(SRC,"choices.rb")
    assert_equal 3,audit.proofs.size
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit,dir)
      assert_equal 3,File.read(File.join(dir,"translation0.lean")).scan(/^theorem labelTranslation/).size
      assert_equal 3,File.read(File.join(dir,"translation0.lean")).scan(/^theorem rawTranslation/).size
      assert_equal ["proved"]*3,audit.proofs.map { |row| row.first["status"] }
    end
    obj = Class.new { class_eval(SRC) }.new
    (-3..3).to_a.product((-3..3).to_a).each do |a,b|
      assert_equal (a-b).abs+1,obj.distance(a,b)
      assert_equal [a,b].max*2,obj.maximum(a,b)
      assert_equal a+b==0 ? 6 : (a+b).abs-1,obj.signed(a,b)
    end
  end

  def test_stores_in_each_arm
    src = <<~RUBY
      def norm(x); if x>0; a=x; else; a=-x; end; a+1; end
      def update(a,b); unless a<b; a=a-b; else; b=b-a; end; a+b; end
    RUBY
    audit = RailsFormal::GenSourceAudit.new
    audit.scan(src,"split.rb")
    assert_equal 2,audit.proofs.size
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit,dir)
      assert_equal ["proved"]*2,audit.proofs.map { |row| row.first["status"] }
    end
    target = Class.new { class_eval(src) }.new
    (-3..3).to_a.product((-3..3).to_a).each do |a,b|
      assert_equal a.abs+1,target.norm(a)
      assert_equal [a,b].max,target.update(a,b)
    end
    bad = RailsFormal::GenSourceAudit.new
    bad.scan("def invalid(x); if x>0; a=x; else; b=x; end; a+1; end","bad.rb")
    assert_empty bad.proofs
  end

  def test_symbolic_targets
    [:retarget,:missing,:duplicate,:backward].each do |mutation|
      audit = RailsFormal::GenSourceAudit.new
      audit.scan(SRC.lines.first,"choices.rb")
      entry,tree,ops = audit.proofs.fetch(0)
      before = Marshal.dump([tree[3],ops])
      code = tree.fetch(4)
      branch = code.find { |ins| ins.first == "branchBool" }
      jump = code.find { |ins| ins.first == "jump" }
      marker = code.find { |ins| ins == ["mark",branch.last] }
      refute_nil marker
      refute_equal branch.last,jump.last
      case mutation
      when :retarget then branch[-1] = jump.last
      when :missing then code.delete(marker)
      when :duplicate then code << marker.dup
      when :backward then code.unshift(code.delete(marker))
      end
      Dir.mktmpdir do |dir|
        RailsFormal::GenAudit.source_proof(audit,dir)
        assert_equal "unknown",entry["status"],mutation.to_s
        assert_equal before,Marshal.dump([tree[3],ops])
      end
    end
  end

  def test_pre_normalization_jump
    audit = RailsFormal::GenSourceAudit.new
    audit.scan(SRC.lines.last,"choices.rb")
    entry,tree,_ = audit.proofs.fetch(0)
    tree.fetch(3).find { |op| op.first == "jump" }[1] += 1
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit,dir)
      assert_equal "unknown",entry["status"]
    end
  end

  def test_wrong_offsets
    %w[branch jump].each do |kind|
      audit = RailsFormal::GenSourceAudit.new
      audit.scan(SRC.lines.first,"choices.rb")
      entry,_,code = audit.proofs.fetch(0)
      code.find { |op| op.first == kind }[-1] += 1
      Dir.mktmpdir do |dir|
        RailsFormal::GenAudit.source_proof(audit,dir)
        assert_equal "unknown",entry["status"]
      end
    end
  end
end
