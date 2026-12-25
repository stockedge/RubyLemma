require "minitest/autorun"
require "tmpdir"
require "rspec/expectations"
require_relative "../lib/rails_formal/gen_audit"

class GenLocalIntegerExpansionTest < Minitest::Test
  SRC = <<~RUBY
    def step(x,y); a=x.succ; b=y.next; a-b; end
    def clamp(x,y); a=[x,y,3].max; b=[a,y,7].min; b+1; end
    def powers(x); a=x << -2; b=a >> -3; b+1; end
    RSpec::Matchers.define(:gate) do |n|
      match do |x|
        a = [x.succ,n,3].min
        next true if a < 0
        b = a << 2
        b >= n
      end
    end
  RUBY

  def scan(src)
    RailsFormal::GenSourceAudit.new.tap { |s| s.scan(src,"expansion_spec.rb") }
  end

  def test_original_call_metadata
    src = "def calc(x); a=x+1; a*2; end"
    audit = scan(src)
    seq = RubyVM::InstructionSequence.compile(src).to_a[13].grep(Array).find { |ins| ins.first == :definemethod }.last
    seq[13].grep(Array).find { |ins| ins.first == :opt_plus }[1][:flag] = 0
    pair = audit.send(:local_translation,Prism.parse(src).value.statements.body.first,seq)
    refute_nil pair
    audit.proofs[0][1,2] = pair
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit,dir)
      assert_equal "unknown",audit.proofs.first.first["status"]
    end
  end

  OPS = "def calc(x,y); a=x+1; b=-a; c=a.abs; d=(b & c) | y; e=d/3; e%7 != x; end"

  def test_operand_shape
    [[:jump,12],[:getlocal_WC_0,:label_3],[:leave,0],[:opt_plus,1],
     [:opt_neq,{mid: :!=,flag:16,orig_argc:1}],
     [:opt_send_without_block,{mid: :abs,flag:16,orig_argc:0,kw_arg:[]}]].each do |ins|
      assert_equal ".invalid",RailsFormal::GenLocals.yarv_term(ins)
    end
  end

  def test_original_opcodes
    audit = scan(OPS)
    seq = RubyVM::InstructionSequence.compile(OPS).to_a[13].grep(Array).find { |ins| ins.first == :definemethod }.last
    assert_equal seq[13].grep(Array),audit.proofs.fetch(0)[1].fetch(7)
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit,dir)
      assert_equal "proved",audit.proofs.first.first["status"]
      assert_includes File.read(File.join(dir,"translation0.lean")),"theorem yarvTranslation0"
    end
    obj = Class.new { class_eval(OPS) }.new
    [-17,-1,0,1,4,2**70].product([-8,-1,0,3,15]).each do |x,y|
      n = x+1
      expected = (((-n & n.abs) | y).div(3)).modulo(7) != x
      assert_equal expected,obj.calc(x,y)
    end
  end

  def test_call_fields_and_terminal
    [
      [:opt_plus, ->(ins) { ins[1][:mid] = :- }],
      [:opt_plus, ->(ins) { ins[0] = :opt_minus }],
      [:opt_and, ->(ins) { ins[1][:orig_argc] = 0 }],
      [:opt_neq, ->(ins) { ins[1][:flag] = 0 }],
      [:opt_neq, ->(ins) { ins[2][:mid] = :== }],
      [:leave, ->(ins) { ins[0] = :nop }]
    ].each do |kind,mutate|
      audit = scan(OPS)
      row,tree,ops = audit.proofs.fetch(0)
      before = Marshal.dump([tree[6],ops])
      mutate.call(tree[7].find { |ins| Array === ins && ins.first == kind })
      Dir.mktmpdir do |dir|
        RailsFormal::GenAudit.source_proof(audit,dir)
        assert_equal "unknown",row["status"],kind.to_s
        assert_equal before,Marshal.dump([tree[6],ops])
      end
    end
  end

  def test_expansion
    audit = scan(SRC)
    assert_equal 4,audit.proofs.size
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit,dir)
      assert_equal ["proved"]*4,audit.proofs.map { |r,*| r["status"] }
      proof = File.read(File.join(dir,"translation0.lean"))
      assert_equal 4,proof.scan(/^theorem expandedTranslation/).size
    end
    obj = Class.new { include RSpec::Matchers; class_eval(SRC) }.new
    [-2**70,-13,-4,-1,0,1,3,9,2**70].product([-6,0,4,12]).each do |x,y|
      assert_equal x-y,obj.step(x,y)
      assert_equal (y < 7 ? y : 7)+1,obj.clamp(x,y)
      assert_equal x.div(4)*8+1,obj.powers(x)
      a = [x+1,y,3].sort.first
      assert_equal a.negative? || a*4 >= y,obj.gate(y).matches?(x)
    end
  end

  def test_signed_shift_boundaries
    counts = [-4096,-1,0,1,4096]
    source = counts.each_with_index.map do |n,i|
      "def shifts_#{i}(x); a=x << #{n}; b=x >> #{n}; a-b; end"
    end.join("\n")
    audit = scan(source)
    assert_equal counts.size,audit.proofs.size
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit,dir)
      assert_equal ["proved"]*counts.size,audit.proofs.map { |row,*| row["status"] }
    end
    obj = Class.new { class_eval(source) }.new
    counts.each_with_index do |n,i|
      [-17,-1,0,3,16].each do |x|
        factor = 2**n.abs
        delta = x*factor - x.div(factor)
        assert_equal n.negative? ? -delta : delta,obj.public_send("shifts_#{i}",x)
      end
    end
    [-4097,4097].each { |n| assert_empty scan("def bad(x); a=x << #{n}; a+1; end").proofs }
  end

  def test_compact_only_mutations
    [[0,:succ,[:shift,false,1]], [1,:extrema,[:extrema,3,2]],
     [1,:extrema,[:extrema,2,1]], [2,:shift,[:shift,false,2]]].each do |line,kind,replacement|
      audit = scan(SRC.lines.fetch(line))
      row,tree,ops = audit.proofs.fetch(0)
      before = Marshal.dump([tree[5],ops])
      tree.fetch(6).find { |ins| ins.first == kind }.replace(replacement)
      Dir.mktmpdir do |dir|
        RailsFormal::GenAudit.source_proof(audit,dir)
        assert_equal "unknown",row["status"]
        assert_equal before,Marshal.dump([tree[5],ops])
      end
    end
  end
end
