require "minitest/autorun"
require "tmpdir"
require "rspec/expectations"
require_relative "../lib/rails_formal/gen_audit"

class GenDirectBranchTest < Minitest::Test
  SRC = <<~RUBY
    def f(x,y) = x>y ? x : y
    def g(x,y) = unless x<y then x-y else y-x end
    def h(x,y) = if x==y then 1 elsif x<y then x+1 else y-1 end
    def flag(x,y) = x>0 ? x<y : x!=y
    def cond(x,y) = x==0 ? false : x<y
    def back(x,y) = x<y ? x>0 : true
    RSpec::Matchers.define(:inside) { |n| match { |x| x < 0 ? -x <= n : x < n } }
  RUBY

  def scan(src)
    RailsFormal::GenSourceAudit.new.tap { |a| a.scan(src,"guards_spec.rb") }
  end

  def test_decisions
    a = scan(SRC)
    assert_equal 7,a.proofs.size
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(a,dir)
      assert_equal ["proved"]*7,a.proofs.map { |r,*| r["status"] }
      assert_equal 7,File.read(File.join(dir,"translation0.lean")).scan(/^theorem decisionAgreement/).size
    end
    obj = Class.new { include RSpec::Matchers; class_eval(SRC) }.new
    [-2**65,-5,-1,0,1,4,2**65].repeated_permutation(2) do |x,y|
      assert_equal [x,y].max,obj.f(x,y)
      assert_equal (x-y).abs,obj.g(x,y)
      assert_equal ({-1=>x+1,0=>1,1=>y-1}.fetch(x<=>y)),obj.h(x,y)
      assert_equal ((x>0 && x<y) || (x<=0 && x!=y)),obj.flag(x,y)
      assert_equal (x!=0 && x<y),obj.cond(x,y)
      assert_equal (x>=y || x>0),obj.back(x,y)
      assert_equal ((x<0 && x.abs<=y) || (x>=0 && x<y)),obj.inside(y).matches?(x)
    end
  end

  def test_parenthesized_condition_and_result_type
    src = "def mixed(x,y) = if (x>y) then 1 else true end"
    a = scan(src)
    assert_equal [0],a.direct_inputs.keys
    klass = Class.new { class_eval(src) }.new
    assert_equal 1,klass.mixed(2,1)
    assert_equal true,klass.mixed(1,2)
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(a,dir)
      assert_equal "proved",a.proofs.first.first["status"]
      original = a.direct_inputs.fetch(0).last
      original[original.index([:putobject,true])] = [:putobject_INT2FIX_1_]
      RailsFormal::GenAudit.source_proof(a,dir)
      assert_equal "unknown",a.proofs.first.first["status"]
    end
  end

  def test_dynamic_labels
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      File.write(File.join(root,"spec","conditional_spec.rb"),<<~'SPEC')
        RSpec.describe "compiled choice" do
          it do
            eval("def bounded(x,y) = x < y ? x : y")
            expect(bounded(3,7)).to eq(3)
            expect(bounded(9,7)).to eq(7)
          end
        end
      SPEC
      out = File.join(root,"out")
      capture_io { assert_equal 0,RailsFormal::GenAudit.run(["--app",root,"--runtime","--out",out]) }
      report = JSON.parse(File.binread(File.join(out,"audit.json")))
      assert_equal "unknown",report["whole_program"]
      assert_equal 0,report.dig("runtime","exit_code")
      event = report.dig("runtime","events").find { |e| e["candidate_binding"] }
      assert_equal "observed",event.dig("candidate_binding","status")
      cert = report.dig("translation","certificates",0)
      assert_equal "proved",cert["status"]
      proof = File.read(File.join(out,cert["file"]))
      assert_equal 2,proof.scan(/^theorem decisionAgreement/).size
    end
  end

  def test_raw_branch_edits
    [
      ->(ops) { ops.find { |op| Array === op && op.first==:branchunless }[0] = :branchif },
      ->(ops) { jumps=ops.select { |op| Array === op && op.first==:branchunless }; jumps.first[1]=jumps.last[1] },
      ->(ops) { ops.delete_at(ops.index([:leave])) },
      ->(ops) { ops.find { |op| Array === op && op.first==:opt_minus }[1][:flag]=0 }
    ].each do |edit|
      a = scan(SRC.lines.fetch(2))
      before = Marshal.dump(a.proofs.first.drop(1))
      edit.call(a.direct_inputs.fetch(0).last)
      Dir.mktmpdir do |dir|
        RailsFormal::GenAudit.source_proof(a,dir)
        assert_equal "unknown",a.proofs.first.first["status"]
        assert_equal before,Marshal.dump(a.proofs.first.drop(1))
      end
    end
  end
end
