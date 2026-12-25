require "minitest/autorun"
require "tmpdir"
require "rspec/expectations"
require_relative "../lib/rails_formal/gen_audit"

class GenSharedDecisionTest < Minitest::Test
  SRC = <<~RUBY
    def within(x,y) = x >= 0 && x < y ? x+1 : y-1
    def outside(x,y) = x < 0 || x >= y ? false : true
    def select_it(x,y) = if x < 0 || y > 3 && x < y then x-y else y+x end
    def invert(x,y) = unless x > y && y != 0 then x == 0 else x >= 2 end
    RSpec::Matchers.define(:window) { |n| match { |x| x >= 0 && x < n ? x != 2 : x == -1 } }
    def grouped(x,y) = (x < 0 || x == y) && y < 4 ? x : y
  RUBY

  def scan(src)
    RailsFormal::GenSourceAudit.new.tap { |s| s.scan(src,"shared_spec.rb") }
  end

  def test_shared_targets
    s = scan(SRC)
    assert_equal 6,s.direct_inputs.size
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(s,dir)
      assert_equal ["proved"]*6,s.proofs.map { |r,*| r["status"] }
      assert_equal 6,File.read(File.join(dir,"translation0.lean")).scan(/^theorem sharedPaths/).size
    end
    obj = Class.new { include RSpec::Matchers; class_eval(SRC) }.new
    [-2**70,-5,-1,0,1,2,3,4,6,2**70].repeated_permutation(2) do |x,y|
      inside = (0...y).cover?(x)
      assert_equal inside ? x+1 : y-1,obj.within(x,y)
      assert_equal inside,obj.outside(x,y)
      assert_equal (x.negative? || (y>=4 && y>x)) ? x-y : y+x,obj.select_it(x,y)
      assert_equal (x<=y || y.zero?) ? x.zero? : x>=2,obj.invert(x,y)
      assert_equal inside ? x!=2 : x == -1,obj.window(y).matches?(x)
      assert_equal (y<=3 && (x.negative? || x==y)) ? x : y,obj.grouped(x,y)
    end
  end

  def test_duplicate_stack_mutations
    [:dup,:pop].each do |op|
      s = scan(SRC.lines.last)
      insns = s.direct_inputs.fetch(0).last
      before = Marshal.dump(s.proofs.first.drop(1))
      insns[insns.index([op])] = [:nop]
      Dir.mktmpdir do |dir|
        RailsFormal::GenAudit.source_proof(s,dir)
        assert_equal "unknown",s.proofs.first.first["status"]
        assert_equal before,Marshal.dump(s.proofs.first.drop(1))
      end
    end
  end

  def test_runtime_shared_labels
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      File.write(File.join(root,"spec","shared_spec.rb"),<<~'SPEC')
        RSpec.describe "dynamic guard" do
          it do
            eval("def dynamic_choice(x,y) = x < 0 || y > 3 && x < y ? x-y : y+x")
            expect(dynamic_choice(-2,1)).to eq(-3)
            expect(dynamic_choice(1,4)).to eq(-3)
            expect(dynamic_choice(1,2)).to eq(3)
            expect(dynamic_choice(5,4)).to eq(9)
          end
        end
      SPEC
      out = File.join(root,"out")
      capture_io { assert_equal 0,RailsFormal::GenAudit.run(["--app",root,"--runtime","--out",out]) }
      report = JSON.parse(File.binread(File.join(out,"audit.json")))
      assert_equal "unknown",report["whole_program"]
      assert_equal 0,report.dig("runtime","exit_code")
      row = report.dig("runtime","events").find { |e| e["candidate_binding"] }
      assert_equal "observed",row.dig("candidate_binding","status")
      cert = report.dig("translation","certificates",0)
      assert_equal "proved",cert["status"]
      assert_equal 2,File.read(File.join(out,cert["file"])).scan(/^theorem sharedPaths/).size
    end
  end

  def test_retarget
    [0,1].each do |index|
      s = scan(SRC.lines.fetch(2))
      iso = s.direct_inputs.fetch(0).last
      edges = iso.select { |op| Array === op && [:branchif,:branchunless].include?(op.first) }
      refute_equal edges[0].last,edges[1].last
      edges[index][1] = edges[1-index].last
      Dir.mktmpdir do |dir|
        RailsFormal::GenAudit.source_proof(s,dir)
        assert_equal "unknown",s.proofs.first.first["status"]
      end
    end
  end
end
