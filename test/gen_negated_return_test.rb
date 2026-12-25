require "minitest/autorun"
require "tmpdir"
require "rspec/expectations"
require_relative "../lib/rails_formal/gen_audit"

class GenNegatedReturnTest < Minitest::Test
  SRC = <<~RUBY
    def outside(x,y) = !(x >= 0 && x < y)
    def right(x,y) = x > 0 && !(x == y)
    def left(x,y) = !(x > 0) || y == 0
    def nested(x,y) = !(x < 0 || !(x == y)) && y < 4
    RSpec::Matchers.define(:beyond) { |n| match { |x| !(x >= 0 && x < n) } }
  RUBY

  def scan(src)
    RailsFormal::GenSourceAudit.new.tap { |s| s.scan(src,"boolean_return_spec.rb") }
  end

  def test_boolean_returns
    s = scan(SRC)
    assert_equal 5,s.direct_inputs.size
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(s,dir)
      assert_equal ["proved"]*5,s.proofs.map { |r,*| r["status"] }
      assert_equal 5,File.read(File.join(dir,"translation0.lean")).scan(/^theorem sharedPaths/).size
    end
    obj = Class.new { include RSpec::Matchers; class_eval(SRC) }.new
    [-2**70,-5,-1,0,1,2,3,4,6,2**70].repeated_permutation(2) do |x,y|
      inside = (0...y).cover?(x)
      assert_equal !inside,obj.outside(x,y)
      assert_equal (x.positive? && x!=y),obj.right(x,y)
      assert_equal (x<=0 || y.zero?),obj.left(x,y)
      assert_equal (x>=0 && x==y && y<=3),obj.nested(x,y)
      assert_equal !inside,obj.beyond(y).matches?(x)
    end
  end

  def test_runtime_shared_labels
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      File.write(File.join(root,"spec","shared_spec.rb"),<<~'SPEC')
        RSpec.describe "dynamic guard" do
          it do
            eval("def dynamic_choice(x,y) = !!(x < 0 || !(x < y))")
            expect(dynamic_choice(-2,1)).to eq(true)
            expect(dynamic_choice(1,4)).to eq(false)
            expect(dynamic_choice(5,4)).to eq(true)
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
      proof = File.read(File.join(out,cert["file"]))
      assert_equal 2,proof.scan(/^theorem sharedPaths/).size
      assert_equal [3,3],proof.lines.grep(/^def directCode/).map { |line| line.scan(/\.opt_not /).size }
    end
  end

  def test_negation_mutations
    [[:nop], [:opt_not,{mid: :!,flag: 0,orig_argc: 0}], [:opt_not,{mid: :!,flag: 16,orig_argc: 1}], [:opt_not,{mid: :~,flag: 16,orig_argc: 0}]].each do |replacement|
      s = scan(SRC.lines.last)
      insns = s.direct_inputs.fetch(0).last
      before = Marshal.dump(s.proofs.first.drop(1))
      index = insns.index { |ins| Array === ins && ins.first == :opt_not }
      insns[index] = replacement
      Dir.mktmpdir do |dir|
        RailsFormal::GenAudit.source_proof(s,dir)
        assert_equal "unknown",s.proofs.first.first["status"]
        assert_equal before,Marshal.dump(s.proofs.first.drop(1))
      end
    end
  end
end
