require "minitest/autorun"
require "tmpdir"
require "rspec/expectations"
require_relative "../lib/rails_formal/gen_audit"

class GenDirectIseqTest < Minitest::Test
  SRC = <<~RUBY
    def calc(x,y,z) = (x-y)*z
    def down(x) = x >> 0
    def near(x,y) = (x-y).abs <= 7
    RSpec::Matchers.define(:under) { |a,b| match { |x| x.succ < a*b } }
  RUBY

  def scan(src)
    RailsFormal::GenSourceAudit.new.tap { |a| a.scan(src,"single_spec.rb") }
  end

  def test_single
    s = scan(SRC)
    assert_equal 4,s.proofs.size
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(s,dir)
      assert_equal ["proved"]*4,s.proofs.map { |r,*| r["status"] }
      proof = File.read(File.join(dir,"translation0.lean"))
      assert_equal 4,proof.scan(/^theorem directTranslation/).size
      assert_equal 4,proof.scan(/^theorem translation/).size
    end
    obj = Class.new { include RSpec::Matchers; class_eval(SRC) }.new
    [-12,-1,0,2,9].repeated_permutation(3) do |x,y,z|
      assert_equal x*z-y*z,obj.calc(x,y,z)
      assert_equal x,obj.down(x)
      assert_equal (y-7..y+7).cover?(x),obj.near(x,y)
      assert_equal x<y*z-1,obj.under(y,z).matches?(x)
    end
  end

  def test_runtime_eval_pair
    Dir.mktmpdir do |root|
      dir = File.join(root,"spec")
      Dir.mkdir(dir)
      File.write(File.join(dir,"direct_spec.rb"),<<~'SPEC')
        RSpec.describe "dynamic method" do
          it do
            eval("def pair_sum(x,y) = x+y")
            expect(pair_sum(7,8)).to eq(15)
          end
        end
      SPEC
      out = File.join(root,"out")
      capture_io { assert_equal 0,RailsFormal::GenAudit.run(["--app",root,"--runtime","--out",out]) }
      report = JSON.parse(File.binread(File.join(out,"audit.json")))
      assert_equal 0,report.dig("runtime","exit_code")
      assert_equal "unknown",report["whole_program"]
      event = report.dig("runtime","events").find { |e| e["candidate_binding"] }
      assert_equal "observed",event.dig("candidate_binding","status")
      pair = event.dig("candidate_binding","methods",0)
      refute_equal pair["static_proof"],pair["runtime_proof"]
      cert = report.dig("translation","certificates",0)
      assert_equal "proved",cert["status"]
      text = File.read(File.join(out,cert["file"]))
      pair.values_at("static_proof","runtime_proof").each do |i|
        assert_includes text,"theorem directTranslation#{i} "
      end
    end
  end

  def test_raw_edits
    [[0,:opt_mult,->(op) { op[1][:flag]=0 }],
     [2,:opt_le,->(op) { op[1][:orig_argc]=0 }],
     [3,:getlocal_WC_1,->(op) { op[1]=3 }]].each do |line,kind,change|
      s = scan(SRC.lines.fetch(line))
      row,tree,code = s.proofs.fetch(0)
      before = Marshal.dump([tree,code])
      change.call(s.direct_inputs.fetch(0).last.find { |op| op.first == kind })
      Dir.mktmpdir do |dir|
        RailsFormal::GenAudit.source_proof(s,dir)
        assert_equal "unknown",row["status"]
        assert_equal before,Marshal.dump([tree,code])
      end
    end
  end
end
