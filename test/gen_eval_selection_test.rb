require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenEvalSelectionTest < Minitest::Test
  SOURCE = <<~'RUBY'
    def adjust(x)
      eval(x < 0 ? "x = 0 - x" : "x += 2")
    end
    def partial(x,flag)
      eval(flag ? "x += 1" : "x.to_s")
    end
    def conflict(flag)
      eval(flag ? "flag + 1" : "2")
    end
    def triple(x,a,b)
      eval(a ? "x - 1" : (b ? "x + 2" : "x * 3"))
    end
    RSpec.describe "selection" do
      it do
        expect(adjust(-7)).to eq(7)
        expect(adjust(3)).to eq(5)
        expect(triple(5,true,true)).to eq(4)
        expect(triple(5,false,true)).to eq(7)
        expect(triple(5,false,false)).to eq(15)
      end
    end
  RUBY

  def test_guard_and_body_share_the_same_integer
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","adjust_spec.rb"),SOURCE)
      out = File.join(dir,"out")
      capture_io { assert_equal 1,RailsFormal::GenAudit.run(["--app",dir,"--out",out]) }
      doc = JSON.parse(File.binread(File.join(out,"audit.json")))
      rows = doc["units"].first["dynamic"].map { |s| s.fetch("selected_eval") }
      assert_equal %w[proved unknown unknown proved],rows.map { |r| r["model_status"] },rows.inspect
      assert_equal %w[incomplete_candidates input_type_conflict],rows[1,2].map { |r| r["reason"] }
      proof = File.read(File.join(out,rows.first.fetch("file")))
      assert_includes proof,"theorem selectedEval (v0 : Int)"
      refute_includes proof,"x0_0"
      assert_includes proof,"RubyText.run"
      assert_includes proof,"theorem selectedEvalReplay"
      assert_equal ["proved","proved"],rows.values_at(0,3).map { |r| r["replay_status"] }
      wrong = proof.sub(".push (2)",".push (3)")
      refute_equal proof,wrong
      assert_equal "unknown",RailsFormal::GenAudit.verify(out,"wrong.lean",wrong)["status"]
    end
  end
end
