require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenEvalChainTest < Minitest::Test
  SOURCE = <<~'RUBY'
    def make(x)
      binding
    end
    def advance(env)
      eval("x += 2",env)
    end
    def scale(env)
      env.eval("x *= 3")
    end
    def extend_frame(env)
      env.eval("y = x - 3; x = y * 4")
    end
    def unsupported(env)
      env.eval("x.to_s")
    end
    RSpec.describe "state continuity" do
      it do
        a = make(1)
        b = make(5)
        expect(advance(a)).to eq(3)
        expect(advance(b)).to eq(7)
        expect(scale(a)).to eq(9)
        b.local_variable_set(:x,812345)
        expect(scale(b)).to eq(2437035)
        expect(advance(a)).to eq(11)
        c = make(8)
        expect(advance(c)).to eq(10)
        expect(scale(c)).to eq(30)
        expect(unsupported(c)).to eq("30")
        d = make(7)
        expect(extend_frame(d)).to eq(16)
        expect(d.local_variable_get(:y)).to eq(4)
      end
    end
  RUBY

  def test_interleaved_instances_and_external_mutation
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","chain_spec.rb"),SOURCE)
      out = File.join(dir,"out")
      capture_io { assert_equal 1,RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      runtime = JSON.parse(File.binread(File.join(out,"audit.json"))).fetch("runtime")
      assert_equal 0,runtime["exit_code"]
      assert_equal ["proved"]*7+["unknown","proved"],runtime["events"].filter_map { |e| e.dig("eval_scope","status") }
      assert_equal ["matched"]*8,runtime["events"].filter_map { |e| e.dig("eval_scope","runtime_comparison") }
      ok,gap,incomplete = runtime.fetch("eval_chains")
      assert_equal [3,"proved"],ok.values_at("steps","status"),ok.inspect
      assert_equal [2,"unknown","state_gap"],gap.values_at("steps","status","reason")
      assert_equal [3,"unknown","incomplete_chain"],incomplete.values_at("steps","status","reason")
      refute_includes runtime.to_json,"812345"
      assert_equal 1,Dir[File.join(out,"eval_chain_*.lean")].size
      proof = File.binread(File.join(out,ok.fetch("file")))
      # Preserve every return value, but drop the last outer write.
      wrong = proof.sub("[[some w2]]","[[some w1]]")
      refute_equal proof,wrong
      assert_equal "unknown",RailsFormal::GenAudit.verify(out,"wrong.lean",wrong)["status"]
    end
  end
  def test_refined_arithmetic_disagrees_with_integer_model
    source = <<~'RUBY'
      def native_result(x)
        eval("x + 2")
      end
      module ChangedPlus
        refine Integer do
          def +(n)
            self - n
          end
        end
      end
      using ChangedPlus
      def saved(x)
        binding
      end
      def wrong_result(env)
        env.eval("x + 2")
      end
      def wrong_state(env)
        eval("x += 2; 42",env)
      end
      def implicit_result(x)
        eval("x + 2")
      end
      def direct_state(x)
        eval("x += 2; 42",binding)
        x
      end
      RSpec.describe "refined arithmetic" do
        it do
          env = saved(8)
          expect(wrong_result(env)).to eq(6)
          expect(wrong_state(env)).to eq(42)
          expect(env.local_variable_get(:x)).to eq(6)
          expect(native_result(8)).to eq(10)
          expect(implicit_result(8)).to eq(6)
          expect(direct_state(8)).to eq(6)
        end
      end
    RUBY
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","changed_spec.rb"),source)
      out = File.join(dir,"out")
      capture_io { assert_equal 1,RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      runtime = JSON.parse(File.binread(File.join(out,"audit.json"))).fetch("runtime")
      assert_equal 0,runtime["exit_code"]
      scopes = runtime["events"].filter_map { |e| e["eval_scope"] }
      assert_equal %w[unknown unknown proved unknown unknown],scopes.map { |s| s["status"] },scopes.inspect
      assert_equal %w[return_mismatch state_mismatch]*2,scopes.filter_map { |s| s["reason"] }
      assert_equal %w[return_mismatch state_mismatch matched return_mismatch state_mismatch],scopes.map { |s| s["runtime_comparison"] }
      assert_equal "unknown",runtime.fetch("eval_chains").first["status"]
    end
  end
end
