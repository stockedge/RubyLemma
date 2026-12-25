require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenEvalStaticTest < Minitest::Test
  SOURCE = <<~'RUBY'
    def choose(x,flag)
      eval(flag ? "x += 3" : "y = x * 2; x = y - 1")
    end
    def unsafe(x)
      eval("raise 'must never run'")
    end
    def foreign(env)
      eval("x += 3",env)
    end
    RSpec.describe "one path" do
      it { expect(choose(7,true)).to eq(10) }
    end
  RUBY

  def test_conditional_translation_without_running_other_branch
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","branch_spec.rb"),SOURCE)
      [false,true].each do |runtime|
        out = File.join(dir,runtime ? "dynamic" : "static")
        args = ["--app",dir,"--out",out]
        args << "--runtime" if runtime
        capture_io { assert_equal 1,RailsFormal::GenAudit.run(args) }
        doc = JSON.parse(File.binread(File.join(out,"audit.json")))
        assert_equal "unknown",doc["whole_program"]
        rows = doc.fetch("eval_frame_candidates")
        assert_equal 4,rows.size
        choices = rows.select { |row| row["line"] == 2 }
        assert_equal ["proved","proved"],choices.map { |r| r["model_status"] },rows.inspect
        assert_equal ["unknown"]*4,rows.map { |r| r["status"] }
        assert_equal ["unknown","unknown"],rows.last(2).map { |r| r["model_status"] }
        assert_equal "external_binding",rows.last["reason"]
        assert_equal runtime ? %w[matched unobserved] : %w[unobserved unobserved],choices.map { |r| r["instruction_comparison"] }.sort
        choices.each do |row|
          assert_equal ["x"],row["integer_inputs"]
          assert_includes File.read(File.join(out,row.fetch("file"))),"theorem evalScope"
        end
        assert_equal 0,doc.dig("runtime","exit_code") if runtime
      end
    end
  end
  def test_nested_shadow_and_invalid_sources
    Dir.mktmpdir do |dir|
      tables = [[:x],[:x,:y]]
      cache = {}
      check = lambda do |src|
        catch(:invalid_scope) do
          RailsFormal::GenEvalStatic.new.compile_candidate(tables,src,false,dir,cache)
        end
      end
      ["", "# comment only", "x.to_s", "BEGIN { raise }", "x = 1; raise"].each do |src|
        result = check.call(src)
        refute_equal "proved",result["status"]
        assert result["reason"],src
      end
      assert_empty Dir[File.join(dir,"*.lean")]
      result = check.call("x += y; y = x * 2")
      assert_equal "proved",result["status"],result.inspect
      assert_equal({"x"=>1,"y"=>2},result["write_depths"])
      assert_equal ["x","y"],result["integer_inputs"]
    end
  end
  def nested_env(x,y)
    [4].map { |x| binding }.first
  end

  def test_real_nested_eval_against_synthetic_instructions
    Dir.mktmpdir do |dir|
      cache = {}
      %w[+ - *].each do |op|
        text = "tmp = x #{op} y; y = tmp + 1; x = y * 3"
        row = catch(:invalid_scope) do
          RailsFormal::GenEvalStatic.new.compile_candidate([[:x],[:x,:y]],text,true,dir,cache)
        end
        assert_equal "proved",row["status"],row.inspect
        env = nested_env(99,2)
        observed = nil
        trace = TracePoint.new(:script_compiled) do |tp|
          next unless tp.eval_script == text
          payload = RailsFormal::GenEvalScope.capture(tp,tp.instruction_sequence,[env,true,{}])
          observed = RailsFormal::GenEvalScope.instruction_digest(payload)
        end
        result = trace.enable { env.eval(text) }
        assert_equal ({ "+"=>21,"-"=>9,"*"=>27 }).fetch(op),result
        assert_equal row.fetch("instruction_sha256"),observed
      end
    end
  end
end
