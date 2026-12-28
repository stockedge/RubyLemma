require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/yarv_memory"

class YarvEvalOriginsTest < Minitest::Test
  SPEC = <<~'RUBY'
    RSpec.describe "versioned update" do
      it "overwrites an intervening update" do
        cell = {score: 10}
        ready, resume = Queue.new, Queue.new
        delta = -> { ready << true; resume.pop; 3 }
        thread = Thread.new do
          cell[:score] += delta.call
        end
        raise "timeout" unless ready.pop(timeout: 5)
        body = "cell[:score] = 100; cell[:score] = 10"
        eval(body, binding, "generated.rb", 51)
        resume << true
        thread.value
        expect(cell[:score]).to eq(13)
      end
    end
  RUBY
  CALL = 'eval(body, binding, "generated.rb", 51)'
  NESTED = %q{eval("eval(body, binding, 'generated.rb', 51)", binding, "generated.rb", 51)}

  def project(code)
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      File.binwrite(File.join(root,"spec","memory_spec.rb"),SPEC.sub(CALL,code))
      yield root
    end
  end

  def observe(code)
    project(code) { |root| RailsFormal::YarvMemory.analyze(root:root,dir:root,dynamic:true) }
  end

  def test_nested_reused_filename_and_line
    r = observe(NESTED)
    assert_equal "refuted",r["status"],r.inspect
    assert_equal 0,r["rspec_exit"]
    assert_equal "proved",r.dig("certificate","status")
    assert_equal [10,100,10,13,13],r["cells"].first["accesses"].map { |e| e["value"] }
    assert_equal [3],r["cells"].first["stale"]
    assert_equal ["spec/memory_spec.rb","eval:0"],r["eval_origins"].map { |o| o["parent"] }
    assert_equal [nil,0],r["eval_origins"].map { |o| o["parent_ordinal"] }
    assert_equal ["eval:1","eval:1"],r["cells"].first["accesses"][1,2].map { |e| e["path"] }
    refute_includes JSON.generate(r),"cell[:score] = 100"
    r["eval_origins"].last["parent_ordinal"] = 1
    Dir.mktmpdir do |dir|
      lean = RailsFormal::YarvMemory.proof(r["cells"]) + RailsFormal::YarvEvalOrigins.proof(r["eval_origins"])
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad.lean",lean)["status"]
    end
  end

  def test_binding_and_single_evaluation
    r = observe(<<~'RUBY')
      n = 0
      observed = 0
      source = -> { n += 1; "observed = 7; " + body }
      eval(source.call)
      raise "binding" unless n == 1 && observed == 7
      eval("raise 'unreachable'") if false
    RUBY
    assert_equal "refuted",r["status"],r.inspect
    assert_equal 0,r["rspec_exit"]
    assert_equal 1,r.fetch("unobserved_eval_sites").size
    assert_equal "unknown",r["unobserved_eval_sites"].first["status"]
  end

  def test_string_variants
    {"binding.eval(body)"=>"eval","Class.new.class_eval(body)"=>"class_eval",
     "Object.new.instance_eval(body)"=>"instance_eval","Module.new.module_eval(body)"=>"module_eval"}.each do |code,kind|
      r = observe(code)
      assert_equal "refuted",r["status"],[code,r].inspect
      assert_equal kind,r.fetch("eval_origins").first["kind"]
    end
  end

  def test_indirect_call_cannot_hide_updates
    r = observe("send(:eval, body, binding)")
    assert_equal 0,r["rspec_exit"]
    assert_equal "unknown",r["status"]
    assert_equal "unattributed eval",r["reason"]
  end

  def test_generated_source_and_origin_tampering
    project(NESTED) do |root|
      doc,status = RailsFormal::GenRuntime.execute(root,"spec",observe_memory: :indexes)
      assert_equal 0,status
      {"source"=>"cell[:score] = 8","offset"=>7,"parent_sha256"=>"wrong","compiled_sha256"=>"wrong",
       "caller_line"=>50,"parent"=>"eval:1"}.each do |k,v|
        copy = Marshal.load(Marshal.dump(doc))
        copy["generated"].last[k] = v
        assert_raises(ArgumentError,KeyError) do
          RailsFormal::YarvEvalOrigins.validate(root,RailsFormal::YarvLocks.sources(root),copy)
        end
      end
    end
  end
end
