require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenEvalBindingTest < Minitest::Test
  SPEC = <<~'RUBY'
    def install(flag)
      src = flag ? "def scaled(x) = x * 2" : "def shifted(x) = x + 3"
      eval(src, binding, "generated.rb", 44)
    end
    RSpec.describe "generated" do
      it { install(true); expect(scaled(6)).to eq(12) }
      it { install(false); expect(shifted(6)).to eq(9) }
      it { eval("def f(x) = x"); eval("def f(x) = x"); expect(f(1)).to eq(1) }
      it { Class.new.class_eval("def scaled(x) = x * 2") }
    end
  RUBY

  # Only the isolated RSpec subprocess lacks the optional CRuby API.
  WITHOUT_NODE_IDS = <<~'RUBY'
    if defined?(RubyVM::AbstractSyntaxTree) && RubyVM::AbstractSyntaxTree.respond_to?(:node_id_for_backtrace_location)
      RubyVM::AbstractSyntaxTree.singleton_class.send(:undef_method,:node_id_for_backtrace_location)
    end
  RUBY

  def test_real_observations
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","eval_spec.rb"),WITHOUT_NODE_IDS + SPEC)
      out = File.join(dir,"out")
      capture_io { assert_equal 1,RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      report = JSON.parse(File.binread(File.join(out,"audit.json")))
      assert_equal 0,report["runtime"]["exit_code"]
      rows = report["runtime"]["events"].select { |e| e["kind"]=="dynamic_compile" && e["unit"] }
      assert_equal 5,rows.size
      matched = rows.select { |e| e.dig("candidate_binding","status")=="observed" }
      assert_equal 3,matched.size
      assert_equal %w[scaled scaled shifted],matched.map { |e| e.dig("candidate_binding","methods",0,"name") }.sort
      assert_equal 3,matched.map { |e| e.dig("candidate_binding","candidate_unit") }.uniq.size
      assert_equal ["ambiguous_site"]*2,rows.filter_map { |e| e.dig("candidate_binding","reason") }
      assert_equal "unknown",report["units"].first["dynamic"].first["status"]
      assert_equal [1,2],report["units"].first["dynamic"].first["observed_candidates"].sort
      assert_equal({"observed"=>3,"ambiguous_site"=>2},report.dig("runtime","eval_bindings"))
      assert_equal "unknown",report["whole_program"]
    end
  end
  def test_ambiguous_literal_sites_cannot_pass_audit
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      file = File.join(root,"spec","literal_spec.rb")
      code = 'RSpec.describe("code") { it { eval("def a(x) = x"); eval("def b(x) = x"); expect(b(3)).to eq(3) } }'
      args = ["--app",root,"--runtime","--out",File.join(root,"out")]
      File.write(file,WITHOUT_NODE_IDS + code)
      capture_io { assert_equal 1,RailsFormal::GenAudit.run(args) }
      report = JSON.parse(File.binread(File.join(root,"out","audit.json")))
      assert_equal 0,report["unresolved_sites"]
      assert_equal 2,report.dig("runtime","eval_bindings","ambiguous_site")
      File.write(file,code.sub("; eval", ";\neval"))
      capture_io { assert_equal 0,RailsFormal::GenAudit.run(args) }
      report = JSON.parse(File.binread(File.join(root,"out","audit.json")))
      assert_equal 2,report.dig("runtime","eval_bindings","observed")
      assert_equal "unknown",report["whole_program"]
    end
  end

  def test_stale_and_divergent_records
    scan = RailsFormal::GenSourceAudit.new
    source = 'eval("def increment(x) = x + 1")'
    text = "def increment(x) = x + 1"
    scan.scan(source,"sample.rb")
    scan.scan(text,"observed",compiled:RubyVM::InstructionSequence.compile(text))
    event = {"kind"=>"dynamic_compile","sha256"=>Digest::SHA256.hexdigest(text),"unit"=>2,
      "caller"=>{"path"=>"sample.rb","line"=>1,"method"=>"eval","sha256"=>Digest::SHA256.hexdigest(source)}}
    doc = {"events"=>[event],"errors"=>0,"truncated"=>false,"exit_code"=>0}
    reason = lambda do
      RailsFormal::GenEvalBinding.bind(scan,doc)
      event.dig("candidate_binding","reason")
    end
    assert_equal "unproved_method",reason.call
    Dir.mktmpdir { |dir| RailsFormal::GenAudit.source_proof(scan,dir) }
    assert_nil reason.call
    assert_equal "observed",event.dig("candidate_binding","status")
    assert_equal "unique_line",event.dig("candidate_binding","attribution")
    event["caller"]["node_id"] = -1
    assert_equal "invalid_node_id",reason.call
    event["caller"]["node_id"] = 999999
    assert_equal "node_mismatch",reason.call
    event["caller"].delete("node_id")
    doc["truncated"] = true
    assert_equal "incomplete_runtime",reason.call
    doc["truncated"] = false
    event["caller"]["sha256"] = "stale"
    assert_equal "changed_source",reason.call
    event["caller"]["sha256"] = Digest::SHA256.hexdigest(source)
    event["sha256"] = "unseen"
    assert_equal "no_unique_candidate",reason.call
    event["sha256"] = Digest::SHA256.hexdigest(text)
    scan.proofs.last.last[-1] = "minus"
    assert_equal "translation_mismatch",reason.call
  end
end
