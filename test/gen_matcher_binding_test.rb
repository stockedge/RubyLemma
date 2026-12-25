require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenMatcherBindingTest < Minitest::Test
  SRC = <<~RUBY
    RSpec::Matchers.define(:check_value) { |n| match { |x| x<n } }; RSpec::Matchers.define(:check_value) { |n| match { |x| x>n } }
    RSpec::Matchers.define(:near) { |t,d| match { |x| diff=x-t; diff.abs<=d } }
    RSpec.describe "binding" do
      it { expect(4).to check_value(3) }
      it { expect(1).not_to check_value(3) }
      it { expect(-3).to near(-1,2) }
    end
  RUBY

  def test_real_selection
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      File.write(File.join(root,"spec","binding_spec.rb"),SRC)
      out = File.join(root,"out")
      capture_io { assert_equal 0,RailsFormal::GenAudit.run(["--app",root,"--runtime","--out",out]) }
      doc = JSON.parse(File.binread(File.join(out,"audit.json")))
      bodies = doc["runtime"]["events"].select { |e| e["kind"] == "matcher_body" }.sort_by { |e| e["example"] }
      assert_equal 3,bodies.size
      assert_equal [1,1,2],bodies.map { |e| e["proof_index"] }
      assert_equal [true,false,true],bodies.map { |e| e["result"] }
      assert_equal ["proved"]*3,bodies.map { |e| e["instance_check"] }
      assert_equal ["unknown"]*3,bodies.map { |e| e["semantics"] }
      assert_equal "unknown",doc["whole_program"]
      scan = RailsFormal::GenSourceAudit.new
      scan.scan(File.binread(File.join(root,"spec","binding_spec.rb")),"spec/binding_spec.rb")
      %w[sha256 iseq_digest location path matcher_name method].each do |key|
        changed = bodies.first.merge(key=>"wrong")
        assert_empty RailsFormal::GenMatcherBinding.bind(scan,doc["runtime"].merge("events"=>[changed]))
        assert_equal "unknown",changed["binding"]
        refute changed.key?("instance_certificate")
      end
      changed = bodies.first.merge("result"=>false)
      RailsFormal::GenAudit.source_proof(scan,out,doc["runtime"].merge("events"=>[changed]))
      assert_equal "unknown",changed["instance_check"]
      assert_equal "proved",scan.proofs[1].first["status"]
    end
  end
  def test_explicit_negative_body_is_not_the_positive_predicate
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      File.write(File.join(root,"spec","negative_spec.rb"),<<~RUBY)
        RSpec::Matchers.define(:custom_negation) do
          match { |x| x>0 }
          match_when_negated { |x| x==1 }
        end
        RSpec.describe("custom") { it { expect(1).not_to custom_negation } }
      RUBY
      doc,code = RailsFormal::GenRuntime.execute(root,File.join(root,"spec"),audit:true)
      assert_equal 0,code
      event = doc["events"].find { |e| e["kind"] == "matcher_body" }
      assert_equal "does_not_match?",event["method"]
      assert_equal "unknown",event["instance_check"]
      scan = RailsFormal::GenSourceAudit.new
      scan.scan(File.binread(File.join(root,"spec","negative_spec.rb")),"spec/negative_spec.rb")
      assert_equal %w[matches? does_not_match?],scan.proofs.map { |row| row.first["method"] }
      RailsFormal::GenAudit.source_proof(scan,root,doc.merge("exit_code"=>code))
      assert_equal 1,event["proof_index"]
      assert_equal "proved",event["instance_check"]
    end
  end
end
