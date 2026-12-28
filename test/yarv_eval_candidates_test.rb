require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/yarv_memory"

class YarvEvalCandidatesTest < Minitest::Test
  def project(text)
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      File.binwrite(File.join(root,"spec","choices_spec.rb"),text)
      yield root
    end
  end

  def static(text)
    project(text) { |root| RailsFormal::YarvEvalCandidates.analyze(root:root,dir:root) }
  end

  def test_unexecuted_model_and_negative_certificate
    source = <<~'RUBY'
      raise "must not execute this file"
      eval("x " + (flag ? "+= 1" : "-= 1")) if false
    RUBY
    project(source) do |root|
      r = RailsFormal::YarvEvalCandidates.analyze(root:root,dir:root)
      assert_equal "proved",r["status"],r.inspect
      assert_equal "unknown",r["project_proof"]
      rows = r.fetch("sites").first["candidates"]
      assert_equal ["x += 1","x -= 1"].map { |s| Digest::SHA256.hexdigest(s) },rows.map { |c| c["sha256"] }
      assert rows.all? { |c| c["observation"] == "unobserved" && c["execution_proof"] == "unknown" }
      lean = File.binread(File.join(root,"eval_candidates.lean"))
      broken = lean.sub(/def alternatives0 .*$/, "def alternatives0 : List Bytes := [[120,32,43,61,32,49]]")
      refute_equal lean,broken
      assert_equal "unknown",RailsFormal::GenAudit.verify(root,"omitted.lean",broken)["status"]
    end
  end

  def test_case_interpolation_and_product
    source = <<~'RUBY'
      instance_eval((a ? "x" : "y") + " = #{case b; when 1 then 2; when 2 then 3; else 4; end}")
    RUBY
    r = static(source)
    assert_equal "proved",r["status"],r.inspect
    expected = %w[x y].product([2,3,4]).map { |x,n| Digest::SHA256.hexdigest("#{x} = #{n}") }
    assert_equal expected,r["sites"].first["candidates"].map { |c| c["sha256"] }
  end

  def test_nested_unexecuted_source
    result = static(%q{eval("eval(flag ? 'x + 1' : 'x - 1')") if false})
    assert_equal "proved",result["status"],result.inspect
    outer,inner = result["sites"]
    assert_equal outer["candidates"].first["nested_source"],inner["path"]
    assert_equal 2,inner["candidates"].size
    assert inner["candidates"].all? { |c| c["observation"] == "unobserved" }
  end

  def test_unsupported_branch_and_limits_do_not_prove_coverage
    large = Array.new(5,'(flag ? "a" : "b")').join(" + ")
    ['eval(flag ? "x" : input())',"eval(#{large})",'eval(gets)'].each do |source|
      r = static(source)
      assert_equal "unknown",r["status"],r.inspect
      refute r.key?("certificate")
    end
    r = static('def f(flag); code = flag ? "a" : "b"; eval(code); end')
    assert_equal "discovery_only",r["sites"].first["reason"]
    assert_equal 2,r["sites"].first["candidates"].size
    assert_equal "unknown",r["status"]
  end

  def test_compilation_outside_the_model
    project('eval("x")') do |root|
      origins = [{"parent"=>"spec/choices_spec.rb","offset"=>0,"source_sha256"=>Digest::SHA256.hexdigest("y")}]
      r = RailsFormal::YarvEvalCandidates.analyze(root:root,dir:root,origins:origins)
      assert_equal "observed_outside_model",r["sites"].first["reason"]
      assert_equal "unknown",r["status"]
      refute r.key?("certificate")
    end
  end

  def test_untaken_alternative_at_observed_site
    source = <<~'RUBY'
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
          eval(cell[:score] == 10 ? "cell[:score] = 100; cell[:score] = 10" : "raise 'not selected'")
          resume << true
          thread.value
          expect(cell[:score]).to eq(13)
        end
      end
    RUBY
    project(source) do |root|
      r = RailsFormal::YarvMemory.analyze(root:root,dir:root,dynamic:true)
      assert_equal "refuted",r["status"],r.inspect
      assert_equal 0,r["rspec_exit"]
      assert_empty r["unobserved_eval_sites"]
      assert_equal "proved",r.dig("eval_candidates","status")
      values = r.dig("eval_candidates","sites",0,"candidates")
      assert_equal %w[compiled unobserved],values.map { |v| v["observation"] }
      assert_equal ["unknown"],values.map { |v| v["execution_proof"] }.uniq
    end
  end
end
