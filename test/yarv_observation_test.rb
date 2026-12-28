require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/yarv_observation"

class YarvObservationTest < Minitest::Test
  def run_spec(body)
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      path = File.join(dir,"spec","observed_spec.rb")
      File.binwrite(path,("RSpec.describe 'binding' do\n  it 'measures' do\n" + body + "\n  end\nend\n").gsub("\n","\r\n"))
      result = RailsFormal::YarvObservation.analyze(root:dir,dir:dir)
      yield result,dir,path
    end
  end

  def test_iteration_polarity_and_raw_file_digest
    run_spec(<<~SPEC) do |r,dir,path|
      3.times { |i| expect(i).not_to eq(-1) }
      expect(false).to eq(false)
      expect(2).to_not eq(3)
    SPEC
      assert_equal "observed",r["status"],r.inspect
      assert_equal "unknown",r["project_proof"]
      assert_equal [0,1,2,false,2],r["events"].map { |e| e["actual"] }
      assert_equal [3,3,3,4,5],r["events"].map { |e| e["line"] }
      assert_equal [Digest::SHA256.file(path).hexdigest],r["events"].map { |e| e["file_sha256"] }.uniq
      assert_equal "proved",r.dig("certificate","status")
      altered = r["events"].map(&:dup)
      altered.first["line"] += 1
      refute_equal r.dig("certificate","sha256"),Digest::SHA256.hexdigest(RailsFormal::YarvObservation.proof(altered))
      altered.last["actual"] = 3
      proof = RailsFormal::YarvObservation.proof(altered)
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"changed.lean",proof)["status"]
    end
  end

  def test_ambiguous_same_line
    run_spec("expect(1).to eq(1); expect(2).to eq(2)") do |r,dir,_|
      assert_equal "unknown",r["status"]
      assert_equal 2,r.fetch("unobserved").size
      assert_equal "ambiguous call site",r["issues"].first["reason"]
      refute File.exist?(File.join(dir,"observations.lean"))
    end
  end

  def test_unexecuted_and_failed_assertions
    ["expect(1).to eq(1)\nexpect(0).to eq(2) if false",
     "aggregate_failures { expect(1).to eq(2) }","expect(1).to eq(1+0)"].each do |body|
      run_spec(body) do |r,_,_|
        assert_equal "unknown",r["status"]
        refute_empty r.fetch("unobserved")
        refute r.key?("certificate")
      end
    end
  end

  def test_source_changed_during_run
    run_spec("expect(1).to eq(1)\nFile.open(__FILE__, 'ab') { |f| f.write('#') }") do |r,_,_|
      assert_equal "unknown",r["status"]
      assert_match(/snapshot changed/,r["reason"])
    end
  end
end
