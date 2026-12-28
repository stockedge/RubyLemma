require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/yarv_coverage"

class YarvCoverageTest < Minitest::Test
  C = RailsFormal::YarvCoverage
  P = RailsFormal::YarvSpecProject
  VALID = <<~SPEC
    RSpec::Matchers.define(:positive_int) { match { |n| n > 0 } }
    RSpec.describe("sign") { it("checks") { expect(1).to positive_int } }
  SPEC

  def fixture
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.binwrite(File.join(dir,"spec","a_spec.rb"),VALID)
      yield dir
    end
  end

  def test_mixed_project_does_not_promote_isolated_proof
    fixture do |dir|
      File.write(File.join(dir,"spec","b_spec.rb"),<<~SPEC)
        require_relative "helper"
        RSpec.describe("rest") { it("checks") { expect(status).not_to eq(400) } }
      SPEC
      File.write(File.join(dir,"spec","helper.rb"),"require_relative '../config/environment'\nrequire dynamic")
      File.write(File.join(dir,"spec","c_spec.rb"),"broken(")
      result = C.analyze(root:dir,dir:dir)
      assert_equal "unknown",result["status"]
      assert_equal 3,result["summary"]["entry_count"]
      assert_equal 1,result["summary"]["proved_entries"]
      assert_equal 2,result["summary"]["expect_call_count"]
      good,bad,syntax = result["entries"]
      assert_equal "isolated",good["scope"]
      assert_equal "proved",good["status"]
      assert File.file?(File.join(dir,good["directory"],"spec_yarv.lean"))
      assert_equal "unknown",bad["status"]
      assert_equal [1,2],bad["issues"].map { |item| item["line"] }
      assert_equal "../config/environment",bad["issues"].first["import"]
      assert_equal "invalid Ruby",syntax["issues"].first["reason"]
      assert_equal "not_to",result["expect_calls"]["spec/b_spec.rb"].first["polarity"]
      refute File.exist?(File.join(dir,"spec_yarv.lean"))
    end
  end

  def test_static_extraction_and_lean_coverage_are_distinct_per_occurrence
    fixture do |dir|
      pair = "expect(3).to eq(3); expect(3).to eq(3)"
      spec = "RSpec.describe('同じ') do\r\n  it { #{pair} }\r\nend\r\n"
      File.binwrite(File.join(dir,"spec","a_spec.rb"),spec)
      File.binwrite(File.join(dir,"spec","b_spec.rb"),spec.sub(pair,"#{pair}; expect([1,2]).to include(2)"))
      result = C.analyze(root:dir,dir:dir)
      assert_equal "unknown",result["status"]
      assert_equal({"isolated"=>2,"unknown"=>3},result.dig("summary","proof_scopes"))
      assert_equal({"extracted"=>5},result.dig("summary","extraction_statuses"))
      a,b = result["expect_calls"].values_at("spec/a_spec.rb","spec/b_spec.rb")
      assert_equal %w[case0 case1],a.map { |row| row["theorem"] }
      assert_equal 2,a.map { |row| row["start_offset"] }.uniq.size
      assert_equal 1,a.map { |row| row["site_sha256"] }.uniq.size
      a.each do |row|
        assert_equal "expect(3).to eq(3)",spec.byteslice(row["start_offset"]...row["end_offset"])
        assert_includes File.binread(File.join(dir,row["proof_file"])),"theorem #{row["theorem"]} "
      end
      assert b.none? { |row| row.key?("theorem") }
    end
  end

  def test_preload_and_unknown_options
    fixture do |dir|
      path = File.join(dir,".rspec")
      File.binwrite(path,"--require ./spec/rails_helper.rb\r\n")
      File.write(File.join(dir,"spec","rails_helper.rb"),"require 'rspec'")
      project = P.new(dir)
      assert_equal ["spec/rails_helper.rb"],project.manifest["imports"]["spec/a_spec.rb"]
      assert_equal Digest::SHA256.file(path).hexdigest,project.manifest["options_sha256"]
      result = C.analyze(root:dir,dir:dir)
      assert_equal "proved",result["status"]
      assert_equal({"joint"=>1},result.dig("summary","proof_scopes"))
      assert_equal "spec_yarv.lean",result["expect_calls"]["spec/a_spec.rb"].first["proof_file"]
      File.write(path,"--require missing")
      assert_raises(ArgumentError) { P.new(dir) }
      r = C.analyze(root:dir,dir:dir)
      assert_equal "unknown",r["status"]
      assert_equal ".rspec",r["entries"].first["issues"].first["file"]
    end
  end

  def test_skips_and_extractor_only_sites_are_not_proofs
    fixture do |dir|
      File.write(File.join(dir,"spec","a_spec.rb"),<<~SPEC)
        RSpec.describe("scope") do
          xit { expect(1).to eq(1) }
          it { obj.expect(2).to eq(2); expect(3).to }
        end
      SPEC
      result = C.analyze(root:dir,dir:dir)
      assert_equal({"unknown"=>3},result.dig("summary","proof_scopes"))
      assert_equal 1,result.fetch("extractor_only").size
      assert_equal "unknown",result.fetch("extractor_only").first["proof_scope"]
      skipped,incomplete = result["expect_calls"].fetch("spec/a_spec.rb")
      assert skipped["static_skipped"]
      assert_equal "unsupported_matcher",incomplete["extraction_status"]
    end
  end

  def test_unsupported_syntax_does_not_inherit_adjacent_matcher
    nodes = Prism.parse("expect(x); expect(y).to eq(1)").value.statements.body
    assert_equal [nil,"eq"],C.inventory(nodes).map { |row| row["matcher"] }
  end
end
