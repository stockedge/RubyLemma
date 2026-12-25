require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenEvalSiteTest < Minitest::Test
  def test_same_line_identical_source_in_reverse_order
    src = <<~'RUBY'
      def install(flag)
        flag ? eval("def selected(x) = x + 3") : eval("def selected(x) = x + 3")
      end
      RSpec.describe "location" do
        it { install(false); install(true); install(false); expect(selected(4)).to eq(7) }
      end
    RUBY
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","site_spec.rb"),src)
      out = File.join(dir,"out")
      capture_io { assert_equal 1,RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      doc = JSON.parse(File.binread(File.join(out,"audit.json")))
      rows = doc["runtime"]["events"].select { |e| e["caller"] }
      positions = src.lines[1].enum_for(:scan,/eval/).map { Regexp.last_match.begin(0) }
      assert_equal positions.values_at(1,0,1),rows.map { |e| e.dig("candidate_binding","column") }
      assert_equal [2,1,2],rows.map { |e| e.dig("candidate_binding","candidate_unit") }
      assert_equal ["observed"]*3,rows.map { |e| e.dig("candidate_binding","status") }
      assert_equal ["node_id"]*3,rows.map { |e| e.dig("candidate_binding","attribution") }
      assert_equal 2,rows.map { |e| e.dig("caller","node_id") }.uniq.size
    end
  end
  def test_two_literal_sites_on_one_line
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      src = 'RSpec.describe("sites") { it { eval("def a(x) = x"); eval("def b(x) = x"); expect(b(3)).to eq(3) } }'
      File.write(File.join(dir,"spec","same_spec.rb"),src)
      out = File.join(dir,"out")
      capture_io { assert_equal 0,RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      report = JSON.parse(File.binread(File.join(out,"audit.json")))
      assert_equal 2,report.dig("runtime","eval_bindings","observed")
      assert_equal [[1],[2]],report["units"].first["dynamic"].map { |d| d["observed_candidates"] }
    end
  end
  def test_legacy_parser_does_not_supply_prism_ids
    return unless RUBY_ENGINE == "ruby" && RUBY_VERSION.start_with?("3.4.")
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      src = 'RSpec.describe("sites") { it { eval("1"); eval("1") } }'
      File.write(File.join(dir,"spec","legacy_spec.rb"),src)
      out = File.join(dir,"out")
      cli = File.expand_path("../tools/spec_workflow.rb",__dir__)
      system({"RUBYOPT"=>"--parser=parse.y"},RbConfig.ruby,cli,"audit-rspec",
             "--app",dir,"--runtime","--out",out,out: File::NULL)
      assert_equal 1,$?.exitstatus
      report = JSON.parse(File.binread(File.join(out,"audit.json")))
      assert_equal({"ambiguous_site"=>2},report.dig("runtime","eval_bindings"))
    end
  end
end
