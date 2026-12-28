# frozen_string_literal: true
require "minitest/autorun"
require "tmpdir"
require "open3"
require "fileutils"
require_relative "../lib/rails_formal/gen_spec_suite"

class GenSpecSuiteTest < Minitest::Test
  def test_discovers_nested_specs_and_preserves_same_basename_and_source_coordinates
    Dir.mktmpdir do |root|
      dir = File.join(root, "project")
      first = File.join(dir, "spec", "one", "shared_spec.rb")
      second = File.join(dir, "spec", "two", "shared_spec.rb")
      FileUtils.mkdir_p(File.dirname(first))
      FileUtils.mkdir_p(File.dirname(second))

      File.write(first, <<~'RUBY')
        $loaded_count = ($loaded_count || 0) + 1
        RSpec.describe "first" do
          before { raise unless $loaded_count == 2 }
          it("first example") { expect(11).to eq(11) }
        end
      RUBY
      File.write(second, <<~'RUBY')
        $loaded_count = ($loaded_count || 0) + 1
        RSpec.describe "second" do
          before { raise unless $loaded_count == 2 }
          it("other example") { expect(22).to eq(22) }
        end
      RUBY

      result = RailsFormal::GenSpecSuite.check(dir, root, seed: 42)

      assert_equal "proved", result["status"], result.inspect
      assert_equal 2, result["files"].length
      assert_equal %w[spec/one/shared_spec.rb spec/two/shared_spec.rb], result["files"].map { |f| f["relative_path"] }
      assert_equal [[11],[22]],result["files"].map { |f| f["inputs"] }
      assert_equal 1,result["files"].map { |f| f["sites"].first["location"] }.uniq.size
      assert_equal 2,result["files"].map { |f| f["file"] }.uniq.size
      result["files"].each do |f|
        assert_equal f["sha256"],Digest::SHA256.file(File.join(root,f["file"])).hexdigest
      end
    end
  end

  def test_reports_a_skipped_file
    Dir.mktmpdir do |root|
      dir = File.join(root, "project")
      FileUtils.mkdir_p(File.join(dir, "spec"))
      File.write(File.join(dir, "spec", "supported_spec.rb"), <<~'RUBY')
        RSpec.describe "supported" do
          it("works") { expect(7).to eq(7) }
        end
      RUBY
      File.write(File.join(dir, "spec", "skipped_spec.rb"), <<~'RUBY')
        RSpec.describe "skipped" do
          it("skipped", skip: true) { expect(2).to eq(2) }
        end
      RUBY

      result = RailsFormal::GenSpecSuite.check(dir, root, seed: 42)

      assert_equal "unknown", result["status"], result.inspect
      skipped = result["files"].find { |entry| entry["relative_path"] == "spec/skipped_spec.rb" }
      refute_nil skipped
      assert_equal "unknown", skipped["status"]
    end
  end

  def test_cli_exit_codes_and_persisted_report
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      path = File.join(root,"spec","check_spec.rb")
      tool = File.expand_path("../tools/gen_spec_suite.rb",__dir__)
      ["it { expect(2).to eq(2) }","it { expect(2).to eq(3) }"].each_with_index do |example,i|
        File.binwrite(path,"RSpec.describe('case') { #{example} }")
        dir = File.join(root,"out#{i}")
        out,err,status = Open3.capture3(RbConfig.ruby,tool,root,dir,"77")
        assert_equal i,status.exitstatus,err
        report = JSON.parse(File.binread(File.join(dir,"report.json")))
        assert_equal JSON.parse(out),report
        assert_equal %w[proved unknown][i],report["status"]
      end
    end
  end

  def test_empty_suite_is_unknown
    Dir.mktmpdir do |root|
      dir = File.join(root, "project")
      FileUtils.mkdir_p(dir)

      result = RailsFormal::GenSpecSuite.check(dir, root, seed: 42)

      assert_equal "unknown", result["status"], result.inspect
      assert_empty result["files"]
    end
  end
end
