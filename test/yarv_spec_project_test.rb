require "minitest/autorun"
require "tmpdir"
require "fileutils"
require_relative "../lib/rails_formal/yarv_spec_bridge"

class YarvSpecProjectTest < Minitest::Test
  Project = RailsFormal::YarvSpecProject
  def write(path,content)
    full = File.join(@root,"spec",path)
    FileUtils.mkdir_p(File.dirname(full))
    File.binwrite(full,content)
  end

  def fixture
    Dir.mktmpdir do |root|
      @root = root
      write("spec_helper.rb","require_relative 'support/rules'\n")
      write("support/rules.rb",<<~SPEC.gsub("\n","\r\n"))
        RSpec::Matchers.define(:above) { |n| match { |x| x > n } }
        RSpec::Matchers.define(:below) { |n| match { |x| x < n } }
      SPEC
      write("models/a_spec.rb",<<~SPEC)
        require "spec_helper"
        RSpec.describe("a") { it("above") { expect(4).to above(2) } }
      SPEC
      write("models/b_spec.rb",<<~SPEC)
        require_relative "../support/rules.rb"
        RSpec.describe("b") { it("below") { expect(1).to below(3) } }
      SPEC
      write("support/unused.rb","raise 'must not execute'")
      yield
    end
  end

  def analyze
    RailsFormal::YarvSpecBridge.analyze(source:Project.new(@root),dir:@root)
  end

  def test_closed_block_and_matcher_share_the_project_snapshot
    fixture do
      original = 'RSpec.describe("e") { it("fault") { expect { 5 / 0 }.to raise_error(ZeroDivisionError) } }'
      write("errors_spec.rb",original)
      snapshot = Project.new(@root)
      write("errors_spec.rb",original.sub("5 / 0","5 / 1"))
      laws = {"above"=>"x > n","below"=>"x < n"}
      result = RailsFormal::YarvSpecBridge.analyze(source:snapshot,dir:@root,candidates:laws)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      assert_equal "spec/errors_spec.rb",result["expectations"].find { |r| r["direct_expression"] }.fetch("file")
      changed = RailsFormal::YarvSpecBridge.analyze(source:Project.new(@root),dir:@root,candidates:laws)
      assert_equal "unknown",changed["status"]
    end
  end

  def test_transitive_imports_and_raw_byte_binding
    fixture do
      r = analyze
      assert_equal "proved",r["status"],r.inspect
      assert_equal %w[spec/models/a_spec.rb spec/models/b_spec.rb],r["expectations"].map { |row| row["file"] }
      assert_equal [2,2],r["expectations"].map { |row| row["line"] }
      assert_equal ["spec/support/unused.rb"],r.dig("project","unreferenced")
      path = "spec/support/rules.rb"
      assert_equal path,r.dig("definitions","below","file")
      content = File.binread(File.join(@root,path))
      assert_equal Digest::SHA256.hexdigest(content),r.dig("project","sha256",path)
      write("support/rules.rb",content.gsub("\r\n","\n"))
      refute_equal r["source_sha256"],Project.new(@root).digest
      write("support/rules.rb",content.sub("x > n","x < n"))
      assert_equal "unknown",analyze["status"]
    end
  end

  def test_unreachable_duplicate_and_unsupported
    fixture do
      write("spec_helper.rb","")
      assert_equal "unknown",analyze["status"]
      write("spec_helper.rb","RSpec::Matchers.define(:above) { |n| match { |x| x < n } }")
      assert_equal "unknown",analyze["status"]
      write("spec_helper.rb","require_relative 'support/rules'")
      write("models/extra_spec.rb","raise 'unsupported'")
      assert_equal "unknown",analyze["status"]
    end
  end

  def test_missing_dynamic_and_escaping_imports
    fixture do
      ["require_relative '../outside'", "require_relative path", "require 'missing'",
       "require_relative '/absolute'", "require './support/rules'"].each do |code|
        write("spec_helper.rb",code)
        assert_raises(ArgumentError) { Project.new(@root) }
      end
    end
  end
end
