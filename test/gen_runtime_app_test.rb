require "minitest/autorun"
require "tmpdir"
require "stringio"
require_relative "../lib/rails_formal/gen_app"

class GenRuntimeAppTest < Minitest::Test
  def check_app(extra = "")
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir, "spec"))
      path = File.join(dir, "spec", "dynamic_spec.rb")
      File.binwrite(path, <<~SPEC)
        class DynamicRule
          def self.bump(n) = n + 1
        end
        RSpec.describe DynamicRule do
          [2, 5, 13].each do |n|
            let_name = n
            it("adds one") { expect(DynamicRule.bump(let_name)).to eq(n + 1) }
          end
          #{extra}
        end
      SPEC
      rule = {pre: {op: "const", value: true}, body: {op: "add", args: [{op: "var", name: "x"}, {op: "const", value: 1}]}}
      file = File.join(dir, "rules.json")
      File.binwrite(file, JSON.generate("DynamicRule.bump" => rule))
      output = StringIO.new
      code = RailsFormal::GenApp.run(["--app", dir, "--runtime", "--candidates", file, "--json"], out: output)
      result = JSON.parse(output.string)
      yield code, result
    end
  end

  def test_runtime_examples
    check_app do |code, r|
      assert_equal 0, code, r.slice("reason","issues").inspect
      assert_equal "runtime_observations_only", r["scope"]
      assert_equal 3, r.dig("counts","proved_assertions")
      assert_equal [3,6,14], r.dig("groups",0,"expectations").map { |e| e["expected"] }.sort
      assert_equal "unknown", r["implementation_equivalence"]
    end
  end

  def test_failure_and_pending_are_not_proved
    check_app('it { expect(DynamicRule.bump(3)).to eq(500) }; xit { fail }') do |code,r|
      assert_equal 1, code
      assert_equal "partial", r["status"]
      assert_equal 3, r.dig("counts","proved_assertions")
      assert_equal 1, r.dig("runtime","failed")
      assert_equal 1, r.dig("runtime","pending")
    end
  end
  def test_shared_example_binds_the_assertion_definition
    Dir.mktmpdir do |dir|
      shared = File.join(dir, "support.rb")
      File.binwrite(shared, <<~SPEC)
        RSpec.shared_examples "a rule" do
          it { expect(Increment.apply(seed)).to eq(11) }
        end
      SPEC
      File.binwrite(File.join(dir,"increment_spec.rb"), <<~SPEC)
        require_relative "support"
        class Increment
          def self.apply(n) = n + 1
        end
        RSpec.describe Increment do
          let(:seed) { 10 }
          include_examples "a rule"
        end
      SPEC
      r = RailsFormal::GenApp.analyze(dir, {}, nil, runtime: true)
      row = r.dig("groups", 0, "expectations", 0)
      refute_nil row, r["issues"].inspect
      assert_equal "support.rb", row["path"]
      assert_equal Digest::SHA256.file(shared).hexdigest, row["source_sha256"]
      assert_equal 2, row["line"]
    end
  end
end
