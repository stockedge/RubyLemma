require "minitest/autorun"
require "tmpdir"
require "stringio"
require_relative "../lib/rails_formal/gen_app"

class GenAppTest < Minitest::Test
  def run_app(dir, candidates)
    path = File.join(dir, "proposals.json")
    File.binwrite(path, JSON.generate(candidates))
    io = StringIO.new
    code = RailsFormal::GenApp.run(["--app", dir, "--candidates", path, "--json"], out: io)
    [code, JSON.parse(io.string)]
  end

  def test_cross_file_grouping_and_partial_coverage
    Dir.mktmpdir do |dir|
      pre = {op: "const", value: true}
      x = {op: "var", name: "x"}
      rules = {"Rate.apply" => {pre: pre, body: x},
               "Gate.allowed?" => {pre: pre, body: {op: "not", args: [x]}}}
      [4, 700].each do |n|
        File.binwrite(File.join(dir, "rate_#{n}_spec.rb"),
          "RSpec.describe Rate do; it { expect(Rate.apply(#{n})).to eq(#{n}) }; end")
      end
      File.binwrite(File.join(dir, "gate_spec.rb"),
        "RSpec.describe Gate do; it { expect(Gate.allowed?(false)).to eq(true) }; end")
      code, result = run_app(dir, rules)
      assert_equal 0, code, result["issues"].inspect
      assert_equal 2, result["groups"].size
      assert_equal [1, 2], result["groups"].map { |g| g.fetch("source_ids").size }.sort
      assert_equal 3, result.dig("counts", "proved_assertions")
      File.binwrite(File.join(dir, "db_spec.rb"),
        "RSpec.describe Ledger do; it { expect { post! }.to change(Ledger, :count) }; end")
      code, result = run_app(dir, rules)
      assert_equal 1, code
      assert_equal "partial", result["status"]
      refute_empty result["issues"]
    end
  end

  def test_rewritten_tuple_keeps_original_locations_and_uncovered_examples
    Dir.mktmpdir do |dir|
      source = <<~SPEC
        RSpec.describe Pair do
          let(:a) { 7 }
          subject { described_class.sum(a, 2) }
          it { is_expected.to eq(9) }
          it { pending }
        end
      SPEC
      File.binwrite(File.join(dir, "pair_spec.rb"), source)
      args = %w[x0 x1].map { |name| {op: "var", name: name} }
      code, result = run_app(dir, {"Pair.sum" => {pre: {op: "const", value: true}, body: {op: "add", args: args}}})
      assert_equal 1, code
      assert_equal "partial", result["status"]
      assert_equal 1, result.dig("counts", "proved_assertions")
      row = result.dig("groups", 0, "expectations", 0)
      assert_equal [7, 2], row["input"]
      assert_equal 4, row["original_line"]
      assert_equal Digest::SHA256.hexdigest(source), row["source_sha256"]
      assert result["issues"].any? { |i| i["line"] == 5 && i["reason"] == "uncovered example" }
    end
  end

  def test_mixed_should_and_expect_in_one_example_refutes_identity
    Dir.mktmpdir do |dir|
      File.binwrite(File.join(dir, "mixed_spec.rb"),
        "RSpec.describe X do; it { X.f(1).should eq(2); expect(X.f(2)).to eq(2) }; end")
      rules = {"X.f" => {pre: {op: "const", value: true}, body: {op: "var", name: "x"}}}
      code, result = run_app(dir, rules)
      assert_equal 1, code
      assert_equal "refuted", result.dig("groups", 0, "status")
      assert_equal 2, result.dig("groups", 0, "expectations").length
      assert_equal "expectation_value_mismatch", result.dig("groups", 0, "reason")
    end
  end
end
