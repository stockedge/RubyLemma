require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_app"

class GenProjectionAdapterTest < Minitest::Test
  def test_predicate_projections_are_distinct_and_unknown_is_retained
    Dir.mktmpdir do |dir|
      File.binwrite(File.join(dir,"collection_spec.rb"), <<~SPEC)
        class Query
          def self.list(n) = (1..n).to_a
        end
        class Cardinality
          attr_reader :expected
          def initialize(n) = @expected = n
          def matches?(value) = value.size == expected
        end
        if defined?(RailsFormal::GenMatcherAdapter)
          RailsFormal::GenMatcherAdapter.register(Cardinality, name: "size",
            expected: ->(matcher) { matcher.expected }, project: ->(list) { list.size })
        end
        RSpec.describe Query do
          it { expect(Query.list(2)).to Cardinality.new(2) }
          it { expect(Query.list(3)).to include(2) }
          it { expect(Query.list(0)).not_to include(2) }
          it { expect(Query.list(0)).to be_empty }
          it { expect(Query.list(2)).to satisfy { |a| a.sum == 3 } }
        end
      SPEC
      app = RailsFormal::GenApp
      scan = app.analyze(dir, {}, nil, runtime: true)
      assert_equal 5, scan.dig("runtime","passed")
      assert_equal 3, scan["groups"].size, scan["issues"].inspect
      rules = scan["groups"].to_h do |g|
        x = {"op"=>"var","name"=>"x"}
        k = ->(n) { {"op"=>"const","value"=>n} }
        body = if g["output"] == "Int"
                 x
               elsif g["source_ids"].size == 2
                 {"op"=>"le","args"=>[k.call(2),x]}
               else
                 {"op"=>"eq","args"=>[x,k.call(0)]}
               end
        [g["id"],{"pre"=>k.call(true),"body"=>body}]
      end
      result = app.analyze(dir, rules, nil, runtime: true)
      assert_equal "partial", result["status"]
      assert_equal 4, result.dig("counts","proved_assertions")
      assert result["issues"].any? { |i| i["reason"].include?("matcher") }
    end
  end
  def test_literal_equality_projection_keeps_non_numeric_results_separate
    Dir.mktmpdir do |dir|
      File.binwrite(File.join(dir,"label_spec.rb"), <<~SPEC)
        class Label
          def self.fetch(n) = n == 0 ? nil : "ready"
        end
        RSpec.describe Label do
          it { expect(Label.fetch(0)).to eq(nil) }
          it { expect(Label.fetch(3)).to eq("ready") }
          it { expect(Label.fetch(0)).not_to eq("ready") }
          it { expect(Label.fetch(3)).not_to eq("missing") }
        end
      SPEC
      scan = RailsFormal::GenApp.analyze(dir, {}, nil, runtime: true)
      assert_equal 4, scan.dig("counts","assertions"), scan["issues"].inspect
      assert_equal [1,1,2], scan["groups"].map { |g| g["source_ids"].length }.sort
      assert scan["groups"].all? { |g| g["output"] == "Bool" }
    end
  end
end
