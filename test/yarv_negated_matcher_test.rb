# frozen_string_literal: true
require "minitest/autorun"
require "tmpdir"
require "rspec/expectations"
require_relative "../lib/rails_formal/yarv_inference"

class YarvNegatedMatcherTest < Minitest::Test
  DECL = 'RSpec::Matchers.define :near_gap do |n|; match { |x| x > n }; match_when_negated { |value| value < n }; end'
  SPEC = <<~RUBY
    #{DECL}
    RSpec.describe "gap" do
      it "checks" do
        expect(3).to near_gap(2)
        expect(1).not_to near_gap(2)
        expect(-1).to_not near_gap(0)
      end
    end
  RUBY
  NEG = "near_gap#match_when_negated"
  LAWS = {"near_gap"=>"x > n",NEG=>"value < n"}.freeze
  B = RailsFormal::YarvSpecBridge

  def test_boundary_and_real_rspec
    mod = Module.new.extend(RSpec::Matchers::DSL)
    mod.module_eval(DECL.sub("RSpec::Matchers.define","define"))
    host = Object.new.extend(mod).extend(RSpec::Matchers)
    [-2**80,-1,0,1,2**80].repeated_permutation(2) do |n,x|
      assert_equal x > n,host.near_gap(n).matches?(x)
      assert_equal x < n,host.near_gap(n).does_not_match?(x)
    end
    [:not_to,:to_not].each do |polarity|
      assert_raises(RSpec::Expectations::ExpectationNotMetError) do
        host.expect(2).public_send(polarity,host.near_gap(2))
      end
    end
    Dir.mktmpdir do |dir|
      r = B.analyze(source:SPEC.sub("expect(1)","expect(2)"),dir:dir)
      assert_equal "unknown",r["status"]
      assert_equal "unknown",r.fetch("certificate")["status"]
    end
  end

  def test_joint_inference_separates_explicit_negative_examples
    prompts = Queue.new
    provider = Object.new
    provider.define_singleton_method(:invoke) do |prompt|
      prompts << prompt
      expr = prompt.include?("opt_lt") ? "x1 < x0" : "x1 > x0"
      [JSON.generate(type:"text",part:{text:JSON.generate(predicate:expr)}),
       JSON.generate(type:"step_finish",part:{reason:"stop"})].join("\n")
    end
    Dir.mktmpdir do |dir|
      r = RailsFormal::YarvInference.new(provider:provider).analyze(source:SPEC,dir:dir)
      assert_equal "proved",r["status"],r.inspect
      assert_equal [true,false,false],r["expectations"].map { |row| row["positive"] }
      assert_equal ["near_gap",NEG,NEG],r["expectations"].map { |row| row["predicate_key"] }
      assert_equal 2,prompts.size
      negative = [prompts.pop,prompts.pop].find { |prompt| prompt.include?("opt_lt") }
      assert_includes negative,"[[[2,1],true],[[0,-1],true]]"
      proof = File.read(File.join(dir,"spec_yarv.lean"))
      assert_includes proof,"Matcher0.Law /\\ Matcher1.Law"
      assert_includes proof,"generalizes verifiedLaws"
      assert_equal "unknown",B.analyze(source:SPEC,dir:dir,candidates:LAWS.except(NEG))["status"]
      wrong = B.analyze(source:SPEC,dir:dir,candidates:LAWS.merge(NEG=>"value <= n"))
      assert_equal "unknown",wrong.fetch("certificate")["status"]
    end
  end

  def test_rejects_duplicate_or_unmodeled_negative_definition
    ["match_when_negated { |x| x < n }; match_when_negated { |x| true }",
     "match_when_negated { |x| eval('x < n') }",
     "match_when_negated { |x,y| x < y }"].each do |replacement|
      bad = SPEC.sub("match_when_negated { |value| value < n }",replacement)
      assert_raises(ArgumentError) { B.prepare(bad) }
    end
  end
end
