# frozen_string_literal: true
require "minitest/autorun"
require "tmpdir"
require "rspec/expectations"
require_relative "../lib/rails_formal/gen_app"
require_relative "../lib/rails_formal/gen_logical_runtime"
require_relative "../lib/rails_formal/gen04"

class GenLogicalTest < Minitest::Test
  include RSpec::Matchers
  ROOT = File.expand_path("fixtures/gen_extended/logical", __dir__)
  APP = RailsFormal::GenApp

  def parse(source)
    RailsFormal::GenLogical.decode(Prism.parse(source).value.statements.body.first)
  end

  def test_differential
    cases = {
      "(be > 3).and(be_between(1, 10).inclusive)" => (be > 3).and(be_between(1, 10).inclusive),
      "(be < 2).or(be >= 9)" => (be < 2).or(be >= 9),
      "(be > -1) & (be < 9)" => (be > -1) & (be < 9),
      "(be <= 2) | be_between(4, 6).exclusive" => (be <= 2) | be_between(4, 6).exclusive,
      "be_odd.and(be_negative.or(eq(7)))" => be_odd.and(be_negative.or(eq(7))),
      "be_even.or(be_positive.and(be_zero))" => be_even.or(be_positive.and(be_zero))
    }
    cases.each do |source, matcher|
      tree = parse(source)
      refute_nil tree, source
      assert_equal tree, RailsFormal::GenLogicalRuntime.decode(matcher)
      (-12..12).each do |y|
        assert_equal !!matcher.matches?(y), RailsFormal::Gen04.eval_node(tree, {"y"=>y}), "#{source} at #{y}"
      end
    end
    ["eq(1).or(custom)", "be_positive.and(eq(nil))", "eq(2)&.or(eq(3))",
     "be_even.or(eq(1), eq(2))", "eq(2).and(be_zero) {}", "be_even.or(obj.eq(2))"].each do |src|
      assert_nil parse(src), src
    end
  end

  def test_static_and_runtime_prove_identical_constraints
    scan = APP.analyze(ROOT, {}, nil)
    assert_equal 13, scan.dig("counts","assertions")
    rules = scan["groups"].to_h do |g|
      target = g["target"]
      body = case target
             when "Scale.call" then {"op"=>"mul","args"=>[{"op"=>"var","name"=>"x"},{"op"=>"const","value"=>2}]}
             when /audit/ then {"op"=>"const","value"=>1}
             else {"op"=>"const","value"=>true}
             end
      [target, {"pre"=>{"op"=>"const","value"=>true},"body"=>body}]
    end
    assert_equal 1, rules.keys.grep(/Booking/).size
    assert_equal 5, rules.keys.grep(/ordered_counts/).size
    rows = [false,true].map do |runtime|
      result = APP.analyze(ROOT, rules, nil, runtime: runtime)
      assert_equal "proved", result["status"], result["issues"].inspect
      assert_equal 13, result.dig("counts","proved_assertions")
      result["groups"].to_h { |g| [g["target"], g["expectations"].map { |e| e.slice("expected","predicate","input","positive") }] }
    end
    assert_equal rows.first, rows.last
  end

  def test_failed_effect_disjunction_and_message_order
    Dir.mktmpdir do |dir|
      FileUtils.cp_r(File.join(ROOT, "spec"), dir)
      Dir[File.join(ROOT, "*.rb")].each { |f| FileUtils.cp(f,dir) }
      FileUtils.rm(File.join(dir, "spec", "value_spec.rb"))
      path = File.join(dir, "effects.rb")
      File.binwrite(path, File.read(path).sub("count + n", "count + 5"))
      path = File.join(dir, "order.rb")
      File.binwrite(path, File.read(path).sub(/n.times \{ step \}\s+finish/, "finish; n.times { step }"))
      result = APP.analyze(dir, {}, nil, runtime: true)
      assert_empty result["groups"], result["issues"].inspect
      assert_equal 0, result.dig("counts","assertions")
      refute_empty result["issues"]
    end
  end

  def test_registered_dsl_and_negated_matchers
    Dir.mktmpdir do |dir|
      path = File.join(dir,"custom_spec.rb")
      source = <<~SPEC
        class Price
          def self.quote(n) = n
        end
        RSpec::Matchers.define_negated_matcher :other_than, :eq
        RSpec::Matchers.define :in_band do |lo, hi|
          match { |actual| actual.between?(lo,hi) }
        end
        RailsFormal::GenMatcherAdapter.register_predicate(:in_band) do |lo,hi|
          RailsFormal::GenLogical.relation("between_inclusive",lo,hi)
        end
        RSpec.describe Price do
          it { expect(Price.quote(3)).to in_band(1,4).and(other_than(2)) }
          it { expect(Price.quote(4)).to other_than(5) }
        end
      SPEC
      File.binwrite(path,source)
      rules = {"Price.quote"=>{"pre"=>{"op"=>"const","value"=>true},"body"=>{"op"=>"var","name"=>"x"}}}
      result = APP.analyze(dir,rules,nil,runtime:true)
      assert_equal "proved", result["status"], result["issues"].inspect
      assert_equal 2, result.dig("counts","proved_assertions")
      File.binwrite(path, source.sub("between_inclusive\",lo,hi", "between_inclusive\",8,9"))
      refute_equal "proved", APP.analyze(dir,rules,nil,runtime:true)["status"]
      File.binwrite(path, source.sub('RailsFormal::GenLogical.relation("between_inclusive",lo,hi)', '{"op"=>"invalid"}'))
      refute_equal "proved", APP.analyze(dir,rules,nil,runtime:true)["status"]
      File.binwrite(path, source.sub("register_predicate(:in_band)", "register_predicate(:unrelated)"))
      refute_equal "proved", APP.analyze(dir,rules,nil,runtime:true)["status"]
    end
  end
end
