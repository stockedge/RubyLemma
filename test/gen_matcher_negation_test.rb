require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_app"

class GenMatcherNegationTest < Minitest::Test
  SOURCE = <<~'RUBY'
    class Gauge
      def self.measure(x)
        x + 1
      end
    end
    RSpec::Matchers.define :in_window do |limit|
      match { _1 > limit }
      match_when_negated do |x|
        delta = x - limit
        delta == 1
      end
    end
    RSpec::Matchers.define_negated_matcher :outside_window, :in_window
    RSpec.describe Gauge do
      it { expect(Gauge.measure(3)).to in_window(2) }
      it { expect(Gauge.measure(2)).not_to in_window(2) }
      it { expect(Gauge.measure(4)).to_not in_window(4) }
      it { expect(Gauge.measure(5)).to outside_window(5) }
      it { expect(Gauge.measure(6)).not_to outside_window(2) }
    end
  RUBY

  def analyze(source)
    Dir.mktmpdir do |dir|
      File.write(File.join(dir,"window_spec.rb"),source)
      rule = {"pre"=>{"op"=>"const","value"=>true},"body"=>{"op"=>"add","args"=>[
        {"op"=>"var","name"=>"x"},{"op"=>"const","value"=>1}]}}
      RailsFormal::GenApp.analyze(dir,{"Gauge.measure"=>rule},nil,runtime:true,semantics:true)
    end
  end

  HELPERS = SOURCE.sub("match { _1 > limit }", <<~'DSL')
    def distance(limit, x)
      diff = limit - x
      diff
    end
    def above(value, bound)
      distance(value, bound) > 0
    end
    match { above(_1, limit) }
  DSL

  def test_matcher_helper_scope
    report = analyze(HELPERS.sub("delta = x - limit", "delta = distance(x, limit)"))
    assert_equal 5, report.dig("counts","proved_assertions")
    assert_equal "proved", report.dig("joint","status")
    assert_equal "unknown", report["implementation_equivalence"]
  end

  def test_rejects_helper_drift_recursion_and_open_calls
    require "rspec/expectations"
    require_relative "../lib/rails_formal/gen_auto_matcher"
    Dir.mktmpdir do |dir|
      path = File.join(dir,"helper.rb")
      src = HELPERS[HELPERS.index("RSpec::Matchers.define")...HELPERS.index("RSpec::Matchers.define_negated")].sub(":in_window",":helper_scope")
      File.write(path,src)
      load path
      matcher = Object.new.extend(RSpec::Matchers).helper_scope(3)
      assert matcher.matches?(4)
      refute_nil RailsFormal::GenAutoMatcher.predicate(matcher)
      File.write(path,src.sub("limit - x","limit + x"))
      assert_nil RailsFormal::GenAutoMatcher.predicate(matcher)
      File.write(path,src)
      matcher.define_singleton_method(:distance) { |a,b| a + b }
      assert_nil RailsFormal::GenAutoMatcher.predicate(matcher)
      ["distance(limit,x)", "above(limit,x)", "rand", "@state", "yield"].each do |expr|
        File.write(path,src.sub("limit - x",expr))
        load path
        assert_nil RailsFormal::GenAutoMatcher.predicate(Object.new.extend(RSpec::Matchers).helper_scope(3)), expr
      end
    end
  end

  def test_ordered_case_with_captured_range
    source = SOURCE.sub("_1 > limit", "case _1; when ..limit then false; else true end")
                   .sub("delta == 1", "case delta; when 1, -1 then true; when -2..2 then false; else false end")
    report = analyze(source)
    assert_equal 5, report.dig("counts","proved_assertions")
    assert_equal "proved", report.dig("joint","status")
    assert_equal "unknown", report["implementation_equivalence"]
  end

  def test_conditional_matcher_bodies
    source = SOURCE.sub("_1 > limit", "_1 < 0 ? _1 < limit : _1 > limit")
                   .sub("delta == 1", "if delta < 0 then delta == -1 elsif delta.zero? then false else delta == 1 end")
                   .sub("RSpec.describe Gauge do", <<~'SPEC')
                     RSpec.describe Gauge do
                       it { expect(Gauge.measure(-4)).to in_window(-2) }
                       it { expect(Gauge.measure(0)).not_to in_window(2) }
                   SPEC
    report = analyze(source)
    assert_equal 7, report.dig("counts","proved_assertions")
    assert_equal "proved", report.dig("joint","status")
    assert_equal "unknown", report["implementation_equivalence"]
  end

  def test_non_complementary_negative_and_alias
    report = analyze(SOURCE)
    assert_equal "proved",report["status"],report["issues"].inspect
    assert_equal 5,report.dig("counts","proved_assertions")
    assert_equal "proved",report.dig("joint","status")
    assert_equal "unknown",report["implementation_equivalence"]
    rows = report["groups"].first.fetch("expectations").to_h { |e| [e["input"].first,e] }
    assert_equal [true,false,false,true,false],rows.values_at(3,2,4,5,6).map { |e| e["positive"] }
    assert_equal "eq",rows[2].dig("predicate","args",0,"op")
    assert_equal "lt",rows[6].dig("predicate","args",0,"op")
    # Using the positive body for not_to must invalidate the generalization.
    rows[2]["predicate"] = rows[3]["predicate"]
    group = report["groups"].first
    fresh = RailsFormal::GenApp.prove(rows.values.map { |r| r.except("implementation") },group["candidate"],nil)
    refute_equal "proved",fresh["status"]
  end

  def test_unsupported_negative_never_falls_back_to_positive
    report = analyze(SOURCE.sub("delta == 1","delta.to_s == '1'"))
    refute_equal "proved",report["status"]
    assert_equal 2,report.dig("counts","proved_assertions"),report["issues"].inspect
  end
  def test_replaced_negative_source_at_same_location
    require "rspec/expectations"
    require_relative "../lib/rails_formal/gen_auto_matcher"
    Dir.mktmpdir do |dir|
      path = File.join(dir,"drift.rb")
      src = "RSpec::Matchers.define(:drift_window) { |n| match { _1 > n }; match_when_negated { _1 == n } }"
      File.write(path,src)
      load path
      matcher = Object.new.extend(RSpec::Matchers).drift_window(4)
      assert matcher.does_not_match?(4)
      refute_nil RailsFormal::GenAutoMatcher.predicate(matcher,negative:true)
      File.write(path,src.sub("==","!="))
      assert_nil RailsFormal::GenAutoMatcher.predicate(matcher,negative:true)
      refute_nil RailsFormal::GenAutoMatcher.predicate(matcher)
    end
  end
end
