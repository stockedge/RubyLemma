# frozen_string_literal: true

require "minitest/autorun"
require "rspec/expectations"
require_relative "../lib/rails_formal/gen_observables"

class GenObservablesTest < Minitest::Test
  module RealRSpec
    extend RSpec::Matchers

    def self.passes?(actual, matcher, positive)
      if positive
        expect(actual).to matcher
      else
        expect(actual).not_to matcher
      end
      true
    rescue RSpec::Expectations::ExpectationNotMetError
      false
    end
  end

  def context
    @context ||= Object.new.extend(RSpec::Matchers)
  end

  def project(matcher, actual)
    RailsFormal::GenObservables.project(matcher, actual)
  end

  def test_predicate_projections_preserve_positive_and_negative_rspec_truth
    m = context
    cases = [
      [m.be_nil, nil, true], [m.be_nil, false, false], [m.be_nil, 0, false],
      [m.be_truthy, 0, true], [m.be_truthy, "", true], [m.be_truthy, nil, false],
      [m.be_truthy, false, false],
      [m.be_falsey, nil, true], [m.be_falsey, false, true], [m.be_falsey, 0, false],
      [m.be(true), true, true], [m.be(true), 1, false], [m.be(true), nil, false],
      [m.be(false), false, true], [m.be(false), nil, false], [m.be(false), 0, false],
      [m.be_empty, [], true], [m.be_empty, [1], false], [m.be_empty, {}, true],
      [m.be_empty, {a: 1}, false], [m.be_empty, "", true], [m.be_empty, "x", false],
      [m.include(2), [1, 2], true], [m.include(2), [1], false],
      [m.include("x"), "axb", true], [m.include("x"), "abc", false],
      [m.include(:a), {a: 1}, true], [m.include("a"), {a: 1}, false],
      [m.include("a"), {"a" => 1}, true], [m.include(:a), {"a" => 1}, false],
      [m.include(true), [false], false], [m.include(nil), [nil], true],
      [m.include(false), [nil], false],
      [m.contain_exactly(1, "x"), ["x", 1], true],
      [m.contain_exactly(1, "x"), [1], false],
      [m.contain_exactly(1, 1), [1, 1], true],
      [m.contain_exactly(1, 1), [1, 2], false],
      [m.contain_exactly(1), [1, 1], false],
      [m.match_array([1, 2]), [2, 1], true],
      [m.match_array([1, 2]), [1], false],
      [m.match_array([]), [], true], [m.match_array([]), {}, true],
      [m.start_with("ab"), "abc", true], [m.start_with("ab"), "zab", false],
      [m.end_with("bc"), "abc", true], [m.end_with("bc"), "bcz", false]
    ]
    cases.each do |matcher, actual, expected_truth|
      result = project(matcher, actual)
      assert_kind_of Hash, result, "#{matcher.inspect} #{actual.inspect}"
      assert_equal %w[actual expected suffix], result.keys.sort
      assert result.keys.all? { |key| key.is_a?(String) }
      assert_equal true, result["expected"]
      assert_kind_of String, result["suffix"]
      assert result["suffix"].start_with?("#")
      assert_equal expected_truth, result["actual"], "#{matcher.inspect} #{actual.inspect}"
      assert_equal expected_truth, RealRSpec.passes?(actual, matcher, true),
                   "positive RSpec mismatch: #{matcher.inspect} #{actual.inspect}"
      assert_equal !expected_truth, RealRSpec.passes?(actual, matcher, false),
                   "negative RSpec mismatch: #{matcher.inspect} #{actual.inspect}"
    end
  end

  def test_missing_empty_predicate_fails_in_both_polarities
    matcher = context.be_empty
    refute RealRSpec.passes?(nil, matcher, true)
    refute RealRSpec.passes?(nil, matcher, false)
    assert_nil project(matcher, nil)
  end

  def test_eql_projects_literal_expected_never_the_observed_value
    m = context
    [[m.eql(3), 3, 3], [m.eql(3), -3, 3], [m.eql(true), true, true],
     [m.eql(false), false, false], [m.eql(true), false, true]].each do |matcher, actual, expected|
      result = project(matcher, actual)
      assert_equal actual, result["actual"]
      assert_equal expected, result["expected"]
      positive = result["actual"].eql?(result["expected"])
      assert_equal positive, RealRSpec.passes?(actual, matcher, true)
      assert_equal !positive, RealRSpec.passes?(actual, matcher, false)
      assert_equal "#eql(#{expected})", result["suffix"]
    end
    mismatch = project(m.eql(3), 8)
    assert_equal 8, mismatch["actual"]
    assert_equal 3, mismatch["expected"]
    assert_equal "#eql(3)", mismatch["suffix"]
    assert_equal "#eql(3)", project(m.eql(3), 99)["suffix"]
  end

  def test_suffixes_are_stable_and_collision_free
    m = context
    assert_equal "#nil?", project(m.be_nil, nil)["suffix"]
    assert_equal "#nil?", project(m.be_nil, 1)["suffix"]
    assert_equal "#empty?", project(m.be_empty, [])["suffix"]
    assert_equal project(m.be_truthy, 1)["suffix"], project(m.be_truthy, nil)["suffix"]

    matchers = [
      m.include(1), m.include("1"), m.include(:a), m.include("a"),
      m.include(true), m.include("true"), m.include(false), m.include("false"),
      m.include(nil), m.include("nil"), m.include("a,b"), m.include("a)b"),
      m.include("JSON"), m.include(:JSON)
    ]
    suffixes = matchers.map { |matcher| project(matcher, [])["suffix"] }
    assert_equal suffixes.length, suffixes.uniq.length
    assert suffixes.all? { |suffix| suffix.start_with?("#include(") }
    assert_equal '#include("JSON")', project(m.include("JSON"), ["JSON"])["suffix"]
    assert_equal project(m.contain_exactly(1, "x"), [1, "x"])["suffix"],
                 project(m.match_array([1, "x"]), ["x", 1])["suffix"]
    refute_equal project(m.contain_exactly(1, "1"), [])["suffix"],
                 project(m.contain_exactly("1", 1), [])["suffix"]
    refute_equal project(m.be(true), true)["suffix"], project(m.be(false), false)["suffix"]
    refute_equal project(m.start_with("a"), "a")["suffix"], project(m.end_with("a"), "a")["suffix"]
  end

  def test_unsupported_matchers_parameters_and_subclasses_return_nil
    m = context
    unsupported = [
      m.eq(3), m.satisfy { |x| x }, m.be_odd, m.be, m.be(1), m.be(nil),
      m.include(1, 2), m.include(m.be_nil), m.include([1]), m.include({a: 1}),
      m.include(1.0), m.include(1).once,
      m.contain_exactly(m.be_nil), m.contain_exactly([1]),
      m.match_array([1, [2]]), m.match_array([1.0]),
      m.start_with("a", "b"), m.start_with(1), m.start_with(:a),
      m.end_with(1), m.eql("3"), m.eql(:a), m.eql(1.0),
      m.be_empty(1), m.be_empty { true }, nil, Object.new
    ]
    unsupported.each { |matcher| assert_nil project(matcher, []), matcher.inspect }

    assert_nil project(m.eql(3), "3")
    assert_nil project(m.start_with("a"), ["abc"])
    assert_nil project(m.end_with("a"), 123)
    assert_nil project(m.include(1), nil)
    assert_nil project(m.include(1), "123")
    assert_nil project(m.contain_exactly(3), 3)
    assert_nil project(m.include(1), Object.new)
    assert_nil project(m.include(1), [Object.new])
    assert_nil project(m.contain_exactly(1), [Object.new])
    assert_nil project(Class.new(RSpec::Matchers::BuiltIn::BeNil).new, nil)

    [
      RSpec::Matchers::BuiltIn::Eql.allocate,
      RSpec::Matchers::BuiltIn::Include.allocate,
      RSpec::Matchers::BuiltIn::BePredicate.allocate,
      RSpec::Matchers::BuiltIn::Equal.allocate,
      RSpec::Matchers::BuiltIn::ContainExactly.allocate,
      RSpec::Matchers::BuiltIn::StartWith.allocate,
      RSpec::Matchers::BuiltIn::EndWith.allocate
    ].each { |matcher| assert_nil project(matcher, []), matcher.class.name }
  end

  def test_does_not_call_matches_or_user_overridable_methods
    m = context
    hostile_matcher = Class.new(RSpec::Matchers::BuiltIn::BeNil) do
      def matches?(_actual) = raise("matches? must not be called")
    end.new
    assert_nil project(hostile_matcher, nil)

    actual = Object.new
    def actual.nil? = raise("nil? must not be called")
    def actual.empty? = raise("empty? must not be called")
    def actual.include?(_) = raise("include? must not be called")
    assert_nil project(m.be_nil, actual)
    assert_nil project(m.be_empty, actual)
    assert_nil project(m.include(1), actual)

    text = String.new("abc")
    def text.start_with?(*) = raise("start_with? must not be called")
    assert_equal true, project(m.start_with("a"), text)["actual"]
  end
end
