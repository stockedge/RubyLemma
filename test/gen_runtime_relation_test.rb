# frozen_string_literal: true

require "minitest/autorun"
require "rspec/expectations"
require_relative "../lib/rails_formal/gen_runtime_relation"

class GenRuntimeRelationTest < Minitest::Test
  include RSpec::Matchers

  def decode(matcher)
    RailsFormal::GenRuntimeRelation.decode(matcher)
  end

  def test_decodes_supported_real_rspec_matchers
    {
      (be > 2) => {"relation" => "gt", "expected" => 2},
      (be >= 3) => {"relation" => "ge", "expected" => 3},
      (be < -4) => {"relation" => "lt", "expected" => -4},
      (be <= -5) => {"relation" => "le", "expected" => -5},
      be_between(-2, 4) => {"relation" => "between_inclusive", "expected" => -2, "upper" => 4},
      be_between(-2, 4).inclusive => {"relation" => "between_inclusive", "expected" => -2, "upper" => 4},
      be_between(-2, 4).exclusive => {"relation" => "between_exclusive", "expected" => -2, "upper" => 4},
      be_positive => {"relation" => "gt", "expected" => 0},
      be_negative => {"relation" => "lt", "expected" => 0},
      be_zero => {"relation" => "eq", "expected" => 0}
    }.each do |matcher, expected|
      result = decode(matcher)
      assert_equal expected, result, matcher.inspect
      assert result.keys.all? { |key| key.is_a?(String) }
      refute result.key?("upper") unless expected["relation"].start_with?("between_")
    end
  end

  def test_rejects_unsupported_matchers_and_non_integers
    [
      nil, Object.new, eq(2), be(true), (be == 2), (be === 2), be_odd, be_even,
      be_between("1", "3"), (be > 2.0), (be >= "3"), (be < true), (be <= nil),
      be_between(1, 3.0), be_between(1.0, 3), be_positive(1), be_zero { true }
    ].each do |matcher|
      assert_nil decode(matcher), matcher.inspect
    end
  end

  def test_rejects_unknown_subclasses_and_malformed_matchers
    subtypes = [
      Class.new(RSpec::Matchers::BuiltIn::BeComparedTo) { def initialize; super(2, :>); end }.new,
      Class.new(RSpec::Matchers::BuiltIn::BeBetween) { def initialize; super(1, 3); end }.new,
      Class.new(RSpec::Matchers::BuiltIn::BePredicate) { def initialize; super(:be_positive); end }.new
    ]
    malformed = [
      RSpec::Matchers::BuiltIn::BeComparedTo.allocate,
      RSpec::Matchers::BuiltIn::BeBetween.allocate,
      RSpec::Matchers::BuiltIn::BePredicate.allocate,
      (be > 2).tap { |m| m.instance_variable_set(:@operator, :==) },
      be_between(1, 3).tap { |m| m.instance_variable_set(:@mode, :unknown) },
      be_between(1, 3).tap { |m| m.instance_variable_set(:@max, "3") }
    ]
    (subtypes + malformed).each do |matcher|
      assert_nil decode(matcher), matcher.inspect
    end
  end
end
