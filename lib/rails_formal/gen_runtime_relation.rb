# frozen_string_literal: true

require "rspec/expectations"

module RailsFormal
  # GEN-01.W1 (issue #290): decode only exact built-in RSpec integer relation
  # matchers from their fields, without executing them or parsing descriptions.
  module GenRuntimeRelation
    COMPARISONS = { :> => "gt", :>= => "ge", :< => "lt", :<= => "le" }.freeze
    PREDICATES = {
      be_positive: ["gt", 0],
      be_negative: ["lt", 0],
      be_zero: ["eq", 0]
    }.freeze

    module_function

    def decode(matcher)
      if matcher.instance_of?(RSpec::Matchers::BuiltIn::BeComparedTo)
        decode_comparison(matcher)
      elsif matcher.instance_of?(RSpec::Matchers::BuiltIn::BeBetween)
        decode_between(matcher)
      elsif matcher.instance_of?(RSpec::Matchers::BuiltIn::BePredicate)
        decode_predicate(matcher)
      end
    end

    def decode_comparison(matcher)
      expected = matcher.instance_variable_get(:@expected)
      relation = COMPARISONS[matcher.instance_variable_get(:@operator)]
      return unless relation && expected.is_a?(Integer) && matcher.instance_variable_get(:@args) == []

      {"relation" => relation, "expected" => expected}
    end

    def decode_between(matcher)
      lower = matcher.instance_variable_get(:@min)
      upper = matcher.instance_variable_get(:@max)
      mode = matcher.instance_variable_get(:@mode)
      less = matcher.instance_variable_get(:@less_than_operator)
      greater = matcher.instance_variable_get(:@greater_than_operator)
      relation = case mode
                 when :inclusive
                   "between_inclusive" if less == :<= && greater == :>=
                 when :exclusive
                   "between_exclusive" if less == :< && greater == :>
                 end
      return unless relation && lower.is_a?(Integer) && upper.is_a?(Integer) && lower <= upper

      {"relation" => relation, "expected" => lower, "upper" => upper}
    end

    def decode_predicate(matcher)
      relation, expected = PREDICATES[matcher.instance_variable_get(:@method_name)]
      return unless relation && matcher.instance_variable_get(:@args) == [] && matcher.instance_variable_get(:@block).nil?

      {"relation" => relation, "expected" => expected}
    end
  end
end
