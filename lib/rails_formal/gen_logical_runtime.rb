# frozen_string_literal: true
require_relative "gen_logical"
require_relative "gen_matcher_adapter"

module RailsFormal
  module GenLogicalRuntime
    BuiltIn = RSpec::Matchers::BuiltIn
    module_function

    def logical?(matcher)
      return true if [BuiltIn::Compound::And, BuiltIn::Compound::Or, RSpec::Matchers::AliasedNegatedMatcher].include?(matcher.class)
      return true if GenMatcherAdapter.registered_predicate?(matcher)
      matcher.class == BuiltIn::BePredicate && %i[be_even be_odd].include?(matcher.instance_variable_get(:@method_name))
    end

    # RSpec delegators forward instance_of? to the underlying positive matcher.
    # Dispatch by exact class before examining the wrapped object.
    def decode(matcher,negative:false)
      klass = matcher.class
      if klass == RSpec::Matchers::AliasedNegatedMatcher
        GenLogical.expression("not", decode(matcher.base_matcher,negative:!negative))
      elsif klass == BuiltIn::Compound::And || klass == BuiltIn::Compound::Or
        op = klass == BuiltIn::Compound::And ? "and" : "or"
        GenLogical.expression(op, decode(matcher.matcher_1), decode(matcher.matcher_2))
      elsif klass == RSpec::Matchers::DSL::Matcher
        GenMatcherAdapter.predicate(matcher,negative:negative)
      elsif klass == BuiltIn::Eq
        GenLogical.relation("eq", matcher.expected)
      elsif [BuiltIn::BePredicate, BuiltIn::BeComparedTo, BuiltIn::BeBetween].include?(klass)
        if klass == BuiltIn::BePredicate
          name = matcher.instance_variable_get(:@method_name)
          if %i[be_even be_odd].include?(name)
            return unless matcher.instance_variable_get(:@args) == [] && matcher.instance_variable_get(:@block).nil?
            return GenLogical.parity(name)
          end
        end
        row = GenRuntimeRelation.decode(matcher)
        GenLogical.relation(row["relation"], row["expected"], row["upper"]) if row
      end
    end
  end
end
