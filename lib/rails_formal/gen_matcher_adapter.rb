# frozen_string_literal: true

require "json"
require_relative "gen_runtime_relation"
require_relative "gen03"
require_relative "gen_auto_matcher" if ENV["GEN_SEMANTICS"] == "1"

module RailsFormal
  # Opt-in adapter for trusted, pure projections. The two callbacks get
  # disjoint inputs. Never infer the expected value from a successful match.
  module GenMatcherAdapter
    @registry = {}
    @predicates = {}
    @inputs = {}
    module_function

    def inputs(klass, method, name:, singleton: false, &project)
      raise ArgumentError, "invalid input projection" unless Class === klass && klass.name &&
        Symbol === method && /\A[a-zA-Z_]\w*\z/.match?(name) && project
      key = [klass, method, singleton]
      raise ArgumentError, "duplicate input projection" if @inputs.key?(key)
      @inputs[key] = ["#{klass.name}#{singleton ? "." : "#"}#{method}@#{name}", project].freeze
    end

    def input_projection(receiver, method)
      Module === receiver ? @inputs[[receiver, method, true]] : @inputs[[receiver.class, method, false]]
    end

    def register(klass, name:, expected:, project:)
      raise ArgumentError, "named matcher class required" unless Class === klass && klass.name
      raise ArgumentError, "invalid projection" unless /\A[a-zA-Z_]\w*\z/.match?(name) &&
        expected.respond_to?(:call) && project.respond_to?(:call)
      raise ArgumentError, "duplicate adapter" if @registry.key?(klass)
      @registry[klass] = ["#custom(#{klass.name}).#{name}", expected, project].freeze
    end

    # Trusted RSpec DSL adapter. The builder only sees literal matcher arguments,
    # never the observed value. GenConstraint validates types and replays the AST.
    def register_predicate(name, &builder)
      raise ArgumentError, "matcher name and builder required" unless Symbol === name && builder
      raise ArgumentError, "duplicate predicate" if @predicates.key?(name)
      @predicates[name] = builder
    end

    def registered_predicate?(matcher)
      matcher.class == RSpec::Matchers::DSL::Matcher && (@predicates.key?(matcher.name) || defined?(GenAutoMatcher))
    end

    def predicate(matcher,negative:false)
      return unless matcher.class == RSpec::Matchers::DSL::Matcher
      builder = @predicates[matcher.name]
      return GenAutoMatcher.predicate(matcher,negative:negative) if !builder && defined?(GenAutoMatcher)
      return unless builder
      return if negative && matcher.respond_to?(:does_not_match?)
      args = matcher.expected_as_array
      return unless args.all? { |v| Integer === v || true.equal?(v) || false.equal?(v) }
      tree = builder.call(*args)
      ast, type = Gen03.decode_ast!(tree, {"y"=>"Int"}, pre: true)
      ast if type == "Bool"
    rescue Gen03::InvalidCandidate
      nil
    end

    def literal_equality(expected, value)
      scalars = [NilClass, String, Symbol, TrueClass, FalseClass, Integer]
      return unless [expected, value].all? { |x| scalars.include?(x.class) }
      return unless [NilClass, String, Symbol].include?(expected.class)
      return if String === expected && (!expected.valid_encoding? || ![Encoding::UTF_8, Encoding::US_ASCII].include?(expected.encoding))
      {"suffix"=>"#eq(#{expected.class}:#{JSON.generate(expected)})", "expected"=>true,
       "actual"=>value == expected, "interpretation"=>"observable_projection"}
    end

    def decode(matcher, value)
      if (entry = @registry[matcher.class])
        suffix, expected, project = entry
        return {"suffix"=>suffix, "expected"=>expected.call(matcher), "actual"=>project.call(value),
                "interpretation"=>"custom_projection"}
      end
      if (constraint = GenRuntimeRelation.decode(matcher))
        return constraint.merge("actual"=>value, "suffix"=>"", "interpretation"=>"integer_constraint")
      end
      require_relative "gen_observables"
      projection = GenObservables.project(matcher, value)
      projection&.merge("interpretation"=>"observable_projection")
    end
  end
end
