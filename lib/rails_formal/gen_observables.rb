# frozen_string_literal: true

require "json"
require "rspec/expectations"

module RailsFormal
  # GEN-01.W1 (#290): project exact built-in RSpec value matchers to a single
  # typed observable. Matcher state is read from instance variables only; no
  # matcher is executed and no user-defined matcher subclass or value is
  # evaluated. Unsupported forms fail closed with nil.
  module GenObservables
    BUILT_IN = RSpec::Matchers::BuiltIn
    UNSUPPORTED = Object.new.freeze
    SCALAR_CLASSES = [NilClass, TrueClass, FalseClass, Integer, String, Symbol].freeze
    VALUE_CLASSES = (SCALAR_CLASSES + [Float, Array, Hash]).freeze
    ELEMENT_CLASSES = (SCALAR_CLASSES + [Float]).freeze

    CLASS_OF = Object.instance_method(:class)
    IVAR_GET = Object.instance_method(:instance_variable_get)
    ARRAY_EACH = Array.instance_method(:each)
    ARRAY_EMPTY = Array.instance_method(:empty?)
    HASH_KEYS = Hash.instance_method(:keys)
    HASH_EMPTY = Hash.instance_method(:empty?)
    STRING_EMPTY = String.instance_method(:empty?)
    STRING_INCLUDE = String.instance_method(:include?)
    STRING_START = String.instance_method(:start_with?)
    STRING_END = String.instance_method(:end_with?)
    STRING_EQ = String.instance_method(:==)
    SYMBOL_EQ = Symbol.instance_method(:==)
    INTEGER_EQ = Integer.instance_method(:==)
    FLOAT_EQ = Float.instance_method(:==)

    module_function

    def project(matcher, actual)
      klass = class_of(matcher)
      return nil if klass.nil?

      if klass.equal?(BUILT_IN::BeNil)
        return nil unless plain_value?(actual)

        predicate("#nil?", class_of(actual).equal?(NilClass))
      elsif klass.equal?(BUILT_IN::BeTruthy)
        return nil unless plain_value?(actual)

        kind = class_of(actual)
        predicate("#truthy?", !(kind.equal?(NilClass) || kind.equal?(FalseClass)))
      elsif klass.equal?(BUILT_IN::BeFalsey)
        return nil unless plain_value?(actual)

        kind = class_of(actual)
        predicate("#falsey?", kind.equal?(NilClass) || kind.equal?(FalseClass))
      elsif klass.equal?(BUILT_IN::Equal)
        expected = ivar(matcher, :@expected)
        expected_class = class_of(expected)
        unless expected_class.equal?(TrueClass) || expected_class.equal?(FalseClass)
          return nil
        end
        return nil unless plain_value?(actual)

        predicate("#be(#{literal(expected)})", class_of(actual).equal?(expected_class))
      elsif klass.equal?(BUILT_IN::Eql)
        expected = ivar(matcher, :@expected)
        return nil unless int_bool?(expected) && int_bool?(actual)

        record("#eql(#{literal(expected)})", actual, expected)
      elsif klass.equal?(BUILT_IN::BePredicate)
        project_be_predicate(matcher, actual)
      elsif klass.equal?(BUILT_IN::Include)
        project_include(matcher, actual)
      elsif klass.equal?(BUILT_IN::ContainExactly)
        project_contain_exactly(matcher, actual)
      elsif klass.equal?(BUILT_IN::StartWith)
        project_string_ends(matcher, actual, STRING_START, "start_with")
      elsif klass.equal?(BUILT_IN::EndWith)
        project_string_ends(matcher, actual, STRING_END, "end_with")
      end
    end

    def project_be_predicate(matcher, actual)
      return nil unless ivar(matcher, :@method_name) == :be_empty

      args = ivar(matcher, :@args)
      return nil unless class_of(args).equal?(Array) && ARRAY_EMPTY.bind_call(args)
      return nil unless class_of(ivar(matcher, :@block)).equal?(NilClass)
      return nil unless plain_value?(actual)

      kind = class_of(actual)
      empty =
        if kind.equal?(String)
          STRING_EMPTY.bind_call(actual)
        elsif kind.equal?(Array)
          ARRAY_EMPTY.bind_call(actual)
        elsif kind.equal?(Hash)
          HASH_EMPTY.bind_call(actual)
        else
          return nil
        end
      predicate("#empty?", empty)
    end

    def project_include(matcher, actual)
      expecteds = ivar(matcher, :@expecteds)
      return nil unless class_of(expecteds).equal?(Array)

      values = array_values(expecteds)
      return nil unless values.length == 1
      return nil unless class_of(ivar(matcher, :@count_expectation_type)).equal?(NilClass)
      return nil unless class_of(ivar(matcher, :@expected_count)).equal?(NilClass)

      needle = values.first
      return nil unless simple_scalar?(needle)
      return nil unless plain_value?(actual)

      matched = include_match?(actual, needle)
      return nil if matched.equal?(UNSUPPORTED)

      predicate("#include(#{literal(needle)})", matched)
    end

    def include_match?(actual, needle)
      kind = class_of(actual)
      if kind.equal?(String)
        return UNSUPPORTED unless class_of(needle).equal?(String)

        STRING_INCLUDE.bind_call(actual, needle)
      elsif kind.equal?(Array)
        values = array_values(actual)
        return UNSUPPORTED unless values.all? { |value| element_value?(value) }

        values.any? { |value| scalar_equal?(value, needle) }
      elsif kind.equal?(Hash)
        keys = HASH_KEYS.bind_call(actual)
        return UNSUPPORTED unless keys.all? { |key| element_value?(key) }

        keys.any? { |key| scalar_equal?(key, needle) }
      else
        UNSUPPORTED
      end
    end

    def project_contain_exactly(matcher, actual)
      expected = ivar(matcher, :@expected)
      return nil unless class_of(expected).equal?(Array)

      expected_values = array_values(expected)
      return nil unless expected_values.all? { |value| simple_scalar?(value) }
      return nil unless plain_value?(actual)

      kind = class_of(actual)
      matched =
        if kind.equal?(Array)
          values = array_values(actual)
          if expected_values.empty?
            values.empty?
          else
            return nil unless values.all? { |value| element_value?(value) }

            multiset_equal?(values, expected_values)
          end
        elsif kind.equal?(Hash)
          expected_values.empty? && HASH_EMPTY.bind_call(actual)
        else
          return nil
        end

      suffix = "#contain_exactly(#{expected_values.map { |value| literal(value) }.join(',')})"
      predicate(suffix, matched)
    end

    def project_string_ends(matcher, actual, operation, name)
      expected = ivar(matcher, :@expected)
      return nil unless class_of(expected).equal?(String)
      return nil unless class_of(actual).equal?(String)

      predicate("##{name}(#{literal(expected)})", operation.bind_call(actual, expected))
    end

    def multiset_equal?(actual_values, expected_values)
      return false unless actual_values.length == expected_values.length

      used = Array.new(actual_values.length, false)
      expected_values.all? do |wanted|
        index = actual_values.each_index.find do |i|
          !used[i] && scalar_equal?(actual_values[i], wanted)
        end
        next false unless index

        used[index] = true
        true
      end
    end

    def scalar_equal?(left, right)
      left_class = class_of(left)
      right_class = class_of(right)
      if left_class.equal?(right_class)
        if left_class.equal?(NilClass) || left_class.equal?(TrueClass) || left_class.equal?(FalseClass)
          true
        elsif left_class.equal?(Integer)
          INTEGER_EQ.bind_call(left, right)
        elsif left_class.equal?(Float)
          FLOAT_EQ.bind_call(left, right)
        elsif left_class.equal?(String)
          STRING_EQ.bind_call(left, right)
        elsif left_class.equal?(Symbol)
          SYMBOL_EQ.bind_call(left, right)
        else
          false
        end
      elsif left_class.equal?(Integer) && right_class.equal?(Float)
        FLOAT_EQ.bind_call(right, left)
      elsif left_class.equal?(Float) && right_class.equal?(Integer)
        FLOAT_EQ.bind_call(left, right)
      else
        false
      end
    end

    def predicate(suffix, result)
      record(suffix, result ? true : false, true)
    end

    def record(suffix, actual, expected)
      {"suffix" => suffix, "actual" => actual, "expected" => expected}
    end

    def literal(value)
      case value
      when NilClass then "null"
      when TrueClass then "true"
      when FalseClass then "false"
      when Integer then value.to_s
      when String then JSON.generate(value)
      when Symbol then value.inspect
      end
    end

    def array_values(array)
      values = []
      ARRAY_EACH.bind_call(array) { |value| values << value }
      values
    end

    def class_of(object)
      CLASS_OF.bind_call(object)
    rescue TypeError
      nil
    end

    def ivar(object, name)
      IVAR_GET.bind_call(object, name)
    rescue TypeError
      nil
    end

    def plain_value?(value)
      VALUE_CLASSES.include?(class_of(value))
    end

    def simple_scalar?(value)
      SCALAR_CLASSES.include?(class_of(value))
    end

    def element_value?(value)
      ELEMENT_CLASSES.include?(class_of(value))
    end

    def int_bool?(value)
      kind = class_of(value)
      kind.equal?(Integer) || kind.equal?(TrueClass) || kind.equal?(FalseClass)
    end
  end
end
