# frozen_string_literal: true

require_relative "policy_expression"

module RailsFormal
  # Ruby mirror of `Rails.PolicyExpression.typeOf`. It is shared by the
  # translation validator and the Lean semantics bridge so that both reject the
  # same type errors and use extensional equality for like-typed sets.
  module PolicyExpressionTyping
    PE = PolicyExpression

    FACT_TYPE_TO_EXPR_TYPE = {
      "bool" => :bool, "boolean" => :bool,
      "int" => :int, "integer" => :int,
      "str" => :str, "string" => :str,
      "Set[int]" => :int_set, "int_set" => :int_set,
      "Set[str]" => :str_set, "string_set" => :str_set,
      "Set[bool]" => :bool_set, "bool_set" => :bool_set
    }.freeze

    SET_ELEMENT_TYPE = { int_set: :int, str_set: :str, bool_set: :bool }.freeze
    SET_TYPE_BY_ELEMENT = SET_ELEMENT_TYPE.invert.freeze
    SCALAR_TYPES = %i[bool int str].freeze
    ALL_TYPES = (SCALAR_TYPES + SET_ELEMENT_TYPE.keys).freeze

    module_function

    def expr_type(value)
      return value if ALL_TYPES.include?(value)

      FACT_TYPE_TO_EXPR_TYPE[value]
    end

    def set_type?(type) = SET_ELEMENT_TYPE.key?(type)

    def empty_set_literal?(node)
      node.is_a?(PE::SetLiteral) && node.elements.empty?
    end

    # An empty `Set()` gets its element type from the surrounding comparison or
    # membership test. A domain or variable alone cannot disambiguate it.
    def contextual_set_type(node, other_type)
      return nil unless empty_set_literal?(node) && set_type?(other_type)

      other_type
    end

    def type_of(node, variable_types)
      case node
      in PE::Variable(name) then expr_type(variable_types[name])
      in PE::Literal(value)
        case value
        when true, false then :bool
        when Integer then :int
        when String then :str
        else nil
        end
      in PE::SetLiteral(elements)
        types = elements.map { type_of(_1, variable_types) }.uniq
        return nil unless types.length == 1

        SET_TYPE_BY_ELEMENT[types.first]
      in PE::Not(operand) then type_of(operand, variable_types) == :bool ? :bool : nil
      in PE::And(left, right)
        type_of(left, variable_types) == :bool && type_of(right, variable_types) == :bool ? :bool : nil
      in PE::Or(left, right)
        type_of(left, variable_types) == :bool && type_of(right, variable_types) == :bool ? :bool : nil
      in PE::Compare(operator, left, right)
        left_type = type_of(left, variable_types)
        right_type = type_of(right, variable_types)
        left_type ||= contextual_set_type(left, right_type)
        right_type ||= contextual_set_type(right, left_type)
        return nil unless left_type == right_type

        case operator
        when "==", "!=" then ALL_TYPES.include?(left_type) ? :bool : nil
        when ">", ">=", "<", "<=" then left_type == :int ? :bool : nil
        end
      in PE::Contains(collection, element)
        collection_type = type_of(collection, variable_types)
        element_type = type_of(element, variable_types)
        collection_type ||= contextual_set_type(collection, SET_TYPE_BY_ELEMENT[element_type])
        return nil unless set_type?(collection_type)

        SET_ELEMENT_TYPE.fetch(collection_type) == element_type ? :bool : nil
      in PE::Size(collection)
        SET_ELEMENT_TYPE.key?(type_of(collection, variable_types)) ? :int : nil
      end
    end

    # Infer an expression type from the values in the finite domain. Empty
    # arrays are compatible with any set element type; a domain containing only
    # empty arrays is ambiguous and returns nil.
    def infer_type(values)
      unique = values.uniq
      return nil if unique.empty?

      return :bool if unique.all? { |value| value == true || value == false }
      return :int if unique.all? { |value| value.is_a?(Integer) }
      return :str if unique.all? { |value| value.is_a?(String) }
      return nil unless unique.all? { |value| value.is_a?(Array) }

      element_types = unique.reject(&:empty?).flat_map { |value| value.map { |element| scalar_type(element) } }.uniq
      return nil if element_types.any?(&:nil?)
      return nil if element_types.length > 1
      return nil if element_types.empty?

      { int: :int_set, str: :str_set, bool: :bool_set }.fetch(element_types.first)
    end

    def scalar_type(value)
      case value
      when true, false then :bool
      when Integer then :int
      when String then :str
      end
    end
  end
end
