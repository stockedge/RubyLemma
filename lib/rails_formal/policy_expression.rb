# frozen_string_literal: true

require "json"
require "set"

module RailsFormal
  # 権限述語の真偽値式（Quint の部分集合）を、文字列ではなく木として扱う。
  # Quint への出力・独立した評価・SMT / Lean への変換を同じ木から行い、「評価器が壊れたのか式が間違っているのか」を
  # 切り分けられるようにするのが目的。扱う構文は and / or / not(...) / 比較 / .contains(x) / .size() / リテラル / Set(...) のみ。
  module PolicyExpression
    class UnsupportedSyntax < StandardError; end

    # Evaluation failures are classified so the differential backends can tell a
    # normal Bool result from an unbound name, a type mismatch, or a missing
    # value. `EvaluationError` stays the common superclass for existing callers.
    class EvaluationError < StandardError; end
    class UnboundVariable < EvaluationError; end
    class TypeMismatch < EvaluationError; end
    class UnsupportedOperation < EvaluationError; end

    # Data には位置引数の deconstruct が無く `in Variable(name)` で照合できないため、Struct を使う。
    Variable = Struct.new(:name)
    Literal = Struct.new(:value) # true / false / Integer / String
    SetLiteral = Struct.new(:elements)
    Not = Struct.new(:operand)
    And = Struct.new(:left, :right)
    Or = Struct.new(:left, :right)
    Compare = Struct.new(:operator, :left, :right)
    Contains = Struct.new(:collection, :element)
    Size = Struct.new(:collection)

    COMPARISON_OPERATORS = %w[== != > >= < <=].freeze
    # Names that are keywords or reserved words in at least one target grammar
    # (Ruby, Quint, or SMT-LIB). Rejecting the union keeps the default
    # validator from claiming a target artifact that the real tool cannot parse.
    RESERVED_IDENTIFIERS = %w[
      BEGIN END __ENCODING__ __FILE__ __LINE__ _ alias and as assert assume begin bool break case
      class const def defined? distinct do else elsif end ensure exists export false for forall if
      import in init int invariant ite let List match module next nil nondet not observation or par
      pure Real redo rescue retry return run self Set step str super temporal then true type undef
      unless until val var when while xor yield
    ].freeze
    IDENTIFIER_PATTERN = /\A[A-Za-z_][A-Za-z0-9_]*\z/

    def self.reserved_identifier?(name)
      RESERVED_IDENTIFIERS.include?(name)
    end

    def self.identifier!(name)
      unless name.is_a?(String) && name.match?(IDENTIFIER_PATTERN) && !reserved_identifier?(name)
        raise UnsupportedSyntax, "reserved or unsafe identifier #{name.inspect}"
      end

      name
    end

    TOKEN_PATTERN = /\s*(?:(?<string>"(?:[^"\\]|\\.)*")|(?<integer>-?\d+)|(?<identifier>[A-Za-z_][A-Za-z0-9_]*)|(?<operator>==|!=|>=|<=|>|<|\(|\)|,|\.))/

    # Decode the string literal syntax accepted by the parser. In addition to
    # JSON escapes, Quint emits `\u{22}` for a quote, so the parser and the
    # Quint serializer must agree on that escape.
    def self.decode_string(text)
      raise UnsupportedSyntax, "unterminated string literal" unless text.start_with?('"') && text.end_with?('"')

      inner = text[1...-1]
      output = +""
      index = 0
      while index < inner.length
        character = inner[index]
        if character == "\\"
          escape = inner[index + 1] or raise UnsupportedSyntax, "trailing backslash in string literal"
          if escape == "u" && inner[index + 2] == "{"
            closing = inner.index("}", index + 3) or raise UnsupportedSyntax, "unterminated unicode escape"
            output << [Integer(inner[(index + 3)...closing], 16)].pack("U")
            index = closing + 1
          elsif escape == "u" && inner[index + 2, 4].to_s.match?(/\A[0-9a-fA-F]{4}\z/)
            output << [Integer(inner[index + 2, 4], 16)].pack("U")
            index += 6
          else
            output << case escape
                      when "n" then "\n"
                      when "r" then "\r"
                      when "t" then "\t"
                      when "b" then "\b"
                      when "f" then "\f"
                      when '"' then '"'
                      when "\\" then "\\"
                      when "/" then "/"
                      else escape
                      end
            index += 2
          end
        else
          output << character
          index += 1
        end
      end
      output
    end

    # 再帰下降パーサ。優先順位は or < and < 比較。
    class Parser
      def initialize(source)
        @tokens = tokenize(source)
        @position = 0
      end

      def parse
        expression = parse_or
        raise UnsupportedSyntax, "unexpected token #{peek_text.inspect}" unless @position == @tokens.length

        expression
      end

      private

      def tokenize(source)
        tokens = []
        offset = 0
        until offset >= source.length
          match = TOKEN_PATTERN.match(source, offset)
          raise UnsupportedSyntax, "cannot tokenize near #{source[offset, 20].inspect}" unless match && match.begin(0) == offset

          kind = match.names.find { match[_1] }
          tokens << [kind.to_sym, match[kind]]
          offset = match.end(0)
          offset += source[offset..][/\A\s*/].length if offset < source.length
        end
        tokens
      end

      def peek_text = @tokens[@position]&.last
      def peek_kind = @tokens[@position]&.first

      def consume(expected = nil)
        token = @tokens[@position] or raise UnsupportedSyntax, "unexpected end of expression"
        raise UnsupportedSyntax, "expected #{expected.inspect} but found #{token.last.inspect}" if expected && token.last != expected

        @position += 1
        token.last
      end

      def keyword?(word) = peek_kind == :identifier && peek_text == word

      def parse_or
        node = parse_and
        node = Or.new(node, (consume; parse_and)) while keyword?("or")
        node
      end

      def parse_and
        node = parse_unary
        node = And.new(node, (consume; parse_unary)) while keyword?("and")
        node
      end

      def parse_unary
        if keyword?("not")
          consume
          consume("(")
          operand = parse_or
          consume(")")
          return Not.new(operand)
        end
        parse_comparison
      end

      def parse_comparison
        left = parse_term
        return left unless COMPARISON_OPERATORS.include?(peek_text) && peek_kind == :operator

        operator = consume
        Compare.new(operator, left, parse_term)
      end

      def parse_term
        node = parse_primary
        while peek_text == "." && peek_kind == :operator
          consume
          method_name = consume
          consume("(")
          node =
            case method_name
            when "contains" then Contains.new(node, parse_or).tap { consume(")") }
            when "size" then Size.new(node).tap { consume(")") }
            else raise UnsupportedSyntax, "unsupported method .#{method_name}()"
            end
        end
        node
      end

      def parse_primary
        kind = peek_kind
        text = consume
        case kind
        when :string then Literal.new(PolicyExpression.decode_string(text))
        when :integer then Literal.new(Integer(text))
        when :identifier then parse_identifier(text)
        when :operator
          raise UnsupportedSyntax, "unexpected token #{text.inspect}" unless text == "("

          inner = parse_or
          consume(")")
          inner
        end
      end

      def parse_identifier(text)
        return Literal.new(text == "true") if %w[true false].include?(text)
        raise UnsupportedSyntax, "unsupported keyword #{text}" if %w[if else implies iff all any].include?(text)
        return Variable.new(text) unless text == "Set"

        consume("(")
        elements = []
        until peek_text == ")"
          elements << parse_or
          consume(",") if peek_text == ","
        end
        consume(")")
        SetLiteral.new(elements)
      end
    end

    module_function

    def parse(source) = Parser.new(source).parse

    # 事実表の値（Quint リテラル文字列）を Ruby の値にする。集合は Ruby の Set。
    def parse_value(literal)
      evaluate(parse(literal), {})
    end

    def evaluate(node, environment, set_types = {})
      eval_child = ->(child) { evaluate(child, environment, set_types) }
      case node
      in Variable(name) then environment.fetch(name) { raise UnboundVariable, "unbound variable #{name}" }
      in Literal(value) then value
      in SetLiteral(elements) then expect_set(Set.new(elements.map(&eval_child)))
      in Not(operand) then !expect_boolean(eval_child.call(operand), node)
      in And(left, right) then expect_boolean(eval_child.call(left), node) && expect_boolean(eval_child.call(right), node)
      in Or(left, right) then expect_boolean(eval_child.call(left), node) || expect_boolean(eval_child.call(right), node)
      in Compare(operator, left, right)
        lhs = eval_child.call(left)
        rhs = eval_child.call(right)
        if %w[== !=].include?(operator) && lhs.is_a?(Set) && rhs.is_a?(Set) && lhs.empty? && rhs.empty?
          a = set_types[left.name] if left.is_a?(Variable)
          b = set_types[right.name] if right.is_a?(Variable)
          return operator == "!=" if a && b && a != b
        end
        compare(operator, lhs, rhs)
      in Contains(collection, element)
        values = expect_set(eval_child.call(collection))
        item = eval_child.call(element)
        type = set_member_type(item)
        expected = set_types[collection.name] if collection.is_a?(Variable)
        expected ||= set_member_type(values.first) unless values.empty?
        raise TypeMismatch, "membership element type differs from set" if expected && type != expected

        values.include?(item)
      in Size(collection) then expect_set(eval_child.call(collection)).size
      end
    end

    def compare(operator, left, right)
      # Ruby's Set#== is extensional (order and duplicates are irrelevant), which
      # matches `Rails.PolicyExpression.listExtEq` for Set[int]/Set[str]/Set[bool].
      return left == right if operator == "=="
      return left != right if operator == "!="
      raise TypeMismatch, "cannot order #{left.inspect} and #{right.inspect}" unless left.is_a?(Integer) && right.is_a?(Integer)

      left.public_send(operator, right)
    end

    def expect_boolean(value, node)
      return value if [true, false].include?(value)

      raise TypeMismatch, "expected a boolean but got #{value.inspect} in #{to_quint(node)}"
    end

    def set_member_type(value)
      case value
      when Integer then :int
      when String then :str
      when true, false then :bool
      else raise TypeMismatch, "unsupported set element #{value.inspect}"
      end
    end

    def expect_set(value)
      raise TypeMismatch, "expected a set but got #{value.inspect}" unless value.is_a?(Set)
      unless value.empty?
        type = set_member_type(value.first)
        raise TypeMismatch, "mixed set element types" unless value.all? { |item| set_member_type(item) == type }
      end

      value
    end

    # 行（変数名 → Quint リテラル文字列）を評価環境にして真偽値を返す。
    def evaluate_row(node, row_values, set_types = {})
      evaluate(node, row_values.transform_values { parse_value(_1) }, set_types)
    end

    # Quint string literals reserve the double quote and escape a quote as
    # `\u{22}`. Control characters use the same braced escape form.
    def quint_string(value)
      encoded = value.each_char.map do |character|
        case character
        when '"' then "\\u{22}"
        when "\\" then "\\\\"
        when "\n" then "\\n"
        when "\r" then "\\r"
        when "\t" then "\\t"
        else
          character.ord < 0x20 ? format("\\u{%x}", character.ord) : character
        end
      end.join
      "\"#{encoded}\""
    end

    # 完全に括弧を付けて出力する。Quint 側の優先順位解釈に依存しない。
    def to_quint(node)
      case node
      in Variable(name) then identifier!(name)
      in Literal(value) then value.is_a?(String) ? quint_string(value) : value.to_s
      in SetLiteral(elements) then "Set(#{elements.map { to_quint(_1) }.join(', ')})"
      in Not(operand) then "not(#{to_quint(operand)})"
      in And(left, right) then "(#{to_quint(left)} and #{to_quint(right)})"
      in Or(left, right) then "(#{to_quint(left)} or #{to_quint(right)})"
      in Compare(operator, left, right) then "(#{to_quint(left)} #{operator} #{to_quint(right)})"
      in Contains(collection, element) then "#{to_quint(collection)}.contains(#{to_quint(element)})"
      in Size(collection) then "#{to_quint(collection)}.size()"
      end
    end

    # 真偽値の結合子（not / and / or）を除いた最小の部分式 = 原子命題。
    def atoms(node)
      case node
      in Not(operand) then atoms(operand)
      in And(left, right) then (atoms(left) + atoms(right)).uniq
      in Or(left, right) then (atoms(left) + atoms(right)).uniq
      else [node]
      end
    end

    def child_nodes(node)
      case node
      in Variable(_) | Literal(_) then []
      in SetLiteral(elements) then elements
      in Not(operand) then [operand]
      in Size(collection) then [collection]
      in Compare(_, left, right) then [left, right]
      in And(left, right) then [left, right]
      in Or(left, right) then [left, right]
      in Contains(collection, element) then [collection, element]
      end
    end

    def variables(node)
      return [node.name] if node.is_a?(Variable)

      child_nodes(node).flat_map { variables(_1) }.uniq
    end

    def node_count(node) = 1 + child_nodes(node).sum { node_count(_1) }
  end
end
