# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "ripper"
require "set"
require "timeout"
require "tmpdir"
require_relative "policy_expression"
require_relative "policy_expression_typing"

module RailsFormal
  # Translation validation for the policy-expression IR. The canonical
  # evaluator is checked against independently generated Ruby, Quint, JSON, and
  # SMT-LIB artifacts. The local SMT evaluator only checks our serializer; it is
  # never evidence that the SMT encoding is complete. Real Quint, Z3, and cvc5
  # differentials are reported separately from the in-process round trips.
  #
  # A report is `translation_validated` only for a full scope in which every
  # required backend (including real Quint and a real SMT solver) actually
  # executed every row of a non-empty, well-typed domain and agreed with the
  # canonical evaluator. Internal-only or partial scope successes are reported
  # as `partial_validated`, with the required backends listed explicitly.
  module PolicyExpressionBackends
    PE = PolicyExpression
    TYPING = PolicyExpressionTyping
    class UnsupportedForSMT < StandardError; end

    SCHEMA_VERSION = 3
    INTERNAL_BACKENDS = %w[ruby json smt quint].freeze
    REAL_BACKENDS = %w[quint_executed smt_executed smt_cvc5_executed].freeze
    FULL_REQUIRED_BACKENDS = %w[ruby json smt quint quint_executed smt_executed].freeze
    BACKEND_ORDER = (INTERNAL_BACKENDS + REAL_BACKENDS).freeze
    DEFAULT_TIMEOUT_SECONDS = 120
    MAX_WITNESSES = 20

    module_function

    def to_json(node)
      case node
      in PE::Variable(name) then { "kind" => "var", "name" => name }
      in PE::Literal(value) then { "kind" => "lit", "value" => value }
      in PE::SetLiteral(elements) then { "kind" => "set", "elements" => elements.map { to_json(_1) } }
      in PE::Not(operand) then { "kind" => "not", "operand" => to_json(operand) }
      in PE::And(left, right) then { "kind" => "and", "left" => to_json(left), "right" => to_json(right) }
      in PE::Or(left, right) then { "kind" => "or", "left" => to_json(left), "right" => to_json(right) }
      in PE::Compare(operator, left, right) then { "kind" => "cmp", "op" => operator, "left" => to_json(left), "right" => to_json(right) }
      in PE::Contains(collection, element) then { "kind" => "contains", "collection" => to_json(collection), "element" => to_json(element) }
      in PE::Size(collection) then { "kind" => "size", "collection" => to_json(collection) }
      end
    end

    def from_json(document)
      kind = document.fetch("kind")
      case kind
      when "var" then PE::Variable.new(document.fetch("name"))
      when "lit" then PE::Literal.new(document.fetch("value"))
      when "set" then PE::SetLiteral.new(document.fetch("elements").map { from_json(_1) })
      when "not" then PE::Not.new(from_json(document.fetch("operand")))
      when "and" then PE::And.new(from_json(document.fetch("left")), from_json(document.fetch("right")))
      when "or" then PE::Or.new(from_json(document.fetch("left")), from_json(document.fetch("right")))
      when "cmp" then PE::Compare.new(document.fetch("op"), from_json(document.fetch("left")), from_json(document.fetch("right")))
      when "contains" then PE::Contains.new(from_json(document.fetch("collection")), from_json(document.fetch("element")))
      when "size" then PE::Size.new(from_json(document.fetch("collection")))
      else raise ArgumentError, "unknown policy AST kind #{kind.inspect}"
      end
    end

    IDENTIFIER = /\A[A-Za-z_][A-Za-z0-9_]*\z/
    RUBY_RESERVED = %w[
      BEGIN END alias and begin break case class def defined? do else elsif end ensure
      false for if in module next nil not or redo rescue retry return self super then
      true undef unless until when while yield __FILE__ __LINE__ __ENCODING__
    ].freeze
    COMPARE_OPERATORS = %w[== != > >= < <=].freeze

    def ruby_identifier!(name)
      unless name.instance_of?(String) && name.match?(/\A[a-z_][a-zA-Z0-9_]*\z/) &&
             !name.match?(/\A_[1-9]\z/) && !PE.reserved_identifier?(name)
        raise ArgumentError, "unsafe variable name #{name.inspect}"
      end

      name
    end

    def smt_identifier!(name)
      unless name.match?(IDENTIFIER) && !PE.reserved_identifier?(name)
        raise UnsupportedForSMT, "reserved or unsafe SMT identifier #{name.inspect}"
      end

      name
    end

    def to_ruby(node)
      case node
      in PE::Variable(name)
        ruby_identifier!(name)
      in PE::Literal(value)
        case value
        when String then String.new(value).dump
        when Integer, true, false then value.to_s
        else raise ArgumentError, "unsupported Ruby literal"
        end
      in PE::SetLiteral(elements) then "Set.new([#{elements.map { to_ruby(_1) }.join(', ')}])"
      in PE::Not(operand) then "!(#{to_ruby(operand)})"
      in PE::And(left, right) then "(#{to_ruby(left)} && #{to_ruby(right)})"
      in PE::Or(left, right) then "(#{to_ruby(left)} || #{to_ruby(right)})"
      in PE::Compare(operator, left, right)
        raise ArgumentError, "unsafe comparison operator #{operator.inspect}" unless COMPARE_OPERATORS.include?(operator)

        "(#{to_ruby(left)} #{operator} #{to_ruby(right)})"
      in PE::Contains(collection, element) then "(#{to_ruby(collection)}).include?(#{to_ruby(element)})"
      in PE::Size(collection) then "(#{to_ruby(collection)}).size"
      end
    end

    # SMT-LIB string literals are not JSON strings. In particular a quote is
    # escaped by doubling it (`""`), not by a JSON backslash escape. Keep the
    # encoder and the local evaluator on the solver grammar so a Z3 check does
    # not silently change the literal.
    def smt_string(value)
      encoded = value.each_char.map do |character|
        case character
        when '"' then '""'
        else
          code = character.ord
          raise UnsupportedForSMT, "outside SMT-LIB character range" if code > 0x2ffff

          code.between?(32, 126) && character != "\\" ? character : format("\\u{%x}", code)
        end
      end.join
      "\"#{encoded}\""
    end

    def to_smt(node)
      case node
      in PE::Variable(name) then smt_identifier!(name)
      in PE::Literal(value)
        case value
        when true, false then value.to_s
        when Integer then value.to_s
        when String then smt_string(value)
        else raise UnsupportedForSMT, "literal #{value.inspect}"
        end
      in PE::Not(operand) then "(not #{to_smt(operand)})"
      in PE::And(left, right) then "(and #{to_smt(left)} #{to_smt(right)})"
      in PE::Or(left, right) then "(or #{to_smt(left)} #{to_smt(right)})"
      in PE::Compare("==", left, right) then "(= #{to_smt(left)} #{to_smt(right)})"
      in PE::Compare("!=", left, right) then "(not (= #{to_smt(left)} #{to_smt(right)}))"
      in PE::Compare(operator, left, right)
        smt = { ">" => ">", ">=" => ">=", "<" => "<", "<=" => "<=" }.fetch(operator)
        "(#{smt} #{to_smt(left)} #{to_smt(right)})"
      in PE::Contains(_collection, _element) then raise UnsupportedForSMT, "set membership is outside the scalar SMT fragment"
      in PE::Size(_collection) then raise UnsupportedForSMT, "set size is outside the scalar SMT fragment"
      in PE::SetLiteral(_elements) then raise UnsupportedForSMT, "set literals are outside the scalar SMT fragment"
      end
    end

    # A tiny prefix evaluator for the exact scalar SMT-LIB fragment emitted by
    # `to_smt`. It intentionally has no solver, quantifiers, or theory axioms.
    module SMT
      module_function

      def evaluate(source, environment)
        tokens = tokenize(source)
        expression, next_index = parse(tokens, 0)
        raise ArgumentError, "trailing SMT tokens at index #{next_index}" unless next_index == tokens.length

        value(expression, environment)
      end

      # Read a serialized scalar SMT expression back into the canonical AST.
      # This covers only the prefix fragment emitted by `to_smt`; it is a
      # translation-validation readback, not a general SMT-LIB parser.
      def read(source)
        tokens = tokenize(source)
        expression, next_index = parse(tokens, 0)
        raise ArgumentError, "trailing SMT tokens at index #{next_index}" unless next_index == tokens.length

        read_sexp(expression)
      end

      def read_sexp(expression)
        unless expression.is_a?(Array)
          return PE::Literal.new(true) if expression == "true"
          return PE::Literal.new(false) if expression == "false"
          return PE::Literal.new(parse_string(expression)) if expression.start_with?('"')
          return PE::Literal.new(Integer(expression, 10)) if expression.match?(/\A-?\d+\z/)

          return PE::Variable.new(expression)
        end

        operator, *arguments = expression
        case operator
        when "not"
          raise ArgumentError, "not needs exactly one argument" unless arguments.length == 1

          PE::Not.new(read_sexp(arguments.fetch(0)))
        when "and", "or"
          raise ArgumentError, "#{operator} needs at least two arguments" if arguments.length < 2

          nodes = arguments.map { read_sexp(_1) }
          nodes.drop(1).reduce(nodes.first) do |left, right|
            operator == "and" ? PE::And.new(left, right) : PE::Or.new(left, right)
          end
        when "=", ">", ">=", "<", "<="
          raise ArgumentError, "#{operator} needs exactly two arguments" unless arguments.length == 2

          PE::Compare.new(operator == "=" ? "==" : operator, read_sexp(arguments.fetch(0)), read_sexp(arguments.fetch(1)))
        else
          raise UnsupportedForSMT, "cannot read SMT operator #{operator}"
        end
      end

      def tokenize(source)
        source.scan(/"(?:[^"]|"")*"|\(|\)|[^\s()]+/)
      end

      def parse(tokens, index)
        token = tokens.fetch(index)
        if token == "("
          items = []
          index += 1
          until tokens[index] == ")"
            item, index = parse(tokens, index)
            items << item
          end
          [items, index + 1]
        elsif token == ")"
          raise ArgumentError, "unexpected )"
        else
          [token, index + 1]
        end
      end

      def value(expression, environment)
        unless expression.is_a?(Array)
          return true if expression == "true"
          return false if expression == "false"
          return parse_string(expression) if expression.start_with?('"')
          return Integer(expression, 10) if expression.match?(/\A-?\d+\z/)

          return environment.fetch(expression) { raise ArgumentError, "unbound SMT symbol #{expression}" }
        end

        operator, *arguments = expression
        values = arguments.map { |argument| value(argument, environment) }
        case operator
        when "and" then values.reduce(true) { |memo, item| memo && item }
        when "or" then values.reduce(false) { |memo, item| memo || item }
        when "not" then !values.fetch(0)
        when "=" then values.fetch(0) == values.fetch(1)
        when ">" then values.fetch(0) > values.fetch(1)
        when ">=" then values.fetch(0) >= values.fetch(1)
        when "<" then values.fetch(0) < values.fetch(1)
        when "<=" then values.fetch(0) <= values.fetch(1)
        else raise UnsupportedForSMT, "unknown SMT operator #{operator}"
        end
      end

      def parse_string(token)
        raise ArgumentError, "unterminated SMT string" unless token.end_with?('"') && token.length >= 2

        inner = token[1...-1]
        output = +""
        index = 0
        while index < inner.length
          character = inner[index]
          if character == '"'
            raise ArgumentError, "unexpected quote in SMT string" unless inner[index + 1] == '"'

            output << '"'
            index += 2
          elsif character == "\\"
            escape = inner[index + 1] or raise ArgumentError, "trailing backslash in SMT string"
            if escape == "u" && inner[index + 2] == "{"
              closing = inner.index("}", index + 3) or raise ArgumentError, "unterminated unicode escape"
              output << [Integer(inner[(index + 3)...closing], 16)].pack("U")
              index = closing + 1
            else
              output << case escape
                        when "n" then "\n"
                        when "r" then "\r"
                        when "t" then "\t"
                        when "\\" then "\\"
                        when '"' then '"'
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
    end

    # Read the generated Ruby lambda back into the canonical AST. The generated
    # source is highly regular; this reader accepts exactly that grammar and
    # reports anything else as a readback failure. It is a translation-validation
    # check, not a Ruby parser or a proof of the printer.
    module RubyReadback
      module_function

      def read(source)
        sexp = Ripper.sexp(source)
        raise ArgumentError, "generated Ruby did not parse with Ripper" unless sexp

        expression = expression(unwrap_program(sexp))
        raise ArgumentError, "generated Ruby is not a single expression lambda" if expression.nil?

        expression
      end

      def parameters(source)
        sexp = Ripper.sexp(source)
        raise ArgumentError, "generated Ruby did not parse with Ripper" unless sexp
        node = sexp.dig(1, 0)
        raise ArgumentError, "generated Ruby is not a lambda" unless node.is_a?(Array) && node.first == :lambda
        params = node.fetch(1)
        params = params.fetch(1) if params.is_a?(Array) && params.first == :paren
        required = params.is_a?(Array) && params.first == :params ? params.fetch(1) : nil
        raise ArgumentError, "expected only required lambda parameters" unless params.is_a?(Array) && params.first == :params
        required ||= []
        raise ArgumentError, "expected only required lambda parameters" unless params.drop(2).all?(&:nil?)
        raise ArgumentError, "invalid required lambda parameters" unless required.all? { |token| token.is_a?(Array) }
        required.map do |token|
          raise ArgumentError, "invalid lambda parameter" unless token.is_a?(Array) && token.first == :@ident
          token.fetch(1)
        end
      end

      def unwrap_program(sexp)
        raise ArgumentError, "unexpected Ruby program" unless sexp.is_a?(Array) && sexp.first == :program

        statements = sexp.fetch(1)
        raise ArgumentError, "expected one lambda statement" unless statements.is_a?(Array) && statements.length == 1

        node = statements.first
        raise ArgumentError, "expected a lambda" unless node.is_a?(Array) && node.first == :lambda

        body = node.fetch(2)
        body = body.first if body.is_a?(Array) && body.length == 1 && body.first.is_a?(Array)
        body
      end

      def unwrap_paren(node)
        while node.is_a?(Array) && node.first == :paren
          contents = node.fetch(1)
          contents = contents.first if contents.is_a?(Array) && contents.length == 1
          node = contents
        end
        node
      end

      def expression(node)
        node = unwrap_paren(node)
        return nil unless node.is_a?(Array)

        case node.first
        when :binary then binary(node)
        when :unary then unary(node)
        when :var_ref, :vcall then identifier(node)
        when :@int then PE::Literal.new(Integer(node.fetch(1), 10))
        when :string_literal then PE::Literal.new(string_content(node))
        when :method_add_arg then method_call(node)
        when :call then method_call(node)
        when :@const then nil
        end
      rescue ArgumentError, KeyError, TypeError
        nil
      end

      def binary(node)
        operator = node.fetch(2)
        left = expression(node.fetch(1))
        right = expression(node.fetch(3))
        return nil if left.nil? || right.nil?

        case operator
        when :"&&" then PE::And.new(left, right)
        when :"||" then PE::Or.new(left, right)
        when :==, :!=, :>, :>=, :<, :<= then PE::Compare.new(operator.to_s, left, right)
        end
      end

      def unary(node)
        operator = node.fetch(1)
        operand = expression(node.fetch(2))
        return nil if operand.nil?

        case operator
        when :! then PE::Not.new(operand)
        when :-@
          return nil unless operand.is_a?(PE::Literal) && operand.value.is_a?(Integer)

          PE::Literal.new(-operand.value)
        end
      end

      def identifier(node)
        token = node.fetch(1)
        return nil unless token.is_a?(Array)

        case token.first
        when :@ident, :@const then PE::Variable.new(token.fetch(1))
        when :@kw
          return PE::Literal.new(true) if token.fetch(1) == "true"
          return PE::Literal.new(false) if token.fetch(1) == "false"

          nil
        end
      end

      def string_content(node)
        content = node.fetch(1)
        pieces = if content.is_a?(Array) && content.first == :string_content
          content.drop(1)
        else
          [content]
        end
        raw = pieces.map do |piece|
          piece.is_a?(Array) && piece.first == :@tstring_content ? piece.fetch(1) : ""
        end.join
        decode_ruby_string(raw)
      end

      # Ripper exposes the source spelling of a string, not its decoded value.
      # Decode only the escapes Ruby's `String#dump` can emit; an unknown escape
      # makes the readback fail rather than changing the literal silently.
      def decode_ruby_string(raw)
        output = +""
        index = 0
        simple = { "n" => "\n", "r" => "\r", "t" => "\t", "b" => "\b", "f" => "\f",
                   "v" => "\v", "a" => "\a", "e" => "\e", "s" => " ", '"' => '"',
                   "\\" => "\\", "#" => "#" }
        while index < raw.length
          character = raw[index]
          if character != "\\"
            output << character
            index += 1
            next
          end

          escape = raw[index + 1] or raise ArgumentError, "trailing backslash in generated string"
          if simple.key?(escape)
            output << simple.fetch(escape)
            index += 2
          elsif escape == "x"
            hex = raw[index + 2, 2].to_s
            raise ArgumentError, "invalid \\x escape" unless hex.match?(/\A[0-9a-fA-F]{2}\z/)

            output << [Integer(hex, 16)].pack("C")
            index += 4
          elsif escape == "u" && raw[index + 2] == "{"
            closing = raw.index("}", index + 3) or raise ArgumentError, "unterminated \\u{...}"
            output << [Integer(raw[(index + 3)...closing], 16)].pack("U")
            index = closing + 1
          elsif escape == "u"
            hex = raw[index + 2, 4].to_s
            raise ArgumentError, "invalid \\u escape" unless hex.match?(/\A[0-9a-fA-F]{4}\z/)

            output << [Integer(hex, 16)].pack("U")
            index += 6
          elsif escape.match?(/[0-7]/)
            octal = raw[index + 1, 3].to_s[/\A[0-7]{1,3}/]
            output << [Integer(octal, 8)].pack("C")
            index += 1 + octal.length
          elsif escape == "\n"
            index += 2
          else
            raise ArgumentError, "unsupported Ruby string escape \\#{escape}"
          end
        end
        output
      end

      def method_call(node)
        call = node.first == :method_add_arg ? node.fetch(1) : node
        raw_arguments = node.first == :method_add_arg ? raw_argument_values(node.fetch(2)) : []
        return nil unless call.is_a?(Array) && call.first == :call

        receiver_node = call.fetch(1)
        method_token = call.fetch(3)
        return nil unless method_token.is_a?(Array) && method_token.first == :@ident

        method_name = method_token.fetch(1)
        receiver = expression(receiver_node)
        case method_name
        when "new"
          return nil unless constant_name(receiver_node) == "Set"

          set_literal(raw_arguments)
        when "include?"
          arguments = raw_arguments.map { |value| expression(value) }
          return nil unless receiver && arguments.length == 1 && !arguments.first.nil?

          PE::Contains.new(receiver, arguments.fetch(0))
        when "size"
          return nil unless receiver && raw_arguments.empty?

          PE::Size.new(receiver)
        end
      end

      def constant_name(node)
        node = unwrap_paren(node)
        return nil unless node.is_a?(Array) && node.first == :var_ref

        token = node.fetch(1)
        token.is_a?(Array) && token.first == :@const ? token.fetch(1) : nil
      end

      def raw_argument_values(node)
        return [] unless node.is_a?(Array)

        args = case node.first
               when :arg_paren then node.fetch(1)
               when :args_add_block then node
               end
        return [] unless args.is_a?(Array) && args.first == :args_add_block

        values = args.fetch(1)
        values.is_a?(Array) ? values : []
      end

      def set_literal(arguments)
        return nil unless arguments.length == 1

        array = arguments.first
        elements = array.is_a?(Array) && array.first == :array ? array.fetch(1) : nil
        elements = [] if elements.nil? && array.is_a?(Array) && array.first == :array
        return nil unless elements.is_a?(Array)

        PE::SetLiteral.new(elements.map { |element| expression(element) })
      end
    end


    def capture(argv, timeout_seconds)
      output, status = Timeout.timeout(timeout_seconds) { Open3.capture2e(*argv) }
      { "output" => output, "status" => status, "timed_out" => false }
    rescue Timeout::Error
      { "output" => "", "status" => nil, "timed_out" => true }
    end

    # A real Quint differential for the finite domain. The generated artifact
    # is fed to the vendored Quint CLI (`quint typecheck` + `quint test`); a row
    # that fails its assertion is a disagreement with the canonical evaluator.
    # Every row test must actually run; a passing exit status with zero row
    # tests is an evaluator error, not agreement.
    module QUINT
      module_function

      def run(expression, rows, expected, executable:, timeout_seconds: PolicyExpressionBackends::DEFAULT_TIMEOUT_SECONDS)
        unless expected.all? { |value| value == true || value == false }
          return { "status" => "unsupported",
                   "detail" => "real Quint differential currently covers Bool-valued expressions only" }
        end
        return { "status" => "evaluator_error", "detail" => "empty Quint row set" } if rows.empty?

        version = PolicyExpressionBackends.capture([executable, "--version"], timeout_seconds)
        return { "status" => "timeout", "detail" => "quint --version timed out" } if version.fetch("timed_out")
        unless version.fetch("status").success?
          return { "status" => "unavailable",
                   "detail" => "quint --version failed: #{version.fetch('output').lines.first(4).join.strip}" }
        end
        tool_version = version.fetch("output").lines.first.to_s.strip

        Dir.mktmpdir("policy-quint") do |directory|
          path = File.join(directory, "policy.qnt")
          File.write(path, module_source(expression, rows, expected))

          type = PolicyExpressionBackends.capture([executable, "typecheck", path], timeout_seconds)
          if type.fetch("timed_out")
            return { "status" => "timeout", "tool_version" => tool_version, "detail" => "quint typecheck timed out" }
          end
          unless type.fetch("status").success?
            return { "status" => "unsupported", "tool_version" => tool_version,
                     "detail" => type.fetch("output").lines.first(12).join.strip }
          end

          test = PolicyExpressionBackends.capture(
            [executable, "test", path, "--main", "main", "--match", "Test$", "--seed", "1"], timeout_seconds
          )
          if test.fetch("timed_out")
            return { "status" => "timeout", "tool_version" => tool_version, "detail" => "quint test timed out" }
          end

          output = test.fetch("output")
          passed = output.scan(/ok row(\d+)Test passed/).flatten.map { |index| Integer(index, 10) }
          failed = output.scan(/\d+\) row(\d+)Test failed/).flatten.map { |index| Integer(index, 10) }
          observed = (passed + failed).sort
          expected_indices = (0...rows.length).to_a
          unless observed == expected_indices
            return { "status" => "evaluator_error", "tool_version" => tool_version,
                     "detail" => "expected Quint row tests #{expected_indices.inspect}, observed #{observed.inspect}: " \
                                 "#{output.lines.first(12).join.strip}" }
          end

          failures = failed.uniq.sort
          if !test.fetch("status").success? && failures.empty?
            return { "status" => "evaluator_error", "tool_version" => tool_version,
                     "detail" => output.lines.grep(/Error/).first(6).join.strip }
          end

          results = expected.each_with_index.map do |value, index|
            failures.include?(index) ? !value : value
          end
          { "status" => failures.empty? ? "consistent" : "disagree",
            "tool_version" => tool_version,
            "results" => results, "disagreements" => failures,
            "executed_rows" => rows.length,
            "detail" => output.lines.first(20).join.strip }
        end
      rescue SystemCallError => error
        { "status" => "unavailable", "detail" => "#{error.class}: #{error.message}" }
      rescue ArgumentError => error
        { "status" => "evaluator_error", "detail" => "#{error.class}: #{error.message}" }
      end

      def module_source(expression, rows, expected)
        modules = rows.each_with_index.map do |environment, index|
          definitions = environment.map { |name, value| "  pure val #{name} = #{literal(value)}" }.join("\n")
          "module obs_#{index} {\n#{definitions}\n  pure val result = (#{expression})\n}"
        end
        imports = rows.each_index.map { |index| "  import obs_#{index}" }.join("\n")
        assertions = rows.each_with_index.map do |_environment, index|
          "  val matches_#{index} = (obs_#{index}::result == #{literal(expected.fetch(index))})"
        end.join("\n")
        per_row = rows.each_index.map do |index|
          "  run row#{index}Test = init.then(all { assert(matches_#{index}), step })"
        end.join("\n")
        <<~QUINT
          #{modules.join("\n\n")}

          module main {
          #{imports}
          #{assertions}
            var unused: int
            action init = unused' = 0
            action step = unused' = unused
          #{per_row}
          }
        QUINT
      end

      def literal(value)
        case value
        when true, false then value.to_s
        when Integer then value.to_s
        when String then PE.to_quint(PE::Literal.new(value))
        when Set then "Set(#{value.map { |element| literal(element) }.join(', ')})"
        when Array then "Set(#{value.map { |element| literal(element) }.join(', ')})"
        else raise ArgumentError, "cannot encode #{value.inspect} as a Quint literal"
        end
      end
    end

    # Shared SMT-LIB ground-row differential. Z3 and cvc5 both consume the same
    # script. Each row is a SAT witness for the expected truth value: the
    # row's assignments are asserted together with the serialized expression
    # (or its negation), and `check-sat` decides it. `unsat` is a disagreement;
    # `unknown`, a timeout, an unreadable script, or a missing binary is never
    # treated as agreement.
    module SMTSolver
      module_function

      def run(expression, rows, expected, executable:, solver:, wsl: false, variables: nil, arguments: [],
              timeout_seconds: PolicyExpressionBackends::DEFAULT_TIMEOUT_SECONDS)
        unless expected.all? { |value| value == true || value == false }
          return { "status" => "unsupported",
                   "detail" => "#{solver} differential currently covers Bool-valued expressions only" }
        end
        return { "status" => "evaluator_error", "detail" => "empty #{solver} row set" } if rows.empty?

        version = PolicyExpressionBackends.capture(command(executable, ["--version"], wsl: wsl), timeout_seconds)
        return { "status" => "timeout", "detail" => "#{solver} --version timed out" } if version.fetch("timed_out")
        unless version.fetch("status").success?
          return { "status" => "unavailable",
                   "detail" => "#{solver} --version failed: #{version.fetch('output').lines.first(4).join.strip}" }
        end
        tool_version = version.fetch("output").lines.first.to_s.strip

        Dir.mktmpdir("policy-#{solver}") do |directory|
          path = File.join(directory, "policy.smt2")
          File.write(path, script(expression, rows, expected, variables: variables))
          result = PolicyExpressionBackends.capture(
            command(executable, [*arguments, solver_path(path, wsl: wsl)], wsl: wsl), timeout_seconds
          )
          return { "status" => "timeout", "tool_version" => tool_version, "detail" => "#{solver} timed out" } if result.fetch("timed_out")
          unless result.fetch("status").success?
            return { "status" => "evaluator_error", "tool_version" => tool_version,
                     "detail" => result.fetch("output").lines.first(12).join.strip }
          end

          output = result.fetch("output")
          verdicts = output.lines.map(&:strip).select { |line| %w[sat unsat unknown].include?(line) }
          unless verdicts.length == rows.length
            return { "status" => "evaluator_error", "tool_version" => tool_version,
                     "detail" => "expected #{rows.length} solver verdicts, got #{verdicts.length}" }
          end
          if verdicts.include?("unknown")
            return { "status" => "unknown", "tool_version" => tool_version,
                     "detail" => "#{solver} returned unknown for a finite row" }
          end

          failures = rows.each_index.select { |index| verdicts.fetch(index) != "sat" }.sort
          results = failures.empty? ? expected : expected.each_with_index.map { |value, index| failures.include?(index) ? !value : value }
          { "status" => failures.empty? ? "consistent" : "disagree",
            "tool_version" => tool_version,
            "results" => results, "disagreements" => failures,
            "executed_rows" => rows.length,
            "detail" => output.lines.first(12).join.strip }
        end
      rescue SystemCallError => error
        { "status" => "unavailable", "detail" => "#{error.class}: #{error.message}" }
      rescue ArgumentError => error
        { "status" => "evaluator_error", "detail" => "#{error.class}: #{error.message}" }
      end

      def command(executable, arguments, wsl:)
        wsl ? ["wsl", "-e", executable, *arguments] : [executable, *arguments]
      end

      def solver_path(path, wsl:)
        return path unless wsl

        expanded = File.expand_path(path)
        drive = expanded[0].downcase
        "/mnt/#{drive}/#{expanded[3..].to_s.tr('\\', '/')}"
      end

      def script(expression, rows, expected, variables: nil)
        names = variables || rows.flat_map(&:keys).uniq
        declarations = names.map do |name|
          sorts = rows.map { |row| sort_of(row.fetch(name)) }.uniq
          raise ArgumentError, "inconsistent sorts for #{name}" unless sorts.length == 1

          "(declare-const #{name} #{sorts.fetch(0)})"
        end
        checks = rows.each_with_index.map do |environment, index|
          assignments = environment.select { |name, _value| names.include?(name) }
                                  .map { |name, value| "  (assert (= #{name} #{literal(value)}))" }.join("\n")
          assertion = expected.fetch(index) ? "  (assert #{expression})" : "  (assert (not #{expression}))"
          "(push 1)\n#{assignments}\n#{assertion}\n(check-sat)\n(pop 1)"
        end
        (["(set-logic ALL)"] + declarations + checks).join("\n") + "\n"
      end

      def sort_of(value)
        case value
        when true, false then "Bool"
        when Integer then "Int"
        when String then "String"
        when Array then "Set"
        else raise ArgumentError, "cannot encode #{value.inspect} for an SMT solver"
        end
      end

      def literal(value)
        case value
        when true, false then value.to_s
        when Integer then value.to_s
        when String then PolicyExpressionBackends.smt_string(value)
        else raise ArgumentError, "cannot encode #{value.inspect} as an SMT literal"
        end
      end
    end

    module Z3
      module_function

      def run(expression, rows, expected, executable:, variables: nil,
              timeout_seconds: PolicyExpressionBackends::DEFAULT_TIMEOUT_SECONDS)
        SMTSolver.run(expression, rows, expected, executable: executable, solver: "z3", wsl: false,
                      timeout_seconds: timeout_seconds, variables: variables)
      end

      def script(expression, rows, expected, variables: nil)
        SMTSolver.script(expression, rows, expected, variables: variables)
      end

      def sort_of(value) = SMTSolver.sort_of(value)
      def literal(value) = SMTSolver.literal(value)
    end

    module CVC5
      module_function

      def run(expression, rows, expected, executable:, variables: nil,
              timeout_seconds: PolicyExpressionBackends::DEFAULT_TIMEOUT_SECONDS)
        SMTSolver.run(expression, rows, expected, executable: executable, solver: "cvc5",
                      wsl: wsl_executable?(executable), arguments: ["--incremental"],
                      timeout_seconds: timeout_seconds, variables: variables)
      end

      def wsl_executable?(executable)
        Gem.win_platform? && executable.start_with?("/")
      end
    end

    # Unbounded scalar equivalence with a real SMT solver. This is deliberately
    # separate from the finite-row check: `unsat` here is a universal statement
    # over the declared Int/String theory, and a SAT model is re-evaluated by
    # the canonical evaluator before it is accepted as a difference witness.
    def smt_equivalence(left_source, right_source, types:, executable: nil, timeout_seconds: DEFAULT_TIMEOUT_SECONDS)
      left = PE.parse(left_source)
      right = PE.parse(right_source)
      variables = (PE.variables(left) | PE.variables(right)).uniq.sort
      declared = types.transform_keys(&:to_s)
      unknown = variables.reject { |name| declared.key?(name) }
      return { "status" => "unsupported", "reason" => "types are missing for: #{unknown.join(', ')}" } unless unknown.empty?

      variable_types = variables.to_h { |name| [name, TYPING.expr_type(declared.fetch(name))] }
      if variables.any? { |name| variable_types.fetch(name).nil? || TYPING.set_type?(variable_types.fetch(name)) }
        return { "status" => "unsupported", "reason" => "the unbounded scalar theory only covers Bool/Int/String variables" }
      end

      left_smt = begin
        to_smt(left)
      rescue UnsupportedForSMT => error
        return { "status" => "unsupported", "reason" => error.message }
      end
      right_smt = begin
        to_smt(right)
      rescue UnsupportedForSMT => error
        return { "status" => "unsupported", "reason" => error.message }
      end
      return { "status" => "unsupported", "reason" => "no executable was supplied" } if executable.nil?

      script = smt_equivalence_script(left_smt, right_smt, variable_types)
      script_sha = sha256(script)
      run = capture_stdin([executable, "-in"], script, timeout_seconds)
      return { "status" => "timeout", "reason" => "SMT equivalence check timed out", "script_sha256" => script_sha } if run.fetch("timed_out")
      unless run.fetch("status").success?
        return { "status" => "solver_unavailable", "reason" => "#{executable} failed: #{run.fetch('output').lines.first(4).join.strip}",
                 "script_sha256" => script_sha }
      end

      verdict = run.fetch("output").lines.map(&:strip).find { |line| %w[sat unsat unknown].include?(line) }
      base = {
        "kind" => "rails_formal_smt_equivalence",
        "left" => left_source, "right" => right_source,
        "theory" => %w[Bool Int String], "domain" => "unbounded scalar values (no finite row restriction)",
        "assumptions" => [
          "SMT-LIB Bool/Int/String theory semantics",
          "no quantifiers and no finite-domain restriction",
          "solver soundness and the absence of unknown/timeout"
        ],
        "trust_boundary" => "UNSAT is relative to the named theory and solver; this is not a proof of Z3's implementation or of MRI/Quint.",
        "script_sha256" => script_sha,
        "variables" => variable_types.transform_values(&:to_s)
      }
      case verdict
      when "unsat"
        certificate = smt_proof_certificate(left_smt, right_smt, variable_types, executable, timeout_seconds)
        base.merge("status" => "equivalent_over_unbounded_scalar_theory", "certificate" => certificate)
      when "sat"
        model_output = smt_model(left_smt, right_smt, variable_types, executable, timeout_seconds)
        model = decode_smt_model(model_output.fetch("output"))
        recheck = verify_smt_witness(left, right, model)
        base.merge("status" => recheck.fetch("status") == "verified" ? "distinguishable" : "witness_unverified",
                   "witness" => model, "witness_recheck" => recheck)
      when "unknown"
        base.merge("status" => "unknown", "detail" => run.fetch("output").lines.first(5).join.strip)
      else
        base.merge("status" => "solver_error", "detail" => run.fetch("output").lines.first(5).join.strip)
      end
    rescue SystemCallError => error
      { "status" => "solver_unavailable", "reason" => "#{error.class}: #{error.message}" }
    rescue ArgumentError => error
      { "status" => "solver_error", "reason" => "#{error.class}: #{error.message}" }
    end

    def smt_equivalence_script(left_smt, right_smt, variable_types, proof: false, model: false)
      declarations = variable_types.map { |name, type| "(declare-const #{name} #{smt_sort(type)})" }
      commands = []
      commands << "(set-option :produce-proofs true)" if proof
      commands << "(set-logic ALL)"
      commands.concat(declarations)
      commands << "(assert (not (= #{left_smt} #{right_smt})))"
      commands << "(check-sat)"
      commands << "(get-proof)" if proof
      commands << "(get-model)" if model
      commands.join("\n") + "\n"
    end

    def smt_sort(type)
      case type
      when :bool then "Bool"
      when :int then "Int"
      when :str then "String"
      else raise ArgumentError, "unsupported SMT sort for #{type.inspect}"
      end
    end

    def smt_proof_certificate(left_smt, right_smt, variable_types, executable, timeout_seconds)
      script = smt_equivalence_script(left_smt, right_smt, variable_types, proof: true)
      run = capture_stdin([executable, "-in"], script, timeout_seconds)
      output = run.fetch("output")
      body = output.sub(/\A.*?unsat\s*/m, "")
      well_formed = body.include?("(proof") && !body.match?(/^\(error/)
      {
        "kind" => "z3_unsat_proof",
        "status" => well_formed ? "present" : "unavailable",
        "sha256" => sha256(body),
        "well_formed" => well_formed,
        "independently_verified" => false,
        "trust_boundary" => "The proof is produced by the same solver; no external proof checker was run."
      }
    end

    def smt_model(left_smt, right_smt, variable_types, executable, timeout_seconds)
      script = smt_equivalence_script(left_smt, right_smt, variable_types, model: true)
      capture_stdin([executable, "-in"], script, timeout_seconds)
    end

    def capture_stdin(argv, input, timeout_seconds)
      output, status = Timeout.timeout(timeout_seconds) { Open3.capture2e(*argv, stdin_data: input) }
      { "output" => output, "status" => status, "timed_out" => false }
    rescue Timeout::Error
      { "output" => "", "status" => nil, "timed_out" => true }
    end

    def decode_smt_model(output)
      start = output.index("(model") || output.index("(")
      return {} unless start

      tokens = SMT.tokenize(output[start..])
      model, = SMT.parse(tokens, 0)
      definitions = if model.is_a?(Array) && model.first == "model"
        model.drop(1)
      elsif model.is_a?(Array)
        model
      else
        []
      end
      definitions.each_with_object({}) do |definition, values|
        next unless definition.is_a?(Array) && definition.first == "define-fun"

        name = definition.fetch(1)
        values[name] = smt_model_value(definition.fetch(4))
      end
    rescue ArgumentError, IndexError
      {}
    end

    def smt_model_value(expression)
      case expression
      when Array
        if expression.first == "-" && expression.length == 2
          -Integer(expression.fetch(1), 10)
        else
          raise ArgumentError, "unsupported SMT model value #{expression.inspect}"
        end
      when "true" then true
      when "false" then false
      when /\A-?\d+\z/ then Integer(expression, 10)
      when /\A"/ then SMT.parse_string(expression)
      else expression
      end
    end

    def verify_smt_witness(left, right, model)
      return { "status" => "not_verifiable", "reason" => "the solver model is empty" } if model.empty?

      left_value = PE.evaluate(left, model)
      right_value = PE.evaluate(right, model)
      if left_value != right_value
        { "status" => "verified", "left_value" => left_value, "right_value" => right_value }
      else
        { "status" => "failed", "reason" => "canonical evaluation gives the same value",
          "left_value" => left_value, "right_value" => right_value }
      end
    rescue PE::EvaluationError, PE::UnsupportedSyntax => error
      { "status" => "not_verifiable", "reason" => "#{error.class}: #{error.message}" }
    end

    def ruby_lambda(node, variables)
      variables.each { |name| ruby_identifier!(name) }
      raise ArgumentError, "duplicate parameter" unless variables.uniq == variables
      missing = PE.variables(node) - variables
      raise PE::UnboundVariable, "unbound variable(s): #{missing.join(', ')}" unless missing.empty?
      names = variables.join(", ")
      source = "->(#{names}) { #{to_ruby(node)} }"
      [evaluate_generated_ruby(source, node, variables), source]
    end

    def evaluate_generated_ruby(source, node, variables)
      readback = RubyReadback.read(source)
      unless canonical_ast_key(readback) == canonical_ast_key(node) && RubyReadback.parameters(source) == variables
        raise PE::EvaluationError, "generated Ruby artifact failed strict readback validation"
      end
      TOPLEVEL_BINDING.eval(source, "(trusted generated Ruby artifact)", 1) # rubocop:disable Security/Eval
    end

    def evaluate_ruby_ast(node, environment)
      case node
      in PE::Variable(name) then environment.fetch(name)
      in PE::Literal(value) then value
      in PE::SetLiteral(elements) then Set.new(elements.map { evaluate_ruby_ast(_1, environment) })
      in PE::Not(operand) then !evaluate_ruby_ast(operand, environment)
      in PE::And(left, right) then evaluate_ruby_ast(left, environment) && evaluate_ruby_ast(right, environment)
      in PE::Or(left, right) then evaluate_ruby_ast(left, environment) || evaluate_ruby_ast(right, environment)
      in PE::Compare(operator, left, right)
        lhs = evaluate_ruby_ast(left, environment)
        rhs = evaluate_ruby_ast(right, environment)
        { "==" => -> { lhs == rhs }, "!=" => -> { lhs != rhs }, ">" => -> { lhs > rhs },
          ">=" => -> { lhs >= rhs }, "<" => -> { lhs < rhs }, "<=" => -> { lhs <= rhs } }.fetch(operator).call
      in PE::Contains(collection, element) then evaluate_ruby_ast(collection, environment).include?(evaluate_ruby_ast(element, environment))
      in PE::Size(collection) then evaluate_ruby_ast(collection, environment).size
      end
    end

    def safe_ruby_evaluator(node, variables)
      ->(*arguments) { evaluate_ruby_ast(node, variables.zip(arguments).to_h) }
    end

    # Validate a policy expression over a finite, typed domain.
    #
    # `scope: :full` requires Ruby, JSON, SMT, Quint, real Quint, and real Z3.
    # `scope: :internal` requires only the in-process backends. When scope is
    # omitted, both real executables present means full scope; otherwise the
    # supplied real tools become required but the result is still partial.
    # `required_backends:` overrides the scope's required list explicitly.
    SEMANTIC_SCOPE = {
      "canonical_ir" => {
        "constructs" => %w[variable true false integer string set not and or == != > >= < <= contains size],
        "value_types" => {
          "bool" => "true / false only",
          "int" => "mathematical Ruby Integer; no overflow model",
          "str" => "UTF-8 Ruby String; equality is exact codepoint sequence",
          "set" => "int/str/bool set represented in Ruby as Set and in Lean as List"
        },
        "set_equality" => "extensional: order and duplicates are not observable; size counts distinct elements",
        "empty_set" => "Set() has no intrinsic element type; the surrounding comparison or contains supplies it; otherwise typing fails",
        "short_circuit" => "and/or evaluate left-to-right and do not evaluate a short-circuited unbound operand",
        "unbound" => "the canonical evaluator raises UnboundVariable; it never treats a missing value as false",
        "integer" => "division or modulo by zero is an EvaluationError; ordering comparisons are Int-only",
        "string" => "string ordering is outside the typed fragment; only == and != are defined"
      },
      "backends" => {
        "ruby" => {
          "target" => "Ruby lambda source",
          "supported" => "all canonical constructs",
          "values" => "Ruby bool/Integer/String/Set",
          "readback" => "Ripper sexp -> canonical AST"
        },
        "json" => {
          "target" => "JSON AST document",
          "supported" => "all canonical constructs",
          "values" => "JSON bool/number/string/array",
          "readback" => "from_json(to_json(node))"
        },
        "quint" => {
          "target" => "Quint expression source",
          "supported" => "all canonical constructs, with Quint string escaping",
          "values" => "Quint bool/int/str/Set",
          "readback" => "this repository's PolicyExpression parser"
        },
        "smt" => {
          "target" => "scalar SMT-LIB prefix fragment",
          "supported" => "variables, bool/int/str literals, not/and/or, ==/!=/</<=/>/>=, Int ordering",
          "unsupported" => "contains, size, set literals (set membership is outside the scalar fragment)",
          "values" => "SMT Bool/Int/String",
          "readback" => "the prefix reader in this module"
        },
        "lean" => {
          "target" => "Rails.PolicyExpression target AST via Rails.PolicyTranslation",
          "supported" => "all canonical constructs",
          "values" => "Rails.PolicyExpression.Value",
          "readback" => "untranslate (translate e) = e, proved in Lean"
        }
      },
      "statuses" => {
        "consistent" => "the backend executed every finite row and agreed with the canonical evaluator",
        "disagree" => "the backend produced a concrete row witness against the canonical evaluator",
        "unsupported" => "the target fragment does not encode the construct; this is not a pass",
        "incomplete" => "a required backend did not execute every row, timed out, failed, or was not requested",
        "unknown" => "a solver returned unknown; this is not agreement",
        "timeout" => "an external execution exceeded the wall-clock budget",
        "unavailable" => "a required executable or artifact was absent",
        "structural_match" => "the generated artifact read back to the same canonical AST"
      },
      "trust_boundary" => [
        "Finite-row agreement is not a universal equivalence proof.",
        "SMT UNSAT is relative to the declared theory, unbounded scalar domain, and solver soundness.",
        "Lean theorems constrain the canonical and target definitions, not MRI, Quint's runtime, or Z3's implementation."
      ]
    }.freeze

    def semantics_scope
      JSON.parse(JSON.generate(SEMANTIC_SCOPE))
    end

    # Normalize only syntax-preserving differences introduced by a serializer
    # (for example `!=` printed as `(not (= ...))`) so a readback comparison
    # checks structure rather than spelling.
    def normalize_ast(node)
      case node
      in PE::Not(PE::Compare("==", left, right))
        PE::Compare.new("!=", normalize_ast(left), normalize_ast(right))
      in PE::Not(PE::Not(operand)) then normalize_ast(operand)
      in PE::Not(operand) then PE::Not.new(normalize_ast(operand))
      in PE::And(left, right) then PE::And.new(normalize_ast(left), normalize_ast(right))
      in PE::Or(left, right) then PE::Or.new(normalize_ast(left), normalize_ast(right))
      in PE::Compare(operator, left, right)
        PE::Compare.new(operator, normalize_ast(left), normalize_ast(right))
      in PE::Contains(collection, element)
        PE::Contains.new(normalize_ast(collection), normalize_ast(element))
      in PE::Size(collection) then PE::Size.new(normalize_ast(collection))
      in PE::SetLiteral(elements)
        canonical = elements.map { normalize_ast(_1) }
                            .uniq { |element| JSON.generate(canonical_json(to_json(element))) }
                            .sort_by { |element| JSON.generate(canonical_json(to_json(element))) }
        PE::SetLiteral.new(canonical)
      else node
      end
    end

    def canonical_ast_key(node)
      JSON.generate(canonical_json(to_json(normalize_ast(node))))
    end

    def readback_entry(name, node, artifact, supported: true, reason: nil)
      unless supported
        return { "backend" => name, "status" => "unsupported", "reason" => reason,
                 "artifact_sha256" => sha256(artifact), "canonical_sha256" => sha256(canonical_ast_key(node)) }
      end

      readback = yield
      if readback.nil?
        return { "backend" => name, "status" => "readback_error", "reason" => "reader returned nil",
                 "artifact_sha256" => sha256(artifact), "canonical_sha256" => sha256(canonical_ast_key(node)) }
      end

      readback_key = canonical_ast_key(readback)
      {
        "backend" => name,
        "status" => readback_key == canonical_ast_key(node) ? "structural_match" : "mismatch",
        "artifact_sha256" => sha256(artifact),
        "canonical_sha256" => sha256(canonical_ast_key(node)),
        "readback_sha256" => sha256(readback_key)
      }
    rescue StandardError => error
      { "backend" => name, "status" => "readback_error", "reason" => "#{error.class}: #{error.message}",
        "artifact_sha256" => sha256(artifact), "canonical_sha256" => sha256(canonical_ast_key(node)) }
    end

    def readback_report(node, generated_ruby:, generated_smt:, generated_quint:, smt_supported:)
      json_artifact = JSON.generate(canonical_json(to_json(node)))
      {
        "ruby" => readback_entry("ruby", node, generated_ruby) { RubyReadback.read(generated_ruby) },
        "json" => readback_entry("json", node, json_artifact) do
          from_json(JSON.parse(json_artifact))
        end,
        "quint" => readback_entry("quint", node, generated_quint) { PE.parse(generated_quint) },
        "smt" => readback_entry("smt", node, generated_smt, supported: smt_supported,
                               reason: generated_smt.to_s) { SMT.read(generated_smt) }
      }
    end

    def validate(source, variables:, domains:, types: {}, scope: nil, required_backends: nil,
                 ruby_source: nil, smt_source: nil, quint_source: nil,
                 quint_executable: nil, z3_executable: nil, cvc5_executable: nil,
                 timeout_seconds: DEFAULT_TIMEOUT_SECONDS)
      rows = []
      variables = Array(variables)
      domains = domains || {}
      types = types || {}

      node = PE.parse(source)
      raise ArgumentError, "domains must be an object" unless domains.is_a?(Hash)
      raise ArgumentError, "types must be an object" unless types.is_a?(Hash)
      raise ArgumentError, "domains are missing variables" unless variables.all? { |name| domains.key?(name) }

      empty = variables.select { |name| !domains[name].is_a?(Array) || domains[name].empty? }
      raise PE::EvaluationError, "empty or invalid domain for: #{empty.join(', ')}" unless empty.empty?

      validate_types!(variables, domains, types)
      used_variables = PE.variables(node)
      reserved = used_variables.select { |name| PE.reserved_identifier?(name) }
      raise PE::EvaluationError, "reserved identifier(s): #{reserved.join(', ')}" unless reserved.empty?

      missing = used_variables - variables
      raise PE::UnboundVariable, "unbound variable(s): #{missing.join(', ')}" unless missing.empty?

      variable_types = resolve_variable_types!(variables, domains, types)
      expression_type = TYPING.type_of(node, variable_types)
      unless expression_type == :bool
        raise PE::TypeMismatch,
              "policy expression is not a well-typed Bool (inferred #{expression_type.inspect})"
      end

      rows = cartesian(variables, domains)
      raise PE::EvaluationError, "empty evaluation domain" if rows.empty?

      required, scope_name = resolve_required_backends(
        scope: scope, required_backends: required_backends,
        quint_executable: quint_executable, z3_executable: z3_executable, cvc5_executable: cvc5_executable
      )
      optional = BACKEND_ORDER.select do |name|
        !required.include?(name) &&
          (INTERNAL_BACKENDS.include?(name) ||
           execution_requested?(name, quint_executable, z3_executable, cvc5_executable))
      end

      ruby_artifact_error = nil
      ruby_execution_kind = ruby_source ? "interpreted_override" : "internal_generated_execution"
      lambda, generated_ruby = if ruby_source
        begin
          readback = RubyReadback.read(ruby_source)
          ruby_parameters = RubyReadback.parameters(ruby_source)
          raise ArgumentError, "Ruby artifact variable order does not match" unless ruby_parameters == variables
          [safe_ruby_evaluator(readback, variables), ruby_source]
        rescue StandardError => error
          ruby_artifact_error = "ruby artifact could not be safely read: #{error.message}; source: #{ruby_source.to_s.lines.first(3).join.strip[0, 240].inspect}"
          ruby_execution_kind = "rejected"
          [nil, ruby_source]
        end
      else
        ruby_lambda(node, variables)
      end
      unless ruby_artifact_error || ruby_source || lambda.arity == variables.length
        raise PE::EvaluationError,
              "ruby artifact arity #{lambda.respond_to?(:arity) ? lambda.arity : 'unknown'} does not match #{variables.length} variables"
      end

      smt_supported = false
      serialized_smt = nil
      if smt_source
        smt_supported = true
      elsif scalar_smt_types?(used_variables, variable_types)
        begin
          serialized_smt = to_smt(node)
          smt_supported = true
        rescue UnsupportedForSMT
          smt_supported = false
        end
      end
      generated_smt = if smt_source
        smt_source
      elsif serialized_smt
        serialized_smt
      else
        begin
          to_smt(node)
        rescue UnsupportedForSMT => error
          error.message
        end
      end

      # The Quint artifact is a second serialization of the same source. It is
      # parsed and evaluated by the independent PolicyExpression parser rather
      # than being trusted as generated text, so a mutated artifact produces a
      # witness instead of a false pass.
      generated_quint = quint_source || PE.to_quint(node)
      quint_node = begin
        PE.parse(generated_quint)
      rescue PE::UnsupportedSyntax, PE::EvaluationError => error
        raise PE::EvaluationError, "quint artifact could not be parsed: #{error.message}"
      end

      canonical_values = rows.map { |environment| evaluate_canonical(node, environment, variable_types) }
      unless canonical_values.all? { |value| value == true || value == false }
        raise PE::EvaluationError,
              "policy expression must evaluate to Bool, got #{canonical_values.find { |value| value != true && value != false }.inspect}"
      end

      quint_execution = if quint_executable
        QUINT.run(generated_quint, rows, canonical_values, executable: quint_executable,
                  timeout_seconds: timeout_seconds)
      else
        { "status" => "not_requested" }
      end
      z3_execution = if z3_executable
        if smt_supported
          Z3.run(generated_smt, rows, canonical_values, executable: z3_executable,
                 variables: used_variables, timeout_seconds: timeout_seconds)
        else
          { "status" => "unsupported", "detail" => "SMT serialization rejected the expression" }
        end
      else
        { "status" => "not_requested" }
      end
      cvc5_execution = if cvc5_executable
        if smt_supported
          CVC5.run(generated_smt, rows, canonical_values, executable: cvc5_executable,
                   variables: used_variables, timeout_seconds: timeout_seconds)
        else
          { "status" => "unsupported", "detail" => "SMT serialization rejected the expression" }
        end
      else
        { "status" => "not_requested" }
      end

      backend_executions = local_executions(
        node, variables, variable_types, rows, lambda, ruby_execution_kind,
        generated_ruby, generated_smt, generated_quint, quint_node, smt_supported
      )
      if ruby_artifact_error
        backend_executions["ruby"] = { "status" => "error", "values" => Array.new(rows.length),
                                       "errors" => [{ "row" => 0, "error" => ruby_artifact_error }],
                                       "tool_version" => RUBY_VERSION, "artifact_sha256" => sha256(generated_ruby),
                                       "detail" => ruby_artifact_error, "execution_kind" => ruby_execution_kind }
      end
      backend_executions["quint_executed"] = execution_backend(quint_execution, generated_quint)
      backend_executions["smt_executed"] = execution_backend(z3_execution, generated_smt)
      backend_executions["smt_cvc5_executed"] = execution_backend(cvc5_execution, generated_smt)

      witnesses, backend_counts, mismatch_counts, witness_backends = compare_backends(
        rows, canonical_values, backend_executions
      )

      outcomes = backend_executions.to_h { |name, execution| [name, backend_outcome(execution, rows.length)] }
      malformed = outcomes.select { |_name, outcome| %w[missing_witness missing_result].include?(outcome) }
      required_incomplete = required.reject { |name| outcomes.fetch(name) == "consistent" }
      claimed_without_witness = outcomes.select do |name, outcome|
        outcome == "disagree" && !witness_backends.include?(name)
      end
      readbacks = readback_report(
        node, generated_ruby: generated_ruby, generated_smt: generated_smt,
        generated_quint: generated_quint, smt_supported: smt_supported
      )
      readback_failures = readbacks.select { |_name, row| %w[mismatch readback_error].include?(row.fetch("status")) }

      status = if !witnesses.empty?
        "disagree"
      elsif !malformed.empty? || !claimed_without_witness.empty? || !required_incomplete.empty? || !readback_failures.empty?
        "incomplete"
      elsif full_scope?(required)
        "translation_validated"
      else
        "partial_validated"
      end

      failure_class = if status == "incomplete"
        if backend_executions.values.any? { |execution| execution.fetch("status") == "error" }
          "evaluation_error"
        elsif !readback_failures.empty?
          "readback_mismatch"
        elsif !malformed.empty? || !claimed_without_witness.empty?
          "missing_witness"
        else
          "incomplete_backends"
        end
      end
      error = if status == "incomplete"
        details = required_incomplete.map { |name| "#{name}=#{outcomes.fetch(name)}" }
        details += claimed_without_witness.map { |name, outcome| "#{name}=#{outcome} without a row witness" }
        details += malformed.map { |name, outcome| "#{name}=#{outcome}" }
        details += readback_failures.map { |name, row| "#{name}=#{row.fetch('status')}" }
        "required backend(s) or readback(s) did not complete: #{details.uniq.join(', ')}"
      end

      backend_report = backend_executions.to_h do |name, execution|
        [name, backend_report_entry(name, execution, rows.length, required, outcomes, backend_counts, mismatch_counts)]
      end
      backend_report["lean"] = lean_report_entry

      artifacts = {
        "ruby" => { "sha256" => sha256(generated_ruby), "override" => !ruby_source.nil? },
        "smt" => { "sha256" => sha256(generated_smt), "override" => !smt_source.nil?, "supported" => smt_supported },
        "quint" => { "sha256" => sha256(generated_quint), "override" => !quint_source.nil? }
      }
      readbacks = readback_report(
        node, generated_ruby: generated_ruby, generated_smt: generated_smt,
        generated_quint: generated_quint, smt_supported: smt_supported
      )
      readback_failures = readbacks.select { |_name, row| %w[mismatch readback_error].include?(row.fetch("status")) }
      backend_coverage = BACKEND_ORDER.to_h do |name|
        execution = backend_executions.fetch(name)
        outcome = outcomes.fetch(name)
        compared = compared_rows(execution)
        [name, {
          "required" => required.include?(name),
          "rows" => rows.length,
          "executed_rows" => %w[executed consistent disagree].include?(outcome) ? compared : 0,
          "failed_rows" => outcome == "disagree" ? Array(execution["disagreements"]).length : 0,
          "not_run" => %w[not_requested not_in_scope].include?(execution.fetch("status")),
          "unsupported" => execution.fetch("status") == "unsupported",
          "outcome" => outcome
        }]
      end
      backend_coverage["lean"] = {
        "required" => false, "rows" => rows.length, "executed_rows" => 0, "failed_rows" => 0,
        "not_run" => true, "unsupported" => false, "outcome" => "not_in_scope"
      }

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_policy_translation_validation",
        "expression" => source,
        "ast" => to_json(node),
        "variables" => variables,
        "types" => variable_types.transform_values(&:to_s),
        "ruby" => generated_ruby,
        "smt" => generated_smt,
        "quint" => generated_quint,
        "quint_execution" => quint_execution,
        "smt_execution" => z3_execution,
        "cvc5_execution" => cvc5_execution,
        "domain_size" => rows.length,
        "backend_matches" => backend_counts,
        "backend_mismatches" => mismatch_counts,
        "backend_status" => backend_executions.transform_values { |execution| execution.fetch("status") }
                                              .merge("lean" => "not_in_scope"),
        "backend_report" => backend_report,
        "validation_scope" => {
          "name" => scope_name,
          "required_backends" => required,
          "optional_backends" => optional,
          "full_translation" => full_scope?(required),
          "lean" => "separate_validation"
        },
        "tool_versions" => tool_versions(quint_execution, z3_execution, cvc5_execution),
        "input_sha256" => sha256(canonical_json("expression" => source, "variables" => variables, "domains" => domains, "types" => types)),
        "artifacts" => artifacts,
        "readbacks" => readbacks,
        "semantic_scope" => semantics_scope,
        "coverage" => {
          "domain_rows" => rows.length,
          "required_backend_rows" => rows.length * required.length,
          "compared_required_rows" => required.sum { |name| compared_rows(backend_executions.fetch(name)) },
          "backends" => backend_coverage,
          "readbacks_complete" => readback_failures.empty?,
          "complete" => status == "translation_validated"
        },
        "witness_count" => witnesses.length,
        "witnesses" => witnesses.first(MAX_WITNESSES),
        "status" => status,
        "complete" => status == "translation_validated",
        "failure_class" => failure_class,
        "error" => error,
        "limitations" => [
          "Validation is exhaustive over the supplied finite domains, not a theorem over all values.",
          "`translation_validated` requires full scope: Ruby, JSON, SMT serialization, Quint, real Quint, and real Z3 all executed every row and agreed.",
          "The SMT entry is a ground-row SAT check for the scalar fragment. It is a finite difference check, not a universal equivalence proof or UNSAT certificate.",
          "Artifact readback checks structure (`Ripper`/parser/prefix reader) but is not a proof of the serializer or of MRI/Quint/Z3 execution.",
          "The Quint entry is parsed by this repository's parser; when quint_executable is supplied the artifact is additionally typechecked and tested with the real Quint CLI.",
          "Set membership/size are rejected by the local SMT serializer and make a full-scope report incomplete.",
          "Lean semantics are validated separately by test/policy_expression_lean_semantics_test.rb and Rails.PolicyTranslation; they are not part of this report's full scope."
        ].compact
      }
    rescue PE::UnsupportedSyntax, PE::EvaluationError => error
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_policy_translation_validation",
        "expression" => source,
        "status" => "incomplete",
        "complete" => false,
        "failure_class" => failure_class(error),
        "error" => "#{error.class}: #{error.message}",
        "domain_size" => rows.length,
        "witness_count" => 0,
        "witnesses" => [],
        "limitations" => ["The expression or its validation domain could not be parsed, typed, or evaluated."]
      }
    end

    # A tiny state machine used by validate and by the negative regression
    # tests. It makes the fail-closed rules explicit: a backend that claims a
    # disagreement without a row witness, or a consistency without one result
    # per row, is malformed rather than successful.
    def backend_outcome(execution, row_count)
      status = execution.fetch("status", "unknown").to_s
      values = execution["results"] || execution["values"]
      case status
      when "executed", "consistent"
        return "missing_result" unless values.is_a?(Array) && values.length == row_count
        return "missing_result" if values.any?(&:nil?)

        "consistent"
      when "disagree"
        disagreements = Array(execution["disagreements"])
        return "missing_witness" if disagreements.empty?
        unless disagreements.all? { |index| index.is_a?(Integer) && index >= 0 && index < row_count }
          return "missing_witness"
        end
        return "missing_result" unless values.is_a?(Array) && values.length == row_count

        "disagree"
      else
        status.empty? ? "unknown" : status
      end
    end

    # Distinguishes parser rejection, unbound names, type violations, and other
    # evaluation errors instead of collapsing them into one `incomplete`.
    def failure_class(error)
      case error
      when PE::UnsupportedSyntax then "unsupported_syntax"
      when PE::UnboundVariable then "unbound_variable"
      when PE::TypeMismatch then "type_violation"
      when PE::EvaluationError then "evaluation_error"
      else "invalid_input"
      end
    end

    def validate_types!(variables, domains, types)
      return if types.empty?

      unknown = types.values.uniq.reject { |type| TYPING.expr_type(type) }
      raise PE::TypeMismatch, "unknown variable type(s): #{unknown.map(&:inspect).join(', ')}" unless unknown.empty?

      undeclared = types.keys - variables
      unless undeclared.empty?
        raise PE::TypeMismatch, "types declared for variables outside the domain: #{undeclared.join(', ')}"
      end

      types.each do |name, type|
        declared = TYPING.expr_type(type)
        bad = Array(domains[name]).reject { |value| value_matches_type?(value, declared) }
        next if bad.empty?

        raise PE::TypeMismatch,
              "domain value(s) for #{name} do not match #{type}: #{bad.inspect}"
      end
    end

    def value_matches_type?(value, type)
      case type
      when :int then value.is_a?(Integer)
      when :str then value.is_a?(String)
      when :bool then value == true || value == false
      when :int_set, :str_set, :bool_set
        element_type = TYPING::SET_ELEMENT_TYPE.fetch(type)
        value.is_a?(Array) && value.all? { |element| value_matches_type?(element, element_type) }
      else
        false
      end
    end

    def resolve_variable_types!(variables, domains, types)
      variables.to_h do |name|
        declared = TYPING.expr_type(types[name])
        inferred = TYPING.infer_type(domains[name])
        if declared && inferred && declared != inferred
          raise PE::TypeMismatch, "declared type #{declared} for #{name} conflicts with inferred type #{inferred}"
        end

        type = declared || inferred
        raise PE::TypeMismatch, "cannot infer type for #{name}; supply types:" if type.nil?

        [name, type]
      end
    end

    def resolve_required_backends(scope:, required_backends:, quint_executable:, z3_executable:, cvc5_executable:)
      if required_backends
        list = Array(required_backends).map(&:to_s).uniq
        raise ArgumentError, "required_backends is empty" if list.empty?

        unknown = list - BACKEND_ORDER
        unless unknown.empty?
          raise ArgumentError, "unknown required backend(s): #{unknown.join(', ')} " \
                               "(Lean is validated separately)"
        end
        return [list, "custom"]
      end

      case scope&.to_s
      when "full" then [FULL_REQUIRED_BACKENDS.dup, "full"]
      when "internal" then [INTERNAL_BACKENDS.dup, "internal"]
      when nil
        if quint_executable && z3_executable
          [FULL_REQUIRED_BACKENDS.dup, "full"]
        else
          list = INTERNAL_BACKENDS.dup
          list << "quint_executed" if quint_executable
          list << "smt_executed" if z3_executable
          list << "smt_cvc5_executed" if cvc5_executable
          [list, list == INTERNAL_BACKENDS ? "internal" : "custom"]
        end
      else
        raise ArgumentError, "unknown validation scope #{scope.inspect}; use :internal or :full"
      end
    end

    def execution_requested?(name, quint_executable, z3_executable, cvc5_executable)
      case name
      when "quint_executed" then !quint_executable.nil?
      when "smt_executed" then !z3_executable.nil?
      when "smt_cvc5_executed" then !cvc5_executable.nil?
      else false
      end
    end

    def full_scope?(required)
      (FULL_REQUIRED_BACKENDS - required).empty?
    end

    def cartesian(variables, domains)
      return [{}] if variables.empty?

      head, *tail = variables
      tail_rows = cartesian(tail, domains)
      domains.fetch(head).flat_map { |value| tail_rows.map { |row| row.merge(head => value) } }
    end

    def evaluate_canonical(node, environment, types)
      normalized = environment.to_h do |name, value|
        [name, normalize_value(value, type_for(types, name))]
      end
      PE.evaluate(node, normalized)
    end

    def normalize_value(value, type = nil)
      type = TYPING.expr_type(type) if type.is_a?(String)
      case type
      when :int
        raise PE::TypeMismatch, "expected Integer for declared int, got #{value.inspect}" unless value.is_a?(Integer)
      when :str
        raise PE::TypeMismatch, "expected String for declared str, got #{value.inspect}" unless value.is_a?(String)
      when :bool
        unless value == true || value == false
          raise PE::TypeMismatch, "expected Bool for declared bool, got #{value.inspect}"
        end
      when :int_set, :str_set, :bool_set
        element_type = TYPING::SET_ELEMENT_TYPE.fetch(type)
        raise PE::TypeMismatch, "expected an Array for declared #{type}, got #{value.inspect}" unless value.is_a?(Array)

        bad = value.reject { |element| value_matches_type?(element, element_type) }
        unless bad.empty?
          raise PE::TypeMismatch, "value(s) #{bad.inspect} do not match declared #{type}"
        end

        return Set.new(value)
      when nil
        return Set.new(value) if value.is_a?(Array)

        return value
      else
        raise PE::TypeMismatch, "unknown policy value type #{type.inspect}"
      end
      value
    end

    def type_for(types, name)
      return nil unless types.is_a?(Hash)

      TYPING.expr_type(types[name])
    end

    def scalar_smt_types?(used_variables, variable_types)
      used_variables.none? { |name| TYPING.set_type?(TYPING.expr_type(variable_types[name])) }
    end

    def local_executions(node, variables, variable_types, rows, lambda, ruby_execution_kind,
                         generated_ruby, generated_smt, generated_quint, quint_node, smt_supported)
      ruby_execution = if ruby_execution_kind == "rejected"
        { "status" => "error", "values" => Array.new(rows.length),
          "errors" => [], "tool_version" => RUBY_VERSION,
          "artifact_sha256" => sha256(generated_ruby), "detail" => "Ruby override rejected before execution" }
      else
        ruby_values, ruby_errors = evaluate_rows(rows) do |environment|
          lambda.call(*variables.map { |name| normalize_value(environment.fetch(name), variable_types[name]) })
        end
        local_execution(ruby_values, ruby_errors, generated_ruby)
      end
      smt_values, smt_errors = if smt_supported
        evaluate_rows(rows) { |environment| SMT.evaluate(generated_smt, environment) }
      else
        [[], []]
      end
      quint_values, quint_errors = evaluate_rows(rows) do |environment|
        evaluate_canonical(quint_node, environment, variable_types)
      end
      json_values, json_errors = evaluate_rows(rows) do |environment|
        evaluate_canonical(from_json(to_json(node)), environment, variable_types)
      end

      {
        "ruby" => ruby_execution.merge("execution_kind" => ruby_execution_kind),
        "smt" => smt_supported ? local_execution(smt_values, smt_errors, generated_smt) :
          { "status" => "unsupported", "values" => [], "tool_version" => RUBY_VERSION,
            "artifact_sha256" => sha256(generated_smt), "detail" => generated_smt },
        "quint" => local_execution(quint_values, quint_errors, generated_quint),
        "json" => local_execution(json_values, json_errors, JSON.generate(canonical_json(to_json(node))))
      }
    end

    def evaluate_rows(rows)
      values = []
      errors = []
      rows.each_with_index do |environment, index|
        begin
          values << yield(environment)
        rescue StandardError => error
          values << nil
          errors << { "row" => index, "error" => "#{error.class}: #{error.message}" }
        end
      end
      [values, errors]
    end

    def local_execution(values, errors, artifact)
      {
        "status" => errors.empty? ? "executed" : "error",
        "values" => values,
        "errors" => errors,
        "tool_version" => RUBY_VERSION,
        "artifact_sha256" => sha256(artifact),
        "detail" => errors.first(6).map { |error| "row#{error.fetch('row')}: #{error.fetch('error')}" }.join("\n")
      }
    end

    def execution_backend(execution, artifact)
      {
        "status" => execution.fetch("status"),
        "values" => Array(execution["results"]),
        "disagreements" => Array(execution["disagreements"]),
        "tool_version" => execution["tool_version"],
        "artifact_sha256" => sha256(artifact),
        "detail" => execution["detail"]
      }
    end

    def compare_backends(rows, canonical_values, backend_executions)      backend_counts = BACKEND_ORDER.to_h { |name| [name, 0] }
      mismatch_counts = BACKEND_ORDER.to_h { |name| [name, 0] }
      witness_backends = Set.new
      witnesses = []

      rows.each_with_index do |environment, index|
        canonical = canonical_values.fetch(index)
        mismatched = []
        backend_executions.each do |name, execution|
          values = execution["values"]
          next unless values.is_a?(Array) && values.length == rows.length

          value = values[index]
          next if value.nil?

          if value == canonical
            backend_counts[name] += 1
          else
            mismatch_counts[name] += 1
            witness_backends << name
            mismatched << name
          end
        end
        next if mismatched.empty?

        witness = { "environment" => environment, "canonical" => canonical }
        backend_executions.each do |name, execution|
          values = execution["values"]
          witness[name] = if values.is_a?(Array) && values.length == rows.length && !values[index].nil?
            values[index]
          else
            execution["status"]
          end
        end
        witnesses << witness
      end

      [witnesses, backend_counts, mismatch_counts, witness_backends]
    end

    def compared_rows(execution)
      values = execution["values"]
      return 0 unless values.is_a?(Array)

      values.count { |value| !value.nil? }
    end

    def backend_report_entry(name, execution, row_count, required, outcomes, matches, mismatches)      outcome = outcomes.fetch(name)
      {
        "required" => required.include?(name),
        "requested" => !%w[not_requested not_in_scope].include?(execution.fetch("status")),
        "status" => execution.fetch("status"),
        "execution_kind" => execution["execution_kind"],
        "outcome" => outcome,
        "executed" => %w[executed consistent disagree].include?(outcome),
        "rows_expected" => row_count,
        "rows_compared" => compared_rows(execution),
        "matches" => matches.fetch(name, 0),
        "mismatches" => mismatches.fetch(name, 0),
        "failed" => %w[error unavailable evaluator_error timeout unknown missing_result missing_witness].include?(outcome),
        "not_run" => execution.fetch("status") == "not_requested",
        "unsupported" => execution.fetch("status") == "unsupported",
        "tool_version" => execution["tool_version"],
        "artifact_sha256" => execution["artifact_sha256"],
        "detail" => execution["detail"]
      }
    end

    def lean_report_entry
      {
        "required" => false,
        "requested" => false,
        "status" => "not_in_scope",
        "outcome" => "not_in_scope",
        "executed" => false,
        "rows_expected" => 0,
        "rows_compared" => 0,
        "matches" => 0,
        "mismatches" => 0,
        "failed" => false,
        "not_run" => false,
        "unsupported" => false,
        "tool_version" => nil,
        "artifact_sha256" => nil,
        "detail" => "Lean value semantics are validated by test/policy_expression_lean_semantics_test.rb"
      }
    end

    def tool_versions(quint_execution, z3_execution, cvc5_execution)
      {
        "ruby" => RUBY_VERSION,
        "quint" => quint_execution["tool_version"],
        "z3" => z3_execution["tool_version"],
        "cvc5" => cvc5_execution["tool_version"]
      }.compact
    end

    def sha256(value)
      Digest::SHA256.hexdigest(value.to_s)
    end

    def canonical_json(value)
      case value
      when Hash
        value.keys.sort_by(&:to_s).to_h { |key| [key.to_s, canonical_json(value[key])] }
      when Array
        value.map { |item| canonical_json(item) }
      when Symbol
        value.to_s
      else
        value
      end
    end
  end
end
