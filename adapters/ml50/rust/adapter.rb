#!/usr/bin/env ruby
# frozen_string_literal: true

# ML50 Rust adapter.  It compiles the neutral fixture with the real rustc
# `--emit=mir`, parses the emitted MIR, cross-checks it against the versioned
# source AST, and executes a native binary for the resulting value.  It is
# self-contained and never imports host code.

require "digest"
require "fileutils"
require "json"
require "open3"
require "tmpdir"

module ML50RustAdapter
  IR_SCHEMA = "ml50.ir/1"
  REQUEST_SCHEMA = "ml50.adapter-request/1"
  LIR_SCHEMA = "ml50.lir/1"
  PROTOCOL_VERSION = 1
  ADAPTER_ID = "ml50-rust"
  ADAPTER_VERSION = "1.0.0"
  NODE_HASH_SCHEMA = "ml50.node/1"
  STAGES = %w[parse typecheck diagnostics lower emit execute all].freeze
  ARITHMETIC_OPS = %w[+ - * / %].freeze
  COMPARE_OPS = %w[< <= > >= == !=].freeze
  BINARY_OPS = (ARITHMETIC_OPS + COMPARE_OPS).freeze
  TYPE_TABLE = [
    { "id" => "t_integer", "kind" => "integer", "name" => "Integer" },
    { "id" => "t_string", "kind" => "string", "name" => "String" },
    { "id" => "t_boolean", "kind" => "boolean", "name" => "Boolean" },
    { "id" => "t_unit", "kind" => "unit", "name" => "Unit" }
  ].freeze

  module_function

  def sha256(bytes)
    Digest::SHA256.hexdigest(bytes)
  end

  def deep_sort(value)
    case value
    when Hash
      value.keys.sort_by(&:to_s).each_with_object({}) { |key, out| out[key] = deep_sort(value[key]) }
    when Array
      value.map { |item| deep_sort(item) }
    else
      value
    end
  end

  def json_dump(value)
    JSON.generate(deep_sort(value))
  end

  def node_content(node)
    case node.fetch("kind")
    when "literal" then "literal:#{node.fetch('value_kind')}:#{JSON.generate(node.fetch('value'))}"
    when "let" then "let:#{node.fetch('name')}"
    when "binary" then "binary:#{node.fetch('operator')}"
    when "variable" then "variable"
    when "program" then "program"
    else raise ArgumentError, "unknown kind"
    end
  end

  def node_hash(node)
    span = node.fetch("span")
    symbol = node.fetch("symbol")
    payload = [
      NODE_HASH_SCHEMA, node.fetch("id"), node.fetch("kind"),
      span.fetch("start_byte").to_s, span.fetch("end_byte").to_s,
      node.fetch("type").fetch("id"), symbol.fetch("role"), symbol["id"].to_s,
      node.fetch("children").join(","), node_content(node)
    ].join("\n")
    sha256(payload)
  end

  def rust_type_name(type_id)
    { "t_integer" => "i64", "t_boolean" => "bool", "t_unit" => "()" }.fetch(type_id) do
      raise ArgumentError, "unsupported type #{type_id.inspect}"
    end
  end

  def point_span(source_text, source_sha, line, column)
    lines = source_text.lines
    lines = [""] if lines.empty?
    line_index = [[line - 1, 0].max, lines.length - 1].min
    start_byte = lines[0...line_index].sum(&:bytesize)
    line_text = lines[line_index]
    col = [[column, 0].max, line_text.bytesize].min
    byte = start_byte + col
    {
      "start_line" => line_index + 1,
      "start_column" => col,
      "start_byte" => byte,
      "end_line" => line_index + 1,
      "end_column" => col,
      "end_byte" => byte,
      "source_sha256" => source_sha
    }
  end

  class Rejected < StandardError
    attr_reader :diagnostic

    def initialize(diagnostic)
      @diagnostic = diagnostic
      super(diagnostic["message"])
    end
  end

  class Unsupported < StandardError
    attr_reader :diagnostic

    def initialize(diagnostic)
      @diagnostic = diagnostic
      super(diagnostic["message"])
    end
  end

  class Blocked < StandardError; end
  class MirError < StandardError; end

  class Builder
    attr_reader :nodes, :symbols, :diagnostics

    def initialize(source_text, source_sha)
      @source_text = source_text
      @source_sha = source_sha
      @nodes = []
      @symbols = []
      @scopes = {}
      @node_counter = 0
      @symbol_counter = 0
    end

    def span(start_pos, finish_pos)
      {
        "start_line" => start_pos.fetch("line"),
        "start_column" => start_pos.fetch("column"),
        "start_byte" => start_pos.fetch("byte"),
        "end_line" => finish_pos.fetch("line"),
        "end_column" => finish_pos.fetch("column"),
        "end_byte" => finish_pos.fetch("byte"),
        "source_sha256" => @source_sha
      }
    end

    def merge_spans(left, right)
      {
        "start_line" => left.fetch("start_line"),
        "start_column" => left.fetch("start_column"),
        "start_byte" => left.fetch("start_byte"),
        "end_line" => right.fetch("end_line"),
        "end_column" => right.fetch("end_column"),
        "end_byte" => right.fetch("end_byte"),
        "source_sha256" => @source_sha
      }
    end

    def diagnostic(code, message, span, severity: "error")
      diagnostic = { "code" => code, "severity" => severity, "message" => message }
      diagnostic["span"] = span if span
      diagnostic
    end

    def add_node(kind:, span:, type_id:, symbol:, children:, extra: {})
      @node_counter += 1
      node = {
        "id" => "n#{@node_counter}",
        "kind" => kind,
        "span" => span,
        "type" => { "id" => type_id },
        "symbol" => symbol,
        "children" => children
      }.merge(extra)
      node["content_hash"] = ML50RustAdapter.node_hash(node)
      @nodes << node
      node
    end

    def define_symbol(name, node, type_id)
      @symbol_counter += 1
      symbol = {
        "id" => "s#{@symbol_counter}",
        "name" => name,
        "kind" => "local",
        "node_id" => node.fetch("id"),
        "type_id" => type_id,
        "scope" => "program"
      }
      @symbols << symbol
      @scopes[name] = symbol
      symbol
    end

    def literal(value, span)
      value_kind, type_id = case value
                            when TrueClass, FalseClass then ["boolean", "t_boolean"]
                            when Integer then ["integer", "t_integer"]
                            else raise Unsupported, diagnostic("E_UNSUPPORTED_SYNTAX", "unsupported literal", span, severity: "unsupported")
                            end
      add_node(kind: "literal", span: span, type_id: type_id, symbol: { "role" => "none" },
               children: [], extra: { "value_kind" => value_kind, "value" => value })
    end

    def variable(name, span)
      symbol = @scopes[name]
      unless symbol
        raise Rejected, diagnostic("E_UNDEFINED_SYMBOL", "undefined local variable #{name.inspect}", span)
      end
      add_node(kind: "variable", span: span, type_id: symbol.fetch("type_id"),
               symbol: { "id" => symbol.fetch("id"), "role" => "reference" }, children: [])
    end

    def binary(operator, left, right, span)
      left_type = left.fetch("type").fetch("id")
      right_type = right.fetch("type").fetch("id")
      if ARITHMETIC_OPS.include?(operator)
        unless left_type == "t_integer" && right_type == "t_integer"
          raise Rejected, diagnostic("E_TYPE_MISMATCH", "operator #{operator} requires integers", span)
        end
        result_type = "t_integer"
      else
        unless left_type == right_type
          raise Rejected, diagnostic("E_TYPE_MISMATCH", "comparison operands must have the same type", span)
        end
        result_type = "t_boolean"
      end
      add_node(kind: "binary", span: span, type_id: result_type,
               symbol: { "role" => "operator", "name" => operator },
               children: [left.fetch("id"), right.fetch("id")], extra: { "operator" => operator })
    end

    def let(name, value_node, span, declared_type)
      if @scopes.key?(name)
        raise Rejected, diagnostic("E_REBINDING_UNSUPPORTED", "redeclaration of #{name.inspect} is unsupported", span)
      end
      value_type = value_node.fetch("type").fetch("id")
      if declared_type && declared_type != value_type
        raise Rejected, diagnostic("E_TYPE_MISMATCH", "declared type differs from inferred type", span)
      end
      node = add_node(kind: "let", span: span, type_id: value_type, symbol: { "role" => "none" },
                      children: [value_node.fetch("id")], extra: { "name" => name })
      definition = define_symbol(name, node, value_type)
      node["symbol"] = { "id" => definition.fetch("id"), "role" => "definition" }
      node["content_hash"] = ML50RustAdapter.node_hash(node)
      node
    end

    def program(statements, final_expr, span, declared_type)
      final_type = final_expr.fetch("type").fetch("id")
      if declared_type && declared_type != final_type
        raise Rejected, diagnostic("E_TYPE_MISMATCH", "function return type differs from final expression type", span)
      end
      children = statements.map { |statement| statement.fetch("id") } + [final_expr.fetch("id")]
      add_node(kind: "program", span: span, type_id: final_type, symbol: { "role" => "none" }, children: children)
    end
  end

  Token = Struct.new(:type, :value, :start, :finish, keyword_init: true)

  class Lexer
    def initialize(builder, text)
      @builder = builder
      @text = text
      @index = 0
      @line = 1
      @column = 0
      @byte = 0
      @tokens = []
    end

    def tokenize
      while @index < @text.length
        char = @text[@index]
        if char =~ /\s/
          advance
          next
        end
        if char == "/" && @text[@index + 1] == "/"
          while @index < @text.length && @text[@index] != "\n"
            advance
          end
          next
        end
        if char == "/" && @text[@index + 1] == "*"
          finish = @text.index("*/", @index + 2)
          raise Rejected, @builder.diagnostic("E_PARSE_ERROR", "unterminated block comment", current_span) unless finish
          while @index < finish + 2
            advance
          end
          next
        end
        start_pos = position
        if char =~ /[A-Za-z_]/
          word = +""
          while @index < @text.length && @text[@index] =~ /[A-Za-z0-9_]/
            word << advance
          end
          @tokens << Token.new(type: :ident, value: word, start: start_pos, finish: position)
          next
        end
        if char =~ /[0-9]/
          digits = +""
          while @index < @text.length && @text[@index] =~ /[0-9_]/
            digits << advance
          end
          @tokens << Token.new(type: :integer, value: digits.delete("_").to_i, start: start_pos, finish: position)
          next
        end
        two = @text[@index, 2]
        if %w[<= >= == != ->].include?(two)
          advance
          advance
          @tokens << Token.new(type: :punct, value: two, start: start_pos, finish: position)
          next
        end
        if "+-*/%<>=(){}:;,".include?(char)
          advance
          @tokens << Token.new(type: :punct, value: char, start: start_pos, finish: position)
          next
        end
        raise Rejected, @builder.diagnostic("E_PARSE_ERROR", "unexpected character #{char.inspect}", current_span)
      end
      @tokens << Token.new(type: :eof, value: nil, start: position, finish: position)
      @tokens
    end

    private

    def position
      { "line" => @line, "column" => @column, "byte" => @byte }
    end

    def current_span
      @builder.span(position, position)
    end

    def advance
      char = @text[@index]
      @index += 1
      if char == "\n"
        @line += 1
        @column = 0
      else
        @column += char.bytesize
      end
      @byte += char.bytesize
      char
    end
  end

  class Parser
    def initialize(builder, tokens)
      @builder = builder
      @tokens = tokens
      @index = 0
    end

    def parse
      fn_token = expect_ident("fn")
      name_token = expect_ident
      unless name_token.value == "eval"
        raise Unsupported, @builder.diagnostic("E_UNSUPPORTED_SYNTAX", "rust-mir-int64/1 requires fn eval", span_of(name_token), severity: "unsupported")
      end
      expect_punct("(")
      expect_punct(")")
      expect_punct("->")
      declared_type = parse_type
      expect_punct("{")
      statements = []
      final_expr = nil
      until peek.value == "}"
        if peek.type == :ident && peek.value == "let"
          statements << parse_let
        elsif final_expr.nil?
          final_expr = parse_expression
          match_punct(";")
          unless peek.value == "}"
            raise Rejected, @builder.diagnostic("E_PARSE_ERROR", "final expression must be the last item", span_of(peek))
          end
        else
          raise Rejected, @builder.diagnostic("E_PARSE_ERROR", "unexpected token after final expression", span_of(peek))
        end
      end
      closing = expect_punct("}")
      unless peek.type == :eof
        raise Rejected, @builder.diagnostic("E_PARSE_ERROR", "unexpected tokens after function", span_of(peek))
      end
      unless final_expr
        raise Rejected, @builder.diagnostic("E_EMPTY_PROGRAM", "program has no final expression", @builder.span(fn_token.start, closing.finish))
      end
      @builder.program(statements, final_expr, @builder.span(fn_token.start, closing.finish), declared_type)
    end

    private

    def peek(offset = 0)
      @tokens[[@index + offset, @tokens.length - 1].min]
    end

    def advance
      token = peek
      @index += 1 if @index < @tokens.length - 1
      token
    end

    def match_punct(value)
      return false unless peek.type == :punct && peek.value == value

      advance
      true
    end

    def expect_punct(value)
      token = peek
      unless token.type == :punct && token.value == value
        raise Rejected, @builder.diagnostic("E_PARSE_ERROR", "expected #{value.inspect}", span_of(token))
      end
      advance
    end

    def expect_ident(value = nil)
      token = peek
      unless token.type == :ident
        raise Rejected, @builder.diagnostic("E_PARSE_ERROR", "expected identifier", span_of(token))
      end
      if value && token.value != value
        raise Rejected, @builder.diagnostic("E_PARSE_ERROR", "expected #{value.inspect}", span_of(token))
      end
      advance
    end

    def span_of(token)
      @builder.span(token.start, token.finish)
    end

    def parse_type
      token = expect_ident
      case token.value
      when "i64" then "t_integer"
      when "bool" then "t_boolean"
      else
        raise Unsupported, @builder.diagnostic("E_UNSUPPORTED_SYNTAX", "unsupported type #{token.value.inspect}", span_of(token), severity: "unsupported")
      end
    end

    def parse_let
      start = expect_ident("let")
      name = expect_ident
      unless match_punct(":")
        raise Unsupported, @builder.diagnostic("E_UNSUPPORTED_SYNTAX", "rust-mir-int64/1 requires an explicit local type", span_of(peek), severity: "unsupported")
      end
      declared_type = parse_type
      expect_punct("=")
      value = parse_expression
      semi = expect_punct(";")
      @builder.let(name.value, value, @builder.span(start.start, semi.finish), declared_type)
    end

    def parse_expression
      parse_comparison
    end

    def parse_comparison
      left = parse_additive
      if peek.type == :punct && COMPARE_OPS.include?(peek.value)
        operator = advance
        right = parse_additive
        if peek.type == :punct && COMPARE_OPS.include?(peek.value)
          raise Rejected, @builder.diagnostic("E_PARSE_ERROR", "chained comparisons are unsupported", span_of(peek))
        end
        return @builder.binary(operator.value, left, right, @builder.merge_spans(left.fetch("span"), right.fetch("span")))
      end
      left
    end

    def parse_additive
      left = parse_multiplicative
      while peek.type == :punct && %w[+ -].include?(peek.value)
        operator = advance
        right = parse_multiplicative
        left = @builder.binary(operator.value, left, right, @builder.merge_spans(left.fetch("span"), right.fetch("span")))
      end
      left
    end

    def parse_multiplicative
      left = parse_unary
      while peek.type == :punct && %w[* / %].include?(peek.value)
        operator = advance
        right = parse_unary
        left = @builder.binary(operator.value, left, right, @builder.merge_spans(left.fetch("span"), right.fetch("span")))
      end
      left
    end

    def parse_unary
      if peek.type == :punct && peek.value == "-"
        raise Unsupported, @builder.diagnostic("E_UNSUPPORTED_SYNTAX", "unary minus is outside rust-mir-int64/1", span_of(peek), severity: "unsupported")
      end
      parse_primary
    end

    def parse_primary
      token = peek
      if token.type == :integer
        advance
        return @builder.literal(token.value, span_of(token))
      end
      if token.type == :ident
        advance
        return @builder.literal(true, span_of(token)) if token.value == "true"
        return @builder.literal(false, span_of(token)) if token.value == "false"
        if %w[let fn return].include?(token.value)
          raise Rejected, @builder.diagnostic("E_PARSE_ERROR", "unexpected keyword #{token.value.inspect}", span_of(token))
        end
        return @builder.variable(token.value, span_of(token))
      end
      if token.type == :punct && token.value == "("
        advance
        inner = parse_expression
        expect_punct(")")
        return inner
      end
      raise Rejected, @builder.diagnostic("E_PARSE_ERROR", "expected an expression", span_of(token))
    end
  end

  class Mir
    attr_reader :return_type_name, :return_type_id, :constants, :operators, :locals_by_name, :type_by_local, :sha256

    def initialize(text)
      @text = text
      @sha256 = ML50RustAdapter.sha256(text.b)
      @constants = []
      @operators = []
      @locals_by_name = {}
      @type_by_local = {}
      parse
    end

    private

    def parse
      lines = @text.lines
      start_index = lines.index { |line| line.lstrip.start_with?("fn eval(") }
      raise MirError, "MIR does not contain fn eval" unless start_index

      depth = 0
      started = false
      body_lines = []
      lines[start_index..-1].each do |line|
        body_lines << line
        stripped = strip_comment(line)
        depth += stripped.count("{") - stripped.count("}")
        started = true if stripped.include?("{")
        break if started && depth <= 0
      end
      raise MirError, "unclosed MIR function" unless started && depth <= 0

      signature = strip_comment(body_lines.first).strip
      match = signature.match(/\A(?:pub\s+)?fn\s+eval\s*\(\s*\)\s*->\s*([A-Za-z0-9_:]+)\s*\{\s*\z/)
      raise MirError, "unexpected MIR signature #{signature.inspect}" unless match

      @return_type_name = match[1]
      @return_type_id = type_id_for(@return_type_name)
      assignments = []
      body_lines.drop(1).each do |line|
        stripped = strip_comment(line).strip
        next if stripped.empty?

        if (m = stripped.match(/\Alet\s+(?:mut\s+)?(_\d+)\s*:\s*([^;]+);\z/))
          type_name = m[2].strip
          @type_by_local[m[1]] = type_id_for(type_name)
        elsif (m = stripped.match(/\Adebug\s+([A-Za-z_][A-Za-z0-9_]*)\s+=>\s*(_\d+);\z/))
          @locals_by_name[m[1]] = m[2]
        elsif (m = stripped.match(/\Adebug\s+([A-Za-z_][A-Za-z0-9_]*)\s+=>\s*(const\s+.+);\z/))
          expr = parse_expr(m[2].strip)
          local_key = "const:#{m[1]}"
          @locals_by_name[m[1]] = local_key
          @type_by_local[local_key] = expr["value"].is_a?(Integer) ? "t_integer" : "t_boolean"
        elsif (m = stripped.match(/\A(_\d+)\s*=\s*(.+);\z/))
          assignments << [m[1], parse_expr(m[2].strip)]
        elsif stripped.match?(/\A(?:scope\s+\d+\s*\{|bb\d+:\s*\{|\})?\z/)
          next
        elsif stripped.match?(/\A(?:StorageLive|StorageDead)\(_\d+\);\z/)
          next
        elsif stripped.match?(/\A(?:return|nop|unreachable);\z/)
          next
        else
          raise MirError, "unsupported MIR line #{stripped.inspect}"
        end
      end

      assignments.each do |_local, expr|
        collect_expr(expr)
      end
    end

    def strip_comment(line)
      line.sub(%r{//.*}, "")
    end

    def type_id_for(type_name)
      case type_name
      when "i64" then "t_integer"
      when "bool" then "t_boolean"
      else raise MirError, "unsupported MIR type #{type_name.inspect}"
      end
    end

    def parse_expr(text)
      if (m = text.match(/\Aconst\s+(true|false)\z/))
        return { "kind" => "const", "value" => m[1] == "true" }
      end
      if (m = text.match(/\Aconst\s+(-?\d+)(?:_([A-Za-z0-9]+))?\z/))
        suffix = m[2]
        raise MirError, "unsupported MIR integer suffix #{suffix.inspect}" if suffix && suffix != "i64"
        return { "kind" => "const", "value" => m[1].to_i }
      end
      if (m = text.match(/\A(?:copy|move)\s+(_\d+)\z/))
        return { "kind" => "ref", "local" => m[1] }
      end
      if (m = text.match(/\A(_\d+)\z/))
        return { "kind" => "ref", "local" => m[1] }
      end
      if (m = text.match(/\A(Add|Sub|Mul|Div|Rem|Eq|Ne|Lt|Le|Gt|Ge)\((.*)\)\z/))
        arguments = split_top_level(m[2])
        raise MirError, "unexpected MIR binary arity" unless arguments.length == 2

        operator = {
          "Add" => "+", "Sub" => "-", "Mul" => "*", "Div" => "/", "Rem" => "%",
          "Eq" => "==", "Ne" => "!=", "Lt" => "<", "Le" => "<=", "Gt" => ">", "Ge" => ">="
        }.fetch(m[1])
        return {
          "kind" => "binary",
          "operator" => operator,
          "left" => parse_expr(arguments[0].strip),
          "right" => parse_expr(arguments[1].strip)
        }
      end
      raise MirError, "unsupported MIR expression #{text.inspect}"
    end

    def split_top_level(text)
      depth = 0
      parts = []
      start = 0
      text.each_char.with_index do |char, index|
        case char
        when "(" then depth += 1
        when ")" then depth -= 1
        when ","
          if depth.zero?
            parts << text[start...index]
            start = index + 1
          end
        end
      end
      parts << text[start..-1]
      parts
    end

    def collect_expr(expr)
      case expr.fetch("kind")
      when "const"
        @constants << expr.fetch("value")
      when "binary"
        collect_expr(expr.fetch("left"))
        collect_expr(expr.fetch("right"))
        @operators << expr.fetch("operator")
      end
    end
  end

  class Lowerer
    attr_reader :instructions

    def initialize(nodes, symbols)
      @nodes = nodes.each_with_object({}) { |node, out| out[node.fetch("id")] = node }
      @names_by_symbol = symbols.each_with_object({}) { |symbol, out| out[symbol.fetch("id")] = symbol.fetch("name") }
      @instructions = []
      @register_counter = 0
    end

    def lower(program)
      result = nil
      program.fetch("children").each { |child_id| result = lower_node(@nodes.fetch(child_id)) }
      result ||= emit_instruction("const", value: nil, value_kind: "unit", type_id: "t_unit", node_id: program.fetch("id"))
      emit_instruction("return", src: result, type_id: @nodes.fetch(program.fetch("id")).fetch("type").fetch("id"), node_id: program.fetch("id"))
      result
    end

    private

    def lower_node(node)
      case node.fetch("kind")
      when "literal"
        emit_instruction("const", value: node.fetch("value"), value_kind: node.fetch("value_kind"),
                         type_id: node.fetch("type").fetch("id"), node_id: node.fetch("id"))
      when "variable"
        symbol_id = node.fetch("symbol").fetch("id")
        emit_instruction("load", symbol_name: @names_by_symbol.fetch(symbol_id), symbol_id: symbol_id,
                         type_id: node.fetch("type").fetch("id"), node_id: node.fetch("id"))
      when "binary"
        left = lower_node(@nodes.fetch(node.fetch("children")[0]))
        right = lower_node(@nodes.fetch(node.fetch("children")[1]))
        emit_instruction("binary", operator: node.fetch("operator"), left: left, right: right,
                         type_id: node.fetch("type").fetch("id"), node_id: node.fetch("id"))
      when "let"
        value = lower_node(@nodes.fetch(node.fetch("children").first))
        emit_instruction("store", symbol_name: node.fetch("name"), symbol_id: node.fetch("symbol").fetch("id"),
                         src: value, type_id: node.fetch("type").fetch("id"), node_id: node.fetch("id"))
        value
      else
        raise ArgumentError, "cannot lower #{node['kind']}"
      end
    end

    def emit_instruction(op, **fields)
      @register_counter += 1
      register = "v#{@register_counter}"
      instruction = { "op" => op, "dst" => register }.merge(fields.transform_keys(&:to_s))
      @instructions << instruction
      register
    end
  end

  class Emitter
    def initialize(nodes, symbols)
      @nodes = nodes.each_with_object({}) { |node, out| out[node.fetch("id")] = node }
      @symbols = symbols.each_with_object({}) { |symbol, out| out[symbol.fetch("id")] = symbol }
    end

    def emit(program)
      lines = program.fetch("children").map { |child_id| statement(@nodes.fetch(child_id)) }
      "fn eval() -> #{ML50RustAdapter.rust_type_name(program.fetch('type').fetch('id'))} {\n" \
        "#{lines.map { |line| "    #{line}" }.join("\n")}\n}\n"
    end

    private

    def statement(node)
      case node.fetch("kind")
      when "let"
        type_name = ML50RustAdapter.rust_type_name(node.fetch("type").fetch("id"))
        "let #{node.fetch('name')}: #{type_name} = #{expression(@nodes.fetch(node.fetch('children').first))};"
      else
        expression(node)
      end
    end

    def expression(node)
      case node.fetch("kind")
      when "literal"
        case node.fetch("value_kind")
        when "integer" then node.fetch("value").to_s
        when "boolean" then node.fetch("value") ? "true" : "false"
        else raise ArgumentError, "unknown literal"
        end
      when "variable"
        @symbols.fetch(node.fetch("symbol").fetch("id")).fetch("name")
      when "binary"
        "(#{expression(@nodes.fetch(node.fetch('children')[0]))} #{node.fetch('operator')} #{expression(@nodes.fetch(node.fetch('children')[1]))})"
      else raise ArgumentError, "cannot emit #{node['kind']}"
      end
    end
  end

  class Adapter
    def initialize(request, rustc: nil)
      @request = request
      @source = request.fetch("source")
      @source_text = @source.fetch("text")
      @source_sha = @source.fetch("content_sha256")
      @stage = request.fetch("options").fetch("stage")
      @max_steps = request.fetch("options").fetch("max_steps")
      @rustc = rustc || ENV["ML50_RUSTC"] || "rustc"
      @diagnostics = []
      @runtime_version = nil
    end

    def run
      @runtime_version = detect_runtime_version
      response = base_response
      begin
        if @runtime_version.nil?
          raise Blocked, "rustc is not available: #{@rustc}"
        end
        build(response)
      rescue Blocked => e
        @diagnostics << { "code" => "E_TOOLCHAIN_BLOCKED", "severity" => "unsupported", "message" => e.message }
        blocked(response)
      rescue Unsupported => e
        @diagnostics << e.diagnostic
        unsupported(response)
      rescue Rejected => e
        @diagnostics << e.diagnostic
        rejected(response)
      end
    end

    private

    def base_response
      {
        "schema_version" => IR_SCHEMA,
        "protocol_version" => PROTOCOL_VERSION,
        "request_id" => @request.fetch("request_id"),
        "language" => "rust",
        "adapter" => {
          "id" => ADAPTER_ID,
          "version" => ADAPTER_VERSION,
          "runtime" => { "name" => "rustc", "version" => @runtime_version || "unavailable" }
        },
        "status" => "ok",
        "stage" => @stage,
        "source" => {
          "name" => @source.fetch("name"),
          "content_sha256" => @source_sha,
          "byte_size" => @source.fetch("byte_size")
        },
        "program" => nil,
        "artifacts" => {},
        "diagnostics" => []
      }
    end

    def detect_runtime_version
      out, _err, status = capture([@rustc, "-V"])
      return nil unless status && status.success?

      match = out.match(/rustc\s+(\S+)/)
      match && match[1]
    end

    def capture(argv)
      out, err, status = Open3.capture3(*argv)
      [out, err, status]
    rescue SystemCallError => e
      ["", "#{e.class}: #{e.message}", nil]
    end

    def build(response)
      unless STAGES.include?(@stage)
        raise Rejected, diagnostic("E_STAGE", "unknown stage #{@stage.inspect}", nil)
      end
      Dir.mktmpdir("ml50-rust-") do |dir|
        input_path = File.join(dir, "input.rs")
        File.binwrite(input_path, @source_text)
        mir_path = File.join(dir, "input.mir")
        out, err, status = capture([
          @rustc, "--edition=2021", "--crate-type=lib", "--emit=mir",
          "-C", "overflow-checks=off", "-C", "debug-assertions=off",
          "-o", mir_path, input_path
        ])
        if status.nil?
          raise Blocked, "rustc could not be spawned: #{err}"
        end
        unless status.success? && File.file?(mir_path)
          code, message, span = rustc_diagnostic(err)
          raise Rejected, diagnostic(code, message, span)
        end
        mir_text = File.binread(mir_path).force_encoding(Encoding::UTF_8)
        mir = begin
          Mir.new(mir_text)
        rescue MirError => e
          raise Unsupported, diagnostic("E_UNSUPPORTED_MIR", e.message, nil, severity: "unsupported")
        end

        builder = Builder.new(@source_text, @source_sha)
        program_node = Parser.new(builder, Lexer.new(builder, @source_text).tokenize).parse
        validate_against_mir(builder, program_node, mir)
        nodes = builder.nodes.sort_by { |node| node.fetch("id")[1..].to_i }
        program = {
          "schema_version" => IR_SCHEMA,
          "language" => "rust",
          "entry" => program_node.fetch("id"),
          "nodes" => nodes,
          "types" => TYPE_TABLE,
          "symbols" => builder.symbols,
          "result_type" => program_node.fetch("type").fetch("id"),
          "mir" => {
            "sha256" => mir.sha256,
            "return_type" => mir.return_type_name,
            "locals" => mir.locals_by_name
          }
        }
        response["program"] = program
        response["artifacts"] = {
          "mir" => { "language" => "rust", "text" => mir_text, "sha256" => mir.sha256 }
        }

        if %w[lower emit execute all].include?(@stage)
          lowerer = Lowerer.new(nodes, builder.symbols)
          result_register = lowerer.lower(program_node)
          program["lowered"] = {
            "schema_version" => LIR_SCHEMA,
            "language" => "rust",
            "instructions" => lowerer.instructions,
            "result" => result_register,
            "result_type" => program.fetch("result_type"),
            "mir_sha256" => mir.sha256
          }
        end

        if %w[emit all].include?(@stage)
          emitted = Emitter.new(nodes, builder.symbols).emit(program_node)
          response["artifacts"]["emitted"] = {
            "language" => "rust",
            "text" => emitted,
            "sha256" => ML50RustAdapter.sha256(emitted.b)
          }
        end

        if %w[execute all].include?(@stage)
          value, value_kind = execute_native(dir)
          response["execution"] = {
            "status" => "ok",
            "value" => value,
            "value_kind" => value_kind,
            "steps" => program.fetch("lowered").fetch("instructions").length
          }
        end

        response["status"] = "ok"
        response["diagnostics"] = []
        response
      end
    end

    def validate_against_mir(builder, program_node, mir)
      unless mir.return_type_id == program_node.fetch("type").fetch("id")
        raise Rejected, diagnostic("E_MIR_MISMATCH", "MIR return type differs from source IR", program_node.fetch("span"))
      end
      builder.symbols.each do |symbol|
        local = mir.locals_by_name[symbol.fetch("name")]
        unless local
          raise Rejected, diagnostic("E_MIR_MISMATCH", "MIR has no debug local for #{symbol['name'].inspect}", program_node.fetch("span"))
        end
        type_id = mir.type_by_local[local]
        unless type_id == symbol.fetch("type_id")
          raise Rejected, diagnostic("E_MIR_MISMATCH", "MIR local type differs for #{symbol['name'].inspect}", program_node.fetch("span"))
        end
      end
      source_constants = builder.nodes.select { |node| node["kind"] == "literal" }.map { |node| node.fetch("value") }
      mir_constants = mir.constants
      unless source_constants.sort_by { |v| [v.class.name, v.to_s] } == mir_constants.sort_by { |v| [v.class.name, v.to_s] }
        raise Rejected, diagnostic("E_MIR_MISMATCH", "source constants do not match emitted MIR", program_node.fetch("span"))
      end
      source_operators = builder.nodes.select { |node| node["kind"] == "binary" }.map { |node| node.fetch("operator") }
      unless source_operators.sort == mir.operators.sort
        raise Rejected, diagnostic("E_MIR_MISMATCH", "source operators do not match emitted MIR", program_node.fetch("span"))
      end
    end

    def execute_native(dir)
      wrapper = @source_text.dup
      wrapper << "\n" unless wrapper.end_with?("\n")
      wrapper << "fn main() {\n    let value = eval();\n    println!(\"{}\", value);\n}\n"
      exec_path = File.join(dir, "input_exec.rs")
      File.binwrite(exec_path, wrapper)
      binary = File.join(dir, Gem.win_platform? ? "input_exec.exe" : "input_exec")
      out, err, status = capture([
        @rustc, "--edition=2021", "-C", "overflow-checks=off", "-C", "debug-assertions=off",
        "-o", binary, exec_path
      ])
      unless status && status.success? && File.file?(binary)
        detail = err.strip.empty? ? out.strip : err.strip
        raise Rejected, diagnostic("E_RUNTIME", "native rustc compilation failed: #{detail[0, 300]}", nil)
      end
      out, err, status = capture([binary])
      unless status && status.success?
        detail = err.strip.empty? ? out.strip : err.strip
        raise Rejected, diagnostic("E_RUNTIME", "native Rust binary failed: #{detail[0, 300]}", nil)
      end
      text = out.strip
      return [true, "boolean"] if text == "true"
      return [false, "boolean"] if text == "false"
      return [text.to_i, "integer"] if text.match?(/\A-?\d+\z/)

      raise Rejected, diagnostic("E_RUNTIME", "unexpected native Rust output #{text.inspect}", nil)
    end

    def rustc_diagnostic(stderr)
      error_id = nil
      message = nil
      if (match = stderr.match(/error\[(E\d+)\]:\s*([^\n]+)/))
        error_id = match[1]
        message = match[2]
      elsif (match = stderr.match(/error:\s*([^\n]+)/))
        message = match[1]
      else
        message = stderr.lines.first.to_s.strip
      end
      code = if %w[E0425 E0433].include?(error_id) || message.to_s.include?("cannot find value")
               "E_UNRESOLVED_SYMBOL"
             elsif %w[E0308 E0277 E0600].include?(error_id) || message.to_s.match?(/mismatched types|expected .*, found/i)
               "E_TYPE_MISMATCH"
             else
               "E_PARSE_ERROR"
             end
      span = nil
      if (location = stderr.match(/-->\s+.+?:(\d+):(\d+)/))
        span = ML50RustAdapter.point_span(@source_text, @source_sha, location[1].to_i, location[2].to_i - 1)
      end
      [code, (message.to_s.empty? ? "rustc rejected the source" : message.to_s[0, 300]), span]
    end

    def diagnostic(code, message, span, severity: "error")
      diagnostic = { "code" => code, "severity" => severity, "message" => message }
      diagnostic["span"] = span if span
      diagnostic
    end

    def rejected(response)
      response["status"] = "rejected"
      response["program"] = nil
      response["artifacts"] = {}
      response.delete("execution")
      response["diagnostics"] = @diagnostics
      response
    end

    def unsupported(response)
      response["status"] = "unsupported"
      response["program"] = nil
      response["artifacts"] = {}
      response.delete("execution")
      response["diagnostics"] = @diagnostics
      response
    end

    def blocked(response)
      response["status"] = "blocked"
      response["program"] = nil
      response["artifacts"] = {}
      response.delete("execution")
      response["diagnostics"] = @diagnostics
      response
    end
  end

  def self.protocol_response(request, code, message)
    unsupported_version = %w[E_UNSUPPORTED_SCHEMA_VERSION E_UNSUPPORTED_PROTOCOL_VERSION].include?(code)
    {
      "schema_version" => IR_SCHEMA,
      "protocol_version" => PROTOCOL_VERSION,
      "request_id" => request["request_id"].to_s,
      "language" => request["language"].to_s,
      "adapter" => {
        "id" => ADAPTER_ID,
        "version" => ADAPTER_VERSION,
        "runtime" => { "name" => "rustc", "version" => "unavailable" }
      },
      "status" => unsupported_version ? "unsupported" : "rejected",
      "stage" => request.dig("options", "stage").to_s,
      "source" => {
        "name" => request.dig("source", "name").to_s,
        "content_sha256" => request.dig("source", "content_sha256").to_s,
        "byte_size" => request.dig("source", "byte_size") || 0
      },
      "program" => nil,
      "artifacts" => {},
      "diagnostics" => [{
        "code" => code,
        "severity" => unsupported_version ? "unsupported" : "error",
        "message" => message
      }]
    }
  end

  def self.validate_and_run(request, protocol, rustc)
    language = request["language"]
    if protocol != PROTOCOL_VERSION || !request["protocol_version"].eql?(PROTOCOL_VERSION)
      return protocol_response(request, "E_UNSUPPORTED_PROTOCOL_VERSION", "protocol_version must be #{PROTOCOL_VERSION}")
    end
    if request["schema_version"] != REQUEST_SCHEMA
      return protocol_response(request, "E_UNSUPPORTED_SCHEMA_VERSION", "request schema_version must be #{REQUEST_SCHEMA}")
    end
    unless request["source"].is_a?(Hash) && request["source"]["text"].is_a?(String)
      return protocol_response(request, "E_MISSING_SOURCE", "source.text is required")
    end
    actual_hash = sha256(request["source"]["text"].b)
    if request["source"]["content_sha256"] != actual_hash
      return protocol_response(request, "E_SOURCE_HASH_MISMATCH", "source hash does not match source text")
    end
    if request["source"]["byte_size"] != request["source"]["text"].bytesize
      return protocol_response(request, "E_SOURCE_SIZE", "source byte_size does not match source text")
    end
    if language != "rust"
      return protocol_response(request, "E_ADAPTER_MISROUTING", "Rust adapter received language #{language.inspect}")
    end
    if request["adapter_id"] != ADAPTER_ID
      return protocol_response(request, "E_ADAPTER_MISROUTING", "Rust adapter received adapter_id #{request['adapter_id'].inspect}")
    end

    Adapter.new(request, rustc: rustc).run
  end

  def self.parse_argv(argv)
    options = {}
    index = 0
    while index < argv.length
      case argv[index]
      when "--protocol-version" then options[:protocol] = argv[index + 1]; index += 2
      when "--request" then options[:request] = argv[index + 1]; index += 2
      when "--response" then options[:response] = argv[index + 1]; index += 2
      when "--rustc" then options[:rustc] = argv[index + 1]; index += 2
      when "--help"
        puts "usage: adapter.rb --protocol-version 1 --request REQ.json --response RES.json [--rustc PATH]"
        exit 0
      else
        warn "unknown argument #{argv[index].inspect}"
        exit 2
      end
    end
    unless options[:protocol] && options[:request] && options[:response]
      warn "missing --protocol-version, --request or --response"
      exit 2
    end
    options
  end

  def self.main(argv)
    options = parse_argv(argv)
    begin
      request = JSON.parse(File.binread(options[:request]))
    rescue StandardError => e
      warn "cannot read request: #{e.class}: #{e.message}"
      return 70
    end

    response = begin
      validate_and_run(request, options[:protocol].to_i, options[:rustc])
    rescue StandardError => e
      $stderr.puts("adapter failure: #{e.class}: #{e.message}")
      $stderr.puts(e.backtrace.first(5).join("\n"))
      $stderr.flush
      return 70
    end
    File.binwrite(options[:response], json_dump(response) + "\n")
    case response["status"]
    when "ok" then 0
    when "rejected" then 2
    when "unsupported"
      response["schema_version"] == IR_SCHEMA && response["diagnostics"].any? { |d| d["code"] == "E_UNSUPPORTED_SCHEMA_VERSION" } ? 3 : 4
    when "blocked" then 5
    else 70
    end
  end
end

exit ML50RustAdapter.main(ARGV) if $PROGRAM_NAME == __FILE__
