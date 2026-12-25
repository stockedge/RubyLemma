#!/usr/bin/env ruby
# frozen_string_literal: true

# ML50 Kotlin adapter.  It compiles the neutral fixture with the real kotlinc,
# reads the compiled class-file method descriptor for the return type and
# digest, and executes the compiled JVM jar for the resulting value.  When
# kotlinc is missing it returns blocked instead of fabricating an execution.

require "digest"
require "fileutils"
require "json"
require "open3"
require "tmpdir"

module ML50KotlinAdapter
  IR_SCHEMA = "ml50.ir/1"
  REQUEST_SCHEMA = "ml50.adapter-request/1"
  LIR_SCHEMA = "ml50.lir/1"
  PROTOCOL_VERSION = 1
  ADAPTER_ID = "ml50-kotlin"
  ADAPTER_VERSION = "1.0.0"
  NODE_HASH_SCHEMA = "ml50.node/1"
  STAGES = %w[parse typecheck diagnostics lower emit execute all].freeze
  ARITHMETIC_OPS = %w[+ - * / %].freeze
  COMPARE_OPS = %w[< <= > >= == !=].freeze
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

  def kotlin_type_name(type_id)
    { "t_integer" => "Long", "t_boolean" => "Boolean", "t_unit" => "Unit" }.fetch(type_id) do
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
  class ClassFileError < StandardError; end

  class ClassReader
    def initialize(bytes)
      @bytes = bytes
      @pos = 0
    end

    def methods
      magic = u4
      raise ClassFileError, "not a JVM class file" unless magic == 0xCAFEBABE

      skip(4)
      cp_count = u2
      cp = {}
      index = 1
      while index < cp_count
        tag = u1
        case tag
        when 1
          length = u2
          cp[index] = take(length).force_encoding(Encoding::UTF_8)
        when 3, 4 then skip(4)
        when 5, 6
          skip(8)
          index += 1
        when 7, 8, 16, 19, 20 then skip(2)
        when 9, 10, 11, 12, 17, 18 then skip(4)
        when 15 then skip(3)
        else raise ClassFileError, "unsupported constant pool tag #{tag}"
        end
        index += 1
      end
      skip(6)
      interfaces = u2
      skip(2 * interfaces)
      fields = u2
      fields.times { skip_member }
      count = u2
      list = []
      count.times do
        skip(2)
        name_index = u2
        descriptor_index = u2
        attributes = u2
        list << [cp[name_index], cp[descriptor_index]]
        attributes.times do
          skip(2)
          length = u4
          skip(length)
        end
      end
      list
    end

    private

    def u1
      byte = @bytes.getbyte(@pos)
      raise ClassFileError, "truncated class file" if byte.nil?

      @pos += 1
      byte
    end

    def u2
      high = u1
      low = u1
      (high << 8) | low
    end

    def u4
      a = u1
      b = u1
      c = u1
      d = u1
      (a << 24) | (b << 16) | (c << 8) | d
    end

    def take(length)
      raise ClassFileError, "truncated class file" if length.negative? || @pos + length > @bytes.bytesize

      value = @bytes.byteslice(@pos, length)
      @pos += length
      value
    end

    def skip(length)
      raise ClassFileError, "truncated class file" if length.negative? || @pos + length > @bytes.bytesize

      @pos += length
    end

    def skip_member
      skip(6)
      attributes = u2
      attributes.times do
        skip(2)
        length = u4
        skip(length)
      end
    end
  end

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
      node["content_hash"] = ML50KotlinAdapter.node_hash(node)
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
      node["content_hash"] = ML50KotlinAdapter.node_hash(node)
      node
    end

    def program(statements, return_expr, span, declared_type)
      return_type = return_expr.fetch("type").fetch("id")
      if declared_type && declared_type != return_type
        raise Rejected, diagnostic("E_TYPE_MISMATCH", "function return type differs from return expression", span)
      end
      children = statements.map { |statement| statement.fetch("id") } + [return_expr.fetch("id")]
      add_node(kind: "program", span: span, type_id: return_type, symbol: { "role" => "none" }, children: children)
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
          if @index < @text.length && (@text[@index] == "L" || @text[@index] == "l")
            advance
          end
          @tokens << Token.new(type: :integer, value: digits.delete("_").to_i, start: start_pos, finish: position)
          next
        end
        two = @text[@index, 2]
        if %w[<= >= == !=].include?(two)
          advance
          advance
          @tokens << Token.new(type: :punct, value: two, start: start_pos, finish: position)
          next
        end
        if "+-*/%<>=(){}:;".include?(char)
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
      fn_token = expect_ident("fun")
      name_token = expect_ident
      unless name_token.value == "eval"
        raise Unsupported, @builder.diagnostic("E_UNSUPPORTED_SYNTAX", "kotlin-jvm-subset/1 requires fun eval", span_of(name_token), severity: "unsupported")
      end
      expect_punct("(")
      expect_punct(")")
      expect_punct(":")
      declared_type = parse_type
      expect_punct("{")
      statements = []
      return_expr = nil
      until peek.value == "}"
        if peek.type == :ident && peek.value == "val"
          statements << parse_val
        elsif peek.type == :ident && peek.value == "return"
          raise Rejected, @builder.diagnostic("E_PARSE_ERROR", "multiple return statements are unsupported", span_of(peek)) if return_expr

          advance
          return_expr = parse_expression
          match_punct(";")
          unless peek.value == "}"
            raise Rejected, @builder.diagnostic("E_PARSE_ERROR", "return must be the last statement", span_of(peek))
          end
        elsif peek.type == :punct && peek.value == ";"
          advance
        else
          raise Unsupported, @builder.diagnostic("E_UNSUPPORTED_SYNTAX", "unsupported Kotlin statement", span_of(peek), severity: "unsupported")
        end
      end
      closing = expect_punct("}")
      unless peek.type == :eof
        raise Rejected, @builder.diagnostic("E_PARSE_ERROR", "unexpected tokens after function", span_of(peek))
      end
      unless return_expr
        raise Rejected, @builder.diagnostic("E_RETURN", "function eval must return an expression", @builder.span(fn_token.start, closing.finish))
      end
      @builder.program(statements, return_expr, @builder.span(fn_token.start, closing.finish), declared_type)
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
      return nil unless peek.type == :punct && peek.value == value

      advance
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
      when "Long" then "t_integer"
      when "Boolean" then "t_boolean"
      else
        raise Unsupported, @builder.diagnostic("E_UNSUPPORTED_SYNTAX", "unsupported type #{token.value.inspect}", span_of(token), severity: "unsupported")
      end
    end

    def parse_val
      start = expect_ident("val")
      name = expect_ident
      unless match_punct(":")
        raise Unsupported, @builder.diagnostic("E_UNSUPPORTED_SYNTAX", "kotlin-jvm-subset/1 requires an explicit val type", span_of(peek), severity: "unsupported")
      end
      declared_type = parse_type
      expect_punct("=")
      value = parse_expression
      finish_pos = {
        "line" => value.dig("span", "end_line"),
        "column" => value.dig("span", "end_column"),
        "byte" => value.dig("span", "end_byte")
      }
      if (semicolon = match_punct(";"))
        finish_pos = semicolon.finish
      end
      @builder.let(name.value, value, @builder.span(start.start, finish_pos), declared_type)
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
        raise Unsupported, @builder.diagnostic("E_UNSUPPORTED_SYNTAX", "unary minus is outside kotlin-jvm-subset/1", span_of(peek), severity: "unsupported")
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
        if %w[val return fun].include?(token.value)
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
      "fun eval(): #{ML50KotlinAdapter.kotlin_type_name(program.fetch('type').fetch('id'))} {\n" \
        "#{lines.map { |line| "    #{line}" }.join("\n")}\n}\n"
    end

    private

    def statement(node)
      case node.fetch("kind")
      when "let"
        type_name = ML50KotlinAdapter.kotlin_type_name(node.fetch("type").fetch("id"))
        "val #{node.fetch('name')}: #{type_name} = #{expression(@nodes.fetch(node.fetch('children').first))}"
      else
        "return #{expression(node)}"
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
    def initialize(request, kotlinc: nil)
      @request = request
      @source = request.fetch("source")
      @source_text = @source.fetch("text")
      @source_sha = @source.fetch("content_sha256")
      @stage = request.fetch("options").fetch("stage")
      @max_steps = request.fetch("options").fetch("max_steps")
      @kotlinc = kotlinc || ENV["ML50_KOTLINC"] || "kotlinc"
      @java = ENV["ML50_JAVA"] || "java"
      @diagnostics = []
      @runtime_version = nil
    end

    def run
      @runtime_version = detect_runtime_version
      response = base_response
      begin
        if @runtime_version.nil?
          raise Blocked, "kotlinc is not available: #{@kotlinc}"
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
        "language" => "kotlin",
        "adapter" => {
          "id" => ADAPTER_ID,
          "version" => ADAPTER_VERSION,
          "runtime" => { "name" => "kotlinc", "version" => @runtime_version || "unavailable" }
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
      out, err, status = capture([@kotlinc, "-version"])
      return nil unless status && status.success?

      output = [out, err].join(" ")
      match = output.match(/kotlinc(?:-jvm)?\s+(\d+\.\d+(?:\.\d+)?)/i) ||
              output.match(/Kotlin[^\d]*(\d+\.\d+(?:\.\d+)?)/i)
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
      Dir.mktmpdir("ml50-kotlin-") do |dir|
        source_path = File.join(dir, "Input.kt")
        File.binwrite(source_path, @source_text)
        classes_dir = File.join(dir, "classes")
        ir_dir = File.join(dir, "ir")
        FileUtils.mkdir_p(classes_dir)
        FileUtils.mkdir_p(ir_dir)
        out, err, status = capture([
          @kotlinc,
          "-Xdump-directory=#{ir_dir}",
          "-Xphases-to-dump-before=JvmValidateIrBeforeLowering",
          "-d", classes_dir, source_path
        ])
        if status.nil?
          raise Blocked, "kotlinc could not be spawned: #{err}"
        end
        unless status.success?
          code, message, span = kotlinc_diagnostic([err, out].join("\n"), dir)
          raise Rejected, diagnostic(code, message, span)
        end

        class_files = Dir.glob(File.join(classes_dir, "**", "*.class")).sort
        if class_files.empty?
          raise Unsupported, diagnostic("E_COMPILER_OUTPUT", "kotlinc produced no class files", nil, severity: "unsupported")
        end

        builder = Builder.new(@source_text, @source_sha)
        program_node = Parser.new(builder, Lexer.new(builder, @source_text).tokenize).parse
        expected_descriptor = program_node.fetch("type").fetch("id") == "t_integer" ? "()J" : "()Z"

        eval_descriptor = nil
        class_infos = []
        class_files.each do |path|
          bytes = File.binread(path)
          methods = begin
            ClassReader.new(bytes).methods
          rescue ClassFileError => e
            raise Unsupported, diagnostic("E_COMPILER_OUTPUT", "cannot parse compiled class #{File.basename(path)}: #{e.message}", nil, severity: "unsupported")
          end
          method = methods.find { |name, descriptor| name == "eval" && descriptor.start_with?("()") }
          eval_descriptor = method[1] if method
          class_infos << { "name" => File.basename(path), "sha256" => ML50KotlinAdapter.sha256(bytes) }
        end
        unless eval_descriptor
          raise Unsupported, diagnostic("E_COMPILER_OUTPUT", "kotlinc output has no eval method", nil, severity: "unsupported")
        end
        output_type = case eval_descriptor
                      when "()J" then "t_integer"
                      when "()Z" then "t_boolean"
                      else
                        raise Unsupported, diagnostic("E_UNSUPPORTED_SYNTAX", "compiled eval descriptor #{eval_descriptor.inspect} is outside kotlin-jvm-subset/1", nil, severity: "unsupported")
                      end
        unless eval_descriptor == expected_descriptor && output_type == program_node.fetch("type").fetch("id")
          raise Rejected, diagnostic("E_TYPE_MISMATCH", "compiled JVM descriptor differs from source IR", program_node.fetch("span"))
        end

        ir_files = Dir.glob(File.join(ir_dir, "**", "*.ir")).sort
        ir_bytes = ir_files.empty? ? nil : File.binread(ir_files.first)
        ir_sha256 = ir_bytes ? ML50KotlinAdapter.sha256(ir_bytes) : nil
        combined_digest = ML50KotlinAdapter.sha256(class_infos.map { |info| "#{info['name']}:#{info['sha256']}" }.join("\n"))

        nodes = builder.nodes.sort_by { |node| node.fetch("id")[1..].to_i }
        program = {
          "schema_version" => IR_SCHEMA,
          "language" => "kotlin",
          "entry" => program_node.fetch("id"),
          "nodes" => nodes,
          "types" => TYPE_TABLE,
          "symbols" => builder.symbols,
          "result_type" => program_node.fetch("type").fetch("id"),
          "compiled" => {
            "eval_descriptor" => eval_descriptor,
            "class_digest" => combined_digest,
            "ir_digest" => ir_sha256
          }
        }
        response["program"] = program
        artifacts = {
          "classes" => {
            "language" => "kotlin",
            "files" => class_infos,
            "sha256" => combined_digest,
            "eval_descriptor" => eval_descriptor
          }
        }
        if ir_sha256
          artifacts["kotlin_ir"] = {
            "language" => "kotlin",
            "sha256" => ir_sha256,
            "byte_size" => ir_bytes.bytesize
          }
        end
        response["artifacts"] = artifacts

        if %w[lower emit execute all].include?(@stage)
          lowerer = Lowerer.new(nodes, builder.symbols)
          result_register = lowerer.lower(program_node)
          program["lowered"] = {
            "schema_version" => LIR_SCHEMA,
            "language" => "kotlin",
            "instructions" => lowerer.instructions,
            "result" => result_register,
            "result_type" => program.fetch("result_type"),
            "class_digest" => combined_digest
          }
        end

        if %w[emit all].include?(@stage)
          emitted = Emitter.new(nodes, builder.symbols).emit(program_node)
          response["artifacts"]["emitted"] = {
            "language" => "kotlin",
            "text" => emitted,
            "sha256" => ML50KotlinAdapter.sha256(emitted.b)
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

    def execute_native(dir)
      wrapper = @source_text.dup
      wrapper << "\n" unless wrapper.end_with?("\n")
      wrapper << "fun main() {\n    println(eval())\n}\n"
      exec_path = File.join(dir, "Exec.kt")
      jar_path = File.join(dir, "app.jar")
      File.binwrite(exec_path, wrapper)
      out, err, status = capture([@kotlinc, "-include-runtime", "-d", jar_path, exec_path])
      unless status && status.success? && File.file?(jar_path)
        detail = err.strip.empty? ? out.strip : err.strip
        raise Rejected, diagnostic("E_RUNTIME", "native Kotlin compilation failed: #{detail[0, 300]}", nil)
      end
      out, err, status = capture([@java, "-jar", jar_path])
      unless status && status.success?
        detail = err.strip.empty? ? out.strip : err.strip
        raise Rejected, diagnostic("E_RUNTIME", "native JVM execution failed: #{detail[0, 300]}", nil)
      end
      text = out.strip
      return [true, "boolean"] if text == "true"
      return [false, "boolean"] if text == "false"
      return [text.to_i, "integer"] if text.match?(/\A-?\d+\z/)

      raise Rejected, diagnostic("E_RUNTIME", "unexpected native Kotlin output #{text.inspect}", nil)
    end

    def kotlinc_diagnostic(output, dir)
      line = output.lines.find { |candidate| candidate.include?("error:") } || output.lines.first.to_s
      match = line.match(/(.+?\.kt):(\d+):(\d+):\s*(?:error:\s*)?(.+)/)
      message = (match ? match[4] : line).to_s.strip.gsub(dir, "{tmp}")
      code = if message.match?(/unresolved reference|cannot find/i)
               "E_UNRESOLVED_SYMBOL"
             elsif message.match?(/type mismatch|cannot be applied|none of the following|inapplicable|required|expected/i)
               "E_TYPE_MISMATCH"
             else
               "E_PARSE_ERROR"
             end
      span = nil
      if match
        span = ML50KotlinAdapter.point_span(@source_text, @source_sha, match[2].to_i, match[3].to_i - 1)
      end
      [code, message.empty? ? "kotlinc rejected the source" : message[0, 300], span]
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
        "runtime" => { "name" => "kotlinc", "version" => "unavailable" }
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

  def self.validate_and_run(request, protocol, kotlinc)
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
    if language != "kotlin"
      return protocol_response(request, "E_ADAPTER_MISROUTING", "Kotlin adapter received language #{language.inspect}")
    end
    if request["adapter_id"] != ADAPTER_ID
      return protocol_response(request, "E_ADAPTER_MISROUTING", "Kotlin adapter received adapter_id #{request['adapter_id'].inspect}")
    end

    Adapter.new(request, kotlinc: kotlinc).run
  end

  def self.parse_argv(argv)
    options = {}
    index = 0
    while index < argv.length
      case argv[index]
      when "--protocol-version" then options[:protocol] = argv[index + 1]; index += 2
      when "--request" then options[:request] = argv[index + 1]; index += 2
      when "--response" then options[:response] = argv[index + 1]; index += 2
      when "--kotlinc" then options[:kotlinc] = argv[index + 1]; index += 2
      when "--help"
        puts "usage: adapter.rb --protocol-version 1 --request REQ.json --response RES.json [--kotlinc PATH]"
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
      validate_and_run(request, options[:protocol].to_i, options[:kotlinc])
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

exit ML50KotlinAdapter.main(ARGV) if $PROGRAM_NAME == __FILE__
