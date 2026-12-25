#!/usr/bin/env ruby
# frozen_string_literal: true

# ML50 Ruby adapter — implements the versioned adapter CLI contract for a small
# Ruby subset.  It is deliberately self-contained: the host validates the JSON
# it writes, and this file does not import host code.

require "digest"
require "json"
require "prism"

module ML50RubyAdapter
  IR_SCHEMA = "ml50.ir/1"
  REQUEST_SCHEMA = "ml50.adapter-request/1"
  LIR_SCHEMA = "ml50.lir/1"
  PROTOCOL_VERSION = 1
  ADAPTER_ID = "ml50-ruby"
  ADAPTER_VERSION = "1.0.0"
  NODE_HASH_SCHEMA = "ml50.node/1"
  BINARY_OPS = %w[+ - * / % < <= > >= == !=].freeze
  ARITHMETIC_OPS = %w[+ - * / %].freeze
  HASH_PATTERN = /\A[0-9a-f]{64}\z/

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

  def scalar_json(value)
    JSON.generate(value)
  end

  def node_content(node)
    case node.fetch("kind")
    when "literal" then "literal:#{node.fetch('value_kind')}:#{scalar_json(node.fetch('value'))}"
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

  def type_for(kind)
    {
      "integer" => { "id" => "t_integer", "kind" => "integer", "name" => "Integer" },
      "string" => { "id" => "t_string", "kind" => "string", "name" => "String" },
      "boolean" => { "id" => "t_boolean", "kind" => "boolean", "name" => "Boolean" },
      "unit" => { "id" => "t_unit", "kind" => "unit", "name" => "Unit" }
    }.fetch(kind)
  end

  class ParseFailure < StandardError; end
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

  class Builder
    attr_reader :nodes, :symbols, :diagnostics

    def initialize(source, source_sha)
      @source = source
      @source_sha = source_sha
      @nodes = []
      @symbols = []
      @diagnostics = []
      @node_counter = 0
      @symbol_counter = 0
      @scopes = {}
    end

    def span_for(location)
      {
        "start_line" => location.start_line,
        "start_column" => location.start_column,
        "start_byte" => location.start_offset,
        "end_line" => location.end_line,
        "end_column" => location.end_column,
        "end_byte" => location.end_offset,
        "source_sha256" => @source_sha
      }
    end

    def diagnostic(code, message, location, severity: "error")
      {
        "code" => code,
        "severity" => severity,
        "message" => message,
        "span" => span_for(location)
      }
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
      node["content_hash"] = ML50RubyAdapter.node_hash(node)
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

    def symbol_for(name)
      @scopes[name]
    end

    def literal(value, location)
      value_kind, type_kind = case value
                              when Integer then ["integer", "integer"]
                              when String then ["string", "string"]
                              when TrueClass, FalseClass then ["boolean", "boolean"]
                              else raise Unsupported, diagnostic("E_UNSUPPORTED_SYNTAX", "unsupported literal", location, severity: "unsupported")
                              end
      add_node(kind: "literal", span: span_for(location), type_id: ML50RubyAdapter.type_for(type_kind)["id"],
               symbol: { "role" => "none" }, children: [],
               extra: { "value_kind" => value_kind, "value" => value })
    end

    def variable(name, location)
      symbol = symbol_for(name)
      unless symbol
        raise Rejected, diagnostic("E_UNDEFINED_SYMBOL", "undefined local variable #{name.inspect}", location)
      end

      add_node(kind: "variable", span: span_for(location), type_id: symbol.fetch("type_id"),
               symbol: { "id" => symbol.fetch("id"), "role" => "reference" }, children: [])
    end

    def binary(operator, left, right, location)
      unless BINARY_OPS.include?(operator)
        raise Unsupported, diagnostic("E_UNSUPPORTED_SYNTAX", "unsupported operator #{operator.inspect}", location, severity: "unsupported")
      end
      left_type = left.fetch("type").fetch("id")
      right_type = right.fetch("type").fetch("id")
      if ARITHMETIC_OPS.include?(operator)
        unless left_type == "t_integer" && right_type == "t_integer"
          raise Rejected, diagnostic("E_TYPE_MISMATCH", "operator #{operator} requires integers", location)
        end
        result_type = "t_integer"
      else
        unless left_type == right_type
          raise Rejected, diagnostic("E_TYPE_MISMATCH", "comparison operands must have the same type", location)
        end
        result_type = "t_boolean"
      end
      add_node(kind: "binary", span: span_for(location), type_id: result_type,
               symbol: { "role" => "operator", "name" => operator },
               children: [left.fetch("id"), right.fetch("id")],
               extra: { "operator" => operator })
    end

    def let(name, value_node, location)
      symbol = { "role" => "none" }
      node = add_node(kind: "let", span: span_for(location), type_id: value_node.fetch("type").fetch("id"),
                      symbol: symbol, children: [value_node.fetch("id")], extra: { "name" => name })
      definition = define_symbol(name, node, value_node.fetch("type").fetch("id"))
      node["symbol"] = { "id" => definition.fetch("id"), "role" => "definition" }
      node["content_hash"] = ML50RubyAdapter.node_hash(node)
      node
    end

    def program(statements, location)
      result_type = statements.empty? ? "t_unit" : statements.last.fetch("type").fetch("id")
      add_node(kind: "program", span: span_for(location), type_id: result_type,
               symbol: { "role" => "none" }, children: statements.map { |statement| statement.fetch("id") })
    end
  end

  class Parser
    def initialize(builder, source)
      @builder = builder
      @source = source
    end

    def parse(prism_program)
      statements = prism_program.statements.body.map { |statement| statement(statement) }
      raise Rejected, @builder.diagnostic("E_EMPTY_PROGRAM", "program has no expressions", prism_program.location) if statements.empty?

      @builder.program(statements, prism_program.location)
    end

    private

    def statement(node)
      case node
      when Prism::LocalVariableWriteNode
        value = expression(node.value)
        @builder.let(node.name.to_s, value, node.location)
      else
        expression(node)
      end
    end

    def expression(node)
      case node
      when Prism::IntegerNode
        @builder.literal(node.value, node.location)
      when Prism::StringNode
        @builder.literal(node.unescaped, node.location)
      when Prism::TrueNode
        @builder.literal(true, node.location)
      when Prism::FalseNode
        @builder.literal(false, node.location)
      when Prism::LocalVariableReadNode
        @builder.variable(node.name.to_s, node.location)
      when Prism::ParenthesesNode
        body = node.body
        body = body.body.first if body.respond_to?(:body) && body.body.is_a?(Array)
        raise Unsupported, @builder.diagnostic("E_UNSUPPORTED_SYNTAX", "unsupported parenthesised expression", node.location, severity: "unsupported") unless body

        expression(body)
      when Prism::CallNode
        binary_call(node)
      else
        raise Unsupported, @builder.diagnostic("E_UNSUPPORTED_SYNTAX",
                                              "unsupported Ruby node #{node.class.name.split('::').last}",
                                              node.location, severity: "unsupported")
      end
    end

    def binary_call(node)
      operator = node.name.to_s
      if node.receiver.nil? && node.arguments.nil? && node.block.nil?
        return @builder.variable(operator, node.location)
      end
      unless BINARY_OPS.include?(operator) && node.receiver && node.arguments && node.arguments.arguments.length == 1
        raise Unsupported, @builder.diagnostic("E_UNSUPPORTED_SYNTAX", "unsupported call #{operator.inspect}", node.location, severity: "unsupported")
      end

      left = expression(node.receiver)
      right = expression(node.arguments.arguments.first)
      @builder.binary(operator, left, right, node.location)
    end
  end

  class Lowerer
    attr_reader :instructions

    def initialize(nodes, symbols)
      @nodes = nodes.each_with_object({}) { |node, out| out[node.fetch("id")] = node }
      @symbols = symbols.each_with_object({}) { |symbol, out| out[symbol.fetch("name")] = symbol }
      @instructions = []
      @register_counter = 0
      @names_by_symbol = symbols.each_with_object({}) { |symbol, out| out[symbol.fetch("id")] = symbol.fetch("name") }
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

  class Evaluator
    StepLimit = Class.new(StandardError)

    def initialize(instructions, symbols, max_steps)
      @instructions = instructions
      @symbols = symbols.each_with_object({}) { |symbol, out| out[symbol.fetch("id")] = symbol }
      @max_steps = max_steps
    end

    def execute
      registers = {}
      environment = {}
      steps = 0
      result = nil
      @instructions.each do |instruction|
        steps += 1
        raise StepLimit if steps > @max_steps

        value = case instruction.fetch("op")
                when "const" then instruction["value"]
                when "load" then environment.fetch(instruction.fetch("symbol_id"))
                when "binary" then apply_binary(instruction.fetch("operator"), registers.fetch(instruction.fetch("left")), registers.fetch(instruction.fetch("right")))
                when "store"
                  environment[instruction.fetch("symbol_id")] = registers.fetch(instruction.fetch("src"))
                  registers.fetch(instruction.fetch("src"))
                when "return" then registers.fetch(instruction.fetch("src"))
                else raise ArgumentError, "unknown op"
                end
        registers[instruction.fetch("dst")] = value
        result = value if instruction.fetch("op") == "return"
      end
      { "value" => result, "steps" => steps }
    end

    private

    def apply_binary(operator, left, right)
      case operator
      when "+" then left + right
      when "-" then left - right
      when "*" then left * right
      when "/" then left / right
      when "%" then left % right
      when "<" then left < right
      when "<=" then left <= right
      when ">" then left > right
      when ">=" then left >= right
      when "==" then left == right
      when "!=" then left != right
      else raise ArgumentError, "unknown operator"
      end
    end
  end

  class Emitter
    def initialize(nodes, symbols)
      @nodes = nodes.each_with_object({}) { |node, out| out[node.fetch("id")] = node }
      @symbols = symbols.each_with_object({}) { |symbol, out| out[symbol.fetch("id")] = symbol }
    end

    def emit(program)
      lines = program.fetch("children").map { |child_id| statement(@nodes.fetch(child_id)) }
      lines.join("\n") + "\n"
    end

    private

    def statement(node)
      case node.fetch("kind")
      when "let" then "#{node.fetch('name')} = #{expression(@nodes.fetch(node.fetch('children').first))}"
      else expression(node)
      end
    end

    def expression(node)
      case node.fetch("kind")
      when "literal" then literal(node)
      when "variable" then @symbols.fetch(node.fetch("symbol").fetch("id")).fetch("name")
      when "binary"
        "(#{expression(@nodes.fetch(node.fetch('children')[0]))} #{node.fetch('operator')} #{expression(@nodes.fetch(node.fetch('children')[1]))})"
      else raise ArgumentError, "cannot emit #{node['kind']}"
      end
    end

    def literal(node)
      case node.fetch("value_kind")
      when "integer" then node.fetch("value").to_s
      when "string" then node.fetch("value").inspect
      when "boolean" then node.fetch("value") ? "true" : "false"
      else raise ArgumentError, "unknown literal"
      end
    end
  end

  class Adapter
    def initialize(request)
      @request = request
      @source = request.fetch("source")
      @source_text = @source.fetch("text")
      @source_sha = @source.fetch("content_sha256")
      @stage = request.fetch("options").fetch("stage")
      @max_steps = request.fetch("options").fetch("max_steps")
      @diagnostics = []
    end

    def run
      response = base_response
      case @stage
      when "parse", "typecheck", "diagnostics", "lower", "emit", "execute", "all"
        build(response)
      else
        add_diagnostic("E_STAGE", "unknown stage #{@stage.inspect}", nil, severity: "error")
        rejected(response)
      end
      response
    rescue Unsupported => e
      @diagnostics << e.diagnostic
      unsupported(response || base_response)
    rescue Rejected => e
      @diagnostics << e.diagnostic
      rejected(response || base_response)
    end

    private

    def base_response
      {
        "schema_version" => IR_SCHEMA,
        "protocol_version" => PROTOCOL_VERSION,
        "request_id" => @request.fetch("request_id"),
        "language" => "ruby",
        "adapter" => {
          "id" => ADAPTER_ID,
          "version" => ADAPTER_VERSION,
          "runtime" => { "name" => "ruby", "version" => RUBY_VERSION }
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

    def build(response)
      parsed = Prism.parse(@source_text)
      unless parsed.errors.empty?
        error = parsed.errors.first
        add_diagnostic("E_PARSE_ERROR", error.message, error.location)
        return rejected(response)
      end

      builder = Builder.new(@source_text, @source_sha)
      program_node = Parser.new(builder, @source_text).parse(parsed.value)
      @diagnostics.concat(builder.diagnostics)
      nodes = builder.nodes.sort_by { |node| node.fetch("id")[1..].to_i }
      program = {
        "schema_version" => IR_SCHEMA,
        "language" => "ruby",
        "entry" => program_node.fetch("id"),
        "nodes" => nodes,
        "types" => [ML50RubyAdapter.type_for("integer"), ML50RubyAdapter.type_for("string"),
                    ML50RubyAdapter.type_for("boolean"), ML50RubyAdapter.type_for("unit")],
        "symbols" => builder.symbols,
        "result_type" => program_node.fetch("type").fetch("id")
      }
      response["program"] = program

      if %w[lower emit execute all].include?(@stage)
        lowerer = Lowerer.new(nodes, builder.symbols)
        result_register = lowerer.lower(program_node)
        program["lowered"] = {
          "schema_version" => LIR_SCHEMA,
          "language" => "ruby",
          "instructions" => lowerer.instructions,
          "result" => result_register,
          "result_type" => program.fetch("result_type")
        }
      end

      if %w[emit all].include?(@stage)
        emitted = Emitter.new(nodes, builder.symbols).emit(program_node)
        response["artifacts"] = {
          "emitted" => {
            "language" => "ruby",
            "text" => emitted,
            "sha256" => ML50RubyAdapter.sha256(emitted.b)
          }
        }
      end

      if %w[execute all].include?(@stage)
        return rejected(response) unless execute(response, program)
      end

      response["status"] = "ok"
      response["diagnostics"] = @diagnostics.sort_by { |diagnostic| diagnostic.dig("span", "start_byte") || -1 }
      response
    end

    def execute(response, program)
      evaluator = Evaluator.new(program.fetch("lowered").fetch("instructions"), program.fetch("symbols"), @max_steps)
      result = evaluator.execute
      value = result.fetch("value")
      value_kind = case value
                   when Integer then "integer"
                   when String then "string"
                   when TrueClass, FalseClass then "boolean"
                   when nil then "unit"
                   else "unknown"
                   end
      response["execution"] = {
        "status" => "ok",
        "value" => value,
        "value_kind" => value_kind,
        "steps" => result.fetch("steps")
      }
      true
    rescue Evaluator::StepLimit
      add_diagnostic("E_STEP_LIMIT", "execution exceeded #{@max_steps} steps", nil)
      response["execution"] = { "status" => "error", "value" => nil, "steps" => @max_steps, "code" => "E_STEP_LIMIT" }
      false
    rescue ZeroDivisionError
      add_diagnostic("E_RUNTIME", "division by zero", nil)
      response["execution"] = { "status" => "error", "value" => nil, "steps" => 0, "code" => "E_RUNTIME" }
      false
    end

    def add_diagnostic(code, message, location, severity: "error")
      diagnostic = { "code" => code, "severity" => severity, "message" => message }
      diagnostic["span"] = {
        "start_line" => location.start_line,
        "start_column" => location.start_column,
        "start_byte" => location.start_offset,
        "end_line" => location.end_line,
        "end_column" => location.end_column,
        "end_byte" => location.end_offset,
        "source_sha256" => @source_sha
      } if location
      @diagnostics << diagnostic
    end

    def rejected(response)
      response["status"] = "rejected"
      response["program"] = nil
      response["artifacts"] = {}
      response["diagnostics"] = @diagnostics
      response
    end

    def unsupported(response)
      response["status"] = "unsupported"
      response["program"] = nil
      response["artifacts"] = {}
      response["diagnostics"] = @diagnostics
      response
    end
  end

  def self.parse_argv(argv)
    options = {}
    index = 0
    while index < argv.length
      case argv[index]
      when "--protocol-version" then options[:protocol] = argv[index + 1]; index += 2
      when "--request" then options[:request] = argv[index + 1]; index += 2
      when "--response" then options[:response] = argv[index + 1]; index += 2
      when "--help"
        puts "usage: adapter.rb --protocol-version 1 --request REQ.json --response RES.json"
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

    response_path = options[:response]
    response = begin
      validate_and_run(request, options[:protocol].to_i)
    rescue StandardError => e
      $stderr.puts("adapter failure: #{e.class}: #{e.message}")
      $stderr.puts(e.backtrace.first(5).join("\n"))
      $stderr.flush
      return 70
    end
    File.binwrite(response_path, json_dump(response) + "\n")
    case response["status"]
    when "ok" then 0
    when "rejected" then 2
    when "unsupported"
      response["schema_version"] == IR_SCHEMA && response["diagnostics"].any? { |d| d["code"] == "E_UNSUPPORTED_SCHEMA_VERSION" } ? 3 : 4
    when "blocked" then 5
    else 70
    end
  end

  def self.validate_and_run(request, protocol)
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
    if language != "ruby"
      return protocol_response(request, "E_ADAPTER_MISROUTING", "Ruby adapter received language #{language.inspect}")
    end
    if request["adapter_id"] != ADAPTER_ID
      return protocol_response(request, "E_ADAPTER_MISROUTING", "Ruby adapter received adapter_id #{request['adapter_id'].inspect}")
    end

    Adapter.new(request).run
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
        "runtime" => { "name" => "ruby", "version" => RUBY_VERSION }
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
      "diagnostics" => [{ "code" => code,
                          "severity" => unsupported_version ? "unsupported" : "error",
                          "message" => message }]
    }
  end
end

exit ML50RubyAdapter.main(ARGV) if $PROGRAM_NAME == __FILE__
