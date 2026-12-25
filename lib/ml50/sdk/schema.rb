# frozen_string_literal: true

require "json"
require_relative "version"
require_relative "canonical_json"
require_relative "diagnostics"

module ML50
  module SDK
    # Structural validation for the versioned adapter request/response contract.
    # Validation never executes adapter code and never repairs a response: a
    # missing span/type/symbol/hash, an unknown node, or an unknown schema
    # version yields errors and the caller fails closed.
    module Schema
      HASH_PATTERN = /\A[0-9a-f]{64}\z/
      SPAN_FIELDS = %w[start_line start_column start_byte end_line end_column end_byte source_sha256].freeze
      NODE_REQUIRED = %w[id kind span type symbol children content_hash].freeze

      class Result
        attr_reader :errors, :warnings

        def initialize
          @errors = []
          @warnings = []
        end

        def add(code, message, path = "$")
          @errors << { "code" => code, "message" => message, "path" => path }
          self
        end

        def warn(code, message, path = "$")
          @warnings << { "code" => code, "message" => message, "path" => path }
          self
        end

        def valid?
          @errors.empty?
        end

        def codes
          @errors.map { |error| error.fetch("code") }.uniq
        end
      end

      module_function

      def validate_request(request)
        result = Result.new
        unless request.is_a?(Hash)
          return result.add("E_REQUEST_NOT_OBJECT", "request must be a JSON object")
        end
        unless request["schema_version"] == REQUEST_SCHEMA_VERSION
          result.add("E_UNSUPPORTED_SCHEMA_VERSION",
                     "request schema_version must be #{REQUEST_SCHEMA_VERSION.inspect}")
        end
        unless request["protocol_version"].eql?(PROTOCOL_VERSION)
          result.add("E_UNSUPPORTED_PROTOCOL_VERSION",
                     "protocol_version must be #{PROTOCOL_VERSION}")
        end
        result.add("E_REQUEST_ID", "request_id must be a non-empty string") unless nonempty_string?(request["request_id"])
        result.add("E_LANGUAGE", "language must be a non-empty string") unless nonempty_string?(request["language"])
        result.add("E_ADAPTER_ID", "adapter_id must be a non-empty string") unless nonempty_string?(request["adapter_id"])

        source = request["source"]
        unless source.is_a?(Hash)
          result.add("E_MISSING_SOURCE", "source object is required")
          return result
        end
        text = source["text"]
        result.add("E_SOURCE_TEXT", "source.text must be a string") unless text.is_a?(String)
        result.add("E_SOURCE_NAME", "source.name must be a non-empty string") unless nonempty_string?(source["name"])
        unless hash_string?(source["content_sha256"])
          result.add("E_MISSING_HASH", "source.content_sha256 must be a 64 character lowercase hex digest")
        end
        if text.is_a?(String) && source["content_sha256"].is_a?(String)
          actual = CanonicalJSON.sha256(text.b)
          unless source["content_sha256"] == actual
            result.add("E_SOURCE_HASH_MISMATCH", "source.content_sha256 does not match source.text")
          end
          result.add("E_SOURCE_SIZE", "source.byte_size must equal source.text bytesize") unless source["byte_size"].eql?(text.bytesize)
        elsif !source["byte_size"].is_a?(Integer)
          result.add("E_SOURCE_SIZE", "source.byte_size must be an integer")
        end

        options = request["options"]
        if options.is_a?(Hash)
          unless STAGES.include?(options["stage"])
            result.add("E_STAGE", "options.stage must be one of #{STAGES.join(', ')}")
          end
          max_steps = options["max_steps"]
          unless max_steps.is_a?(Integer) && max_steps.between?(1, 1_000_000)
            result.add("E_MAX_STEPS", "options.max_steps must be an integer in 1..1000000")
          end
        else
          result.add("E_OPTIONS", "options object is required")
        end
        result
      end

      def validate_response(response, request: nil)
        result = Result.new
        unless response.is_a?(Hash)
          return result.add("E_RESPONSE_NOT_OBJECT", "response must be a JSON object")
        end
        unless response["schema_version"] == IR_SCHEMA_VERSION
          result.add("E_UNSUPPORTED_SCHEMA_VERSION",
                     "response schema_version must be #{IR_SCHEMA_VERSION.inspect}")
        end
        unless response["protocol_version"].eql?(PROTOCOL_VERSION)
          result.add("E_UNSUPPORTED_PROTOCOL_VERSION",
                     "protocol_version must be #{PROTOCOL_VERSION}")
        end
        result.add("E_REQUEST_ID", "request_id must be a non-empty string") unless nonempty_string?(response["request_id"])
        result.add("E_LANGUAGE", "language must be a non-empty string") unless nonempty_string?(response["language"])
        validate_adapter(response["adapter"], result)

        status = response["status"]
        result.add("E_ADAPTER_STATUS", "status must be one of #{ADAPTER_STATUSES.join(', ')}") unless ADAPTER_STATUSES.include?(status)
        unless STAGES.include?(response["stage"])
          result.add("E_STAGE", "stage must be one of #{STAGES.join(', ')}")
        end

        source = response["source"]
        unless source.is_a?(Hash)
          result.add("E_MISSING_SOURCE", "source object is required")
          source = {}
        end
        result.add("E_SOURCE_NAME", "source.name must be a non-empty string") unless nonempty_string?(source["name"])
        unless hash_string?(source["content_sha256"])
          result.add("E_MISSING_HASH", "source.content_sha256 must be a 64 character lowercase hex digest")
        end
        result.add("E_SOURCE_SIZE", "source.byte_size must be a non-negative integer") unless source["byte_size"].is_a?(Integer) && source["byte_size"] >= 0

        diagnostics = response["diagnostics"]
        if diagnostics.nil?
          result.add("E_DIAGNOSTICS", "diagnostics must be an array")
          diagnostics = []
        elsif !diagnostics.is_a?(Array)
          result.add("E_DIAGNOSTICS", "diagnostics must be an array")
          diagnostics = []
        else
          validate_diagnostics(diagnostics, source, result)
        end

        if request
          if request["request_id"] != response["request_id"]
            result.add("E_REQUEST_ID_MISMATCH", "response request_id does not match the request")
          end
          if request["adapter_id"] && request["adapter_id"] != response.dig("adapter", "id")
            result.add("E_ADAPTER_ID_MISMATCH", "response adapter.id does not match the request")
          end
          if request["language"] != response["language"]
            result.add("E_ADAPTER_MISROUTING",
                       "response language #{response['language'].inspect} does not match requested language #{request['language'].inspect}")
          end
          if request.dig("options", "stage") && request.dig("options", "stage") != response["stage"]
            result.add("E_STAGE_MISMATCH", "response stage does not match the requested stage")
          end
          request_source = request["source"] || {}
          expected_size = request_source["text"].is_a?(String) ? request_source["text"].bytesize : request_source["byte_size"]
          unless source["byte_size"].eql?(expected_size)
            result.add("E_SOURCE_SIZE", "response source size does not match the request")
          end
          unless request_source["content_sha256"] == source["content_sha256"]
            result.add("E_SOURCE_HASH_MISMATCH", "response source hash does not match the request source hash")
          end
          if request_source["name"] != source["name"]
            result.add("E_SOURCE_NAME_MISMATCH", "response source name does not match the request source name")
          end
        end

        program = response["program"]
        if status == "ok"
          if program.nil?
            result.add("E_MISSING_PROGRAM", "status ok requires a program")
          else
            validate_program(program, response, result)
          end
          if diagnostics.any? { |diagnostic| diagnostic["severity"] == "error" }
            result.add("E_OK_WITH_ERROR", "status ok cannot carry error diagnostics")
          end
          validate_artifacts(response, result, require_all: %w[emit all].include?(response["stage"]))
          validate_stage_requirements(response, result)
          validate_execution(response, request, result)
        elsif %w[rejected unsupported].include?(status)
          unless diagnostics.any? { |diagnostic| %w[error unsupported].include?(diagnostic["severity"]) }
            result.add("E_DIAGNOSTICS_REQUIRED", "status #{status} requires an error or unsupported diagnostic")
          end
          result.add("E_PROGRAM_NOT_ALLOWED", "status #{status} must not claim a program") unless program.nil?
        elsif status == "blocked"
          unless diagnostics.any? { |diagnostic| diagnostic["severity"] == "unsupported" }
            result.add("E_DIAGNOSTICS_REQUIRED", "status blocked requires an unsupported diagnostic")
          end
          result.add("E_PROGRAM_NOT_ALLOWED", "status blocked must not claim a program") unless program.nil?
        end
        result
      end

      def validate_adapter(adapter, result)
        unless adapter.is_a?(Hash)
          result.add("E_ADAPTER", "adapter object is required")
          return
        end
        result.add("E_ADAPTER", "adapter.id must be a non-empty string") unless nonempty_string?(adapter["id"])
        result.add("E_ADAPTER", "adapter.version must be a non-empty string") unless nonempty_string?(adapter["version"])
        runtime = adapter["runtime"]
        unless runtime.is_a?(Hash) && nonempty_string?(runtime["name"]) && nonempty_string?(runtime["version"])
          result.add("E_ADAPTER", "adapter.runtime must carry name and version")
        end
      end

      def validate_program(program, response, result)
        unless program.is_a?(Hash)
          result.add("E_PROGRAM", "program must be an object")
          return
        end
        unless program["schema_version"] == IR_SCHEMA_VERSION
          result.add("E_UNSUPPORTED_SCHEMA_VERSION", "program schema_version must be #{IR_SCHEMA_VERSION.inspect}")
        end
        if response["language"] != program["language"]
          result.add("E_ADAPTER_MISROUTING", "program.language does not match response.language")
        end

        types = validate_types(program["types"], result)
        symbols = validate_symbols(program["symbols"], types, result)
        nodes = program["nodes"]
        unless nodes.is_a?(Array) && !nodes.empty?
          result.add("E_PROGRAM_NODES", "program.nodes must be a non-empty array")
          return
        end

        node_map = {}
        nodes.each_with_index do |node, index|
          path = "$.program.nodes[#{index}]"
          unless node.is_a?(Hash)
            result.add("E_NODE_NOT_OBJECT", "node must be an object", path)
            next
          end
          NODE_REQUIRED.each do |field|
            next unless node[field].nil?

            code = {
              "span" => "E_MISSING_SPAN",
              "type" => "E_MISSING_TYPE",
              "symbol" => "E_MISSING_SYMBOL",
              "content_hash" => "E_MISSING_HASH",
              "children" => "E_MISSING_CHILDREN"
            }.fetch(field, "E_MISSING_NODE_FIELD")
            result.add(code, "node is missing #{field}", path)
          end
          id = node["id"]
          unless nonempty_string?(id)
            result.add("E_NODE_ID", "node.id must be a non-empty string", path)
            next
          end
          if node_map.key?(id)
            result.add("E_DUPLICATE_NODE", "duplicate node id #{id.inspect}", path)
          else
            node_map[id] = node
          end

          kind = node["kind"]
          if kind.nil?
            next
          elsif !NODE_KINDS.include?(kind)
            result.add("E_UNKNOWN_NODE", "unknown node kind #{kind.inspect}", path)
            next
          end

          validate_span(node["span"], response.dig("source", "content_sha256"), response.dig("source", "byte_size"), result, path)
          validate_type(node["type"], types, result, path)
          validate_symbol(node["symbol"], symbols, result, path)
          if !node["children"].is_a?(Array) || !node["children"].all? { |child| nonempty_string?(child) }
            result.add("E_MISSING_CHILDREN", "node.children must be an array of node ids", path)
          end
          validate_node_shape(node, result, path, program["language"])

          if node["content_hash"].nil?
            next
          elsif !hash_string?(node["content_hash"])
            result.add("E_HASH_FORMAT", "node.content_hash must be a 64 character lowercase hex digest", path)
          else
            begin
              expected = NodeHash.digest(node)
            rescue KeyError, ArgumentError => e
              result.add("E_NODE_HASH_INPUT", "node hash cannot be recomputed: #{e.message}", path)
              next
            end
            unless node["content_hash"] == expected
              result.add("E_NODE_HASH_MISMATCH", "node.content_hash does not match the node payload", path)
            end
          end
        end

        validate_graph(node_map, program, result)
        validate_symbol_consistency(node_map, symbols, result)
        validate_lowered(program["lowered"], program, node_map, symbols, types, result)
        if response["status"] == "ok"
          node_map.each do |id, node|
            type_id = node.dig("type", "id")
            if types[type_id] && types[type_id]["kind"] == "unknown"
              result.add("E_UNKNOWN_TYPE", "status ok cannot claim an unknown node type", "$.program.nodes[#{id}]")
            end
          end
          symbols.each do |symbol_id, symbol|
            type = types[symbol["type_id"]]
            if type && type["kind"] == "unknown"
              result.add("E_UNKNOWN_TYPE", "status ok cannot claim an unknown symbol type", "$.program.symbols[#{symbol_id}]")
            end
          end
        end
        unless program["result_type"].nil?
          validate_type({ "id" => program["result_type"] }, types, result, "$.program.result_type")
          type = types[program["result_type"]]
          if response["status"] == "ok" && type && type["kind"] == "unknown"
            result.add("E_UNKNOWN_TYPE", "status ok cannot claim an unknown result type", "$.program.result_type")
          end
          entry_node = node_map[program["entry"]]
          if entry_node && entry_node.dig("type", "id") != program["result_type"]
            result.add("E_RESULT_TYPE_MISMATCH", "program.result_type differs from the entry node type", "$.program.result_type")
          end
        end
      end

      def validate_types(types, result)
        map = {}
        unless types.is_a?(Array)
          result.add("E_TYPES", "program.types must be an array")
          return map
        end
        types.each_with_index do |type, index|
          path = "$.program.types[#{index}]"
          unless type.is_a?(Hash) && nonempty_string?(type["id"])
            result.add("E_TYPE", "type entry needs an id", path)
            next
          end
          if map.key?(type["id"])
            result.add("E_DUPLICATE_TYPE", "duplicate type id #{type['id'].inspect}", path)
          end
          unless TYPE_KINDS.include?(type["kind"])
            result.add("E_UNKNOWN_TYPE", "unknown type kind #{type['kind'].inspect}", path)
          end
          result.add("E_TYPE", "type entry needs a name", path) unless nonempty_string?(type["name"])
          map[type["id"]] = type
        end
        map
      end

      def validate_symbols(symbols, types, result)
        map = {}
        unless symbols.is_a?(Array)
          result.add("E_SYMBOLS", "program.symbols must be an array")
          return map
        end
        symbols.each_with_index do |symbol, index|
          path = "$.program.symbols[#{index}]"
          unless symbol.is_a?(Hash) && nonempty_string?(symbol["id"])
            result.add("E_SYMBOL", "symbol entry needs an id", path)
            next
          end
          if map.key?(symbol["id"])
            result.add("E_DUPLICATE_SYMBOL", "duplicate symbol id #{symbol['id'].inspect}", path)
          end
          result.add("E_SYMBOL", "symbol needs a name", path) unless nonempty_string?(symbol["name"])
          result.add("E_SYMBOL", "symbol.node_id must reference the definition", path) unless nonempty_string?(symbol["node_id"])
          unless symbol["type_id"].is_a?(String) && types.key?(symbol["type_id"])
            result.add("E_UNKNOWN_TYPE", "symbol.type_id does not resolve", path)
          end
          map[symbol["id"]] = symbol
        end
        map
      end

      def validate_span(span, source_hash, source_size, result, path)
        unless span.is_a?(Hash)
          result.add("E_MISSING_SPAN", "span must be an object", path)
          return
        end
        SPAN_FIELDS.each do |field|
          unless field == "source_sha256" ? hash_string?(span[field]) : span[field].is_a?(Integer)
            result.add("E_MISSING_SPAN", "span.#{field} is required", path)
          end
        end
        numeric_fields = SPAN_FIELDS - ["source_sha256"]
        return unless numeric_fields.all? { |field| span[field].is_a?(Integer) } && span["source_sha256"].is_a?(String)

        %w[start_line end_line].each do |field|
          result.add("E_SPAN_RANGE", "span.#{field} must be >= 1", path) if span[field] < 1
        end
        %w[start_column end_column start_byte end_byte].each do |field|
          result.add("E_SPAN_RANGE", "span.#{field} must be >= 0", path) if span[field] < 0
        end
        if span["end_byte"] < span["start_byte"]
          result.add("E_SPAN_RANGE", "span.end_byte precedes span.start_byte", path)
        end
        if span["end_line"] < span["start_line"] ||
           (span["end_line"] == span["start_line"] && span["end_column"] < span["start_column"])
          result.add("E_SPAN_RANGE", "span end position precedes start position", path)
        end
        if source_size.is_a?(Integer) && span["end_byte"] > source_size
          result.add("E_SPAN_RANGE", "span.end_byte exceeds the source size", path)
        end
        unless span["source_sha256"] == source_hash
          result.add("E_SPAN_HASH_MISMATCH", "span.source_sha256 does not match the source hash", path)
        end
      end

      def validate_type(type, types, result, path)
        unless type.is_a?(Hash)
          result.add("E_MISSING_TYPE", "type must be an object with an id", path)
          return
        end
        unless nonempty_string?(type["id"])
          result.add("E_MISSING_TYPE", "type.id is required", path)
          return
        end
        unless types.key?(type["id"])
          result.add("E_UNKNOWN_TYPE", "type #{type['id'].inspect} does not resolve", path)
        end
      end

      def validate_symbol(symbol, symbols, result, path)
        unless symbol.is_a?(Hash)
          result.add("E_MISSING_SYMBOL", "symbol must be an object with a role", path)
          return
        end
        role = symbol["role"]
        unless SYMBOL_ROLES.include?(role)
          result.add("E_MISSING_SYMBOL", "symbol.role must be one of #{SYMBOL_ROLES.join(', ')}", path)
          return
        end
        return unless %w[definition reference].include?(role)

        unless nonempty_string?(symbol["id"])
          result.add("E_MISSING_SYMBOL", "symbol.id is required for role #{role}", path)
          return
        end
        unless symbols.key?(symbol["id"])
          result.add("E_UNRESOLVED_SYMBOL", "symbol #{symbol['id'].inspect} does not resolve", path)
        end
      end

      def validate_node_shape(node, result, path, language)
        kind = node["kind"]
        children = node["children"]
        case kind
        when "program"
          result.add("E_PROGRAM_NODE_CHILDREN", "program node needs at least one statement", path) if children.is_a?(Array) && children.empty?
        when "let"
          result.add("E_NODE_FIELD", "let.name must be a non-empty string", path) unless nonempty_string?(node["name"])
          result.add("E_NODE_ARITY", "let must have exactly one child", path) unless children.is_a?(Array) && children.length == 1
        when "variable"
          result.add("E_NODE_FIELD", "variable.symbol must be a reference", path) unless node.dig("symbol", "role") == "reference"
        when "literal"
          unless %w[integer string boolean].include?(node["value_kind"])
            result.add("E_NODE_FIELD", "literal.value_kind is invalid", path)
          end
          expected_class = { "integer" => [Integer], "string" => [String], "boolean" => [TrueClass, FalseClass] }.fetch(node["value_kind"], [Object])
          unless node.key?("value") && expected_class.any? { |klass| node["value"].is_a?(klass) }
            result.add("E_NODE_FIELD", "literal.value does not match value_kind", path)
          end
          result.add("E_NODE_ARITY", "literal must not have children", path) unless children == []
        when "binary"
          division = language == "python" ? "//" : "/"
          unless node["operator"] == division || %w[+ - * % < <= > >= == !=].include?(node["operator"])
            result.add("E_NODE_FIELD", "binary.operator is invalid", path)
          end
          result.add("E_NODE_ARITY", "binary must have exactly two children", path) unless children.is_a?(Array) && children.length == 2
        end
        if node["kind"] == "let" && children.is_a?(Array) && children.length == 1 && node["type"].is_a?(Hash)
          # The definition's type must agree with the type table entry; symbol
          # consistency checks the definition node linkage later.
          result.add("E_NODE_FIELD", "let.type must be an object", path) unless node["type"].is_a?(Hash)
        end
      end

      def validate_graph(node_map, program, result)
        entry = program["entry"]
        unless nonempty_string?(entry) && node_map.key?(entry)
          result.add("E_ENTRY", "program.entry must reference a node", "$.program.entry")
          return
        end
        unless node_map[entry]["kind"] == "program"
          result.add("E_ENTRY", "program.entry must reference the program node", "$.program.entry")
        end

        node_map.each do |id, node|
          next unless node["children"].is_a?(Array)

          node["children"].each do |child_id|
            result.add("E_DANGLING_CHILD", "node #{id.inspect} references missing child #{child_id.inspect}", "$.program.nodes") unless node_map.key?(child_id)
          end
        end

        visiting = {}
        visited = {}
        cycle = false
        visit = lambda do |id|
          return if visited[id] || cycle

          if visiting[id]
            cycle = true
            return
          end
          visiting[id] = true
          Array(node_map[id] && node_map[id]["children"]).each { |child| visit.call(child) if node_map.key?(child) }
          visiting.delete(id)
          visited[id] = true
        end
        visit.call(entry)
        result.add("E_NODE_CYCLE", "program node graph contains a cycle", "$.program.nodes") if cycle
        if visited.length != node_map.length
          missing = node_map.keys - visited.keys
          result.add("E_UNREACHABLE_NODE", "unreachable nodes: #{missing.sort.join(', ')}", "$.program.nodes")
        end
      end

      def validate_symbol_consistency(node_map, symbols, result)
        definitions = Hash.new { |hash, key| hash[key] = [] }
        node_map.each_value do |node|
          symbol = node["symbol"]
          next unless symbol.is_a?(Hash) && symbol["role"] == "definition" && symbol["id"]

          definitions[symbol["id"]] << node
        end
        symbols.each do |symbol_id, symbol|
          definition_nodes = definitions[symbol_id]
          if definition_nodes.empty?
            result.add("E_UNRESOLVED_SYMBOL", "symbol #{symbol_id.inspect} has no definition node", "$.program.symbols")
            next
          end
          if definition_nodes.length > 1
            result.add("E_DUPLICATE_DEFINITION", "symbol #{symbol_id.inspect} has multiple definition nodes", "$.program.symbols")
          end
          definition = definition_nodes.first
          unless definition["id"] == symbol["node_id"]
            result.add("E_SYMBOL_NODE_MISMATCH", "symbol #{symbol_id.inspect} node_id does not point at its definition", "$.program.symbols")
          end
          if definition["type"].is_a?(Hash) && definition["type"]["id"] != symbol["type_id"]
            result.add("E_SYMBOL_TYPE_MISMATCH", "symbol #{symbol_id.inspect} type differs from its definition", "$.program.symbols")
          end
        end
        node_map.each_value do |node|
          symbol = node["symbol"]
          next unless symbol.is_a?(Hash) && symbol["role"] == "reference" && symbols.key?(symbol["id"])

          table = symbols[symbol["id"]]
          if node["type"].is_a?(Hash) && node["type"]["id"] != table["type_id"]
            result.add("E_SYMBOL_TYPE_MISMATCH", "reference #{node['id'].inspect} type differs from symbol table", "$.program.nodes")
          end
        end
      end

      def validate_lowered(lowered, program, node_map, symbols, types, result)
        return if lowered.nil?

        unless lowered.is_a?(Hash)
          result.add("E_LOWERED", "program.lowered must be an object", "$.program.lowered")
          return
        end
        unless lowered["schema_version"] == LIR_SCHEMA_VERSION
          result.add("E_UNSUPPORTED_LIR_VERSION", "lowered schema_version must be #{LIR_SCHEMA_VERSION.inspect}", "$.program.lowered")
        end
        unless lowered["language"] == program["language"]
          result.add("E_ADAPTER_MISROUTING", "lowered.language does not match program.language", "$.program.lowered")
        end
        instructions = lowered["instructions"]
        unless instructions.is_a?(Array) && !instructions.empty?
          result.add("E_LOWERED", "lowered.instructions must be a non-empty array", "$.program.lowered")
          return
        end

        registers = {}
        instructions.each_with_index do |instruction, index|
          path = "$.program.lowered.instructions[#{index}]"
          unless instruction.is_a?(Hash)
            result.add("E_LOWERED", "instruction must be an object", path)
            next
          end
          op = instruction["op"]
          unless LIR_OPS.include?(op)
            result.add("E_UNKNOWN_LIR_OP", "unknown LIR op #{op.inspect}", path)
            next
          end
          node = node_map[instruction["node_id"]]
          unless node
            result.add("E_DANGLING_NODE", "instruction node_id does not resolve", path)
          end
          unless types.key?(instruction["type_id"])
            result.add("E_UNKNOWN_TYPE", "instruction type_id does not resolve", path)
          end
          if %w[load store].include?(op)
            symbol = symbols[instruction["symbol_id"]]
            role = op == "load" ? "reference" : "definition"
            binding = node && node["symbol"]
            unless symbol && binding.is_a?(Hash) && binding["role"] == role &&
                   binding["id"] == symbol["id"] && instruction["symbol_name"] == symbol["name"] &&
                   instruction["type_id"] == symbol["type_id"]
              result.add("E_UNRESOLVED_SYMBOL", "#{op} must match the node and symbol table", path)
            end
          end
          if (op == "return") != (index == instructions.length - 1)
            result.add("E_LOWERED", "exactly one final return is required", path)
          end
          case op
          when "const"
            result.add("E_LOWERED", "const needs dst/value/value_kind", path) unless instruction["dst"] && instruction.key?("value") && instruction["value_kind"]
          when "binary"
            unless node && node["kind"] == "binary" && node["operator"] == instruction["operator"]
              result.add("E_LOWERED_OPERATOR", "binary operator differs from source IR", path)
            end
            %w[left right].each do |field|
              result.add("E_LOWERED_REGISTER", "binary #{field} is not defined", path) unless registers[instruction[field]]
            end
          when "unary"
            result.add("E_LOWERED_REGISTER", "unary operand is not defined", path) unless registers[instruction["operand"]]
          when "store", "return"
            result.add("E_LOWERED_REGISTER", "#{op} source is not defined", path) unless registers[instruction["src"]]
          end
          dst = instruction["dst"]
          if !nonempty_string?(dst) || registers.key?(dst)
            result.add("E_LOWERED_REGISTER", "instruction needs a fresh destination", path)
          else
            registers[dst] = true
          end
        end
      end

      def validate_stage_requirements(response, result)
        stage = response["stage"]
        program = response["program"]
        if %w[lower emit execute all].include?(stage) && program.is_a?(Hash) && program["lowered"].nil?
          result.add("E_MISSING_LOWERED", "stage #{stage} requires program.lowered", "$.program.lowered")
        end
        if %w[execute all].include?(stage) && response["execution"].nil?
          result.add("E_MISSING_EXECUTION", "stage #{stage} requires an execution object", "$.execution")
        end
      end

      def validate_execution(response, request, result)
        execution = response["execution"]
        return if execution.nil?

        unless execution.is_a?(Hash)
          result.add("E_EXECUTION", "execution must be an object", "$.execution")
          return
        end
        unless %w[ok error skipped].include?(execution["status"])
          result.add("E_EXECUTION", "execution.status is invalid", "$.execution")
        end
        result.add("E_EXECUTION", "execution cannot be an error on an ok response", "$.execution") if execution["status"] == "error"
        unless execution["steps"].is_a?(Integer) && execution["steps"] >= 0
          result.add("E_EXECUTION", "execution.steps must be a non-negative integer", "$.execution")
        end
        max_steps = request&.dig("options", "max_steps")
        if max_steps.is_a?(Integer) && execution["steps"].is_a?(Integer) && execution["steps"] > max_steps
          result.add("E_EXECUTION", "execution.steps exceeds options.max_steps", "$.execution")
        end
        value_kind = execution["value_kind"]
        unless %w[integer string boolean unit].include?(value_kind)
          result.add("E_EXECUTION", "execution.value_kind is invalid", "$.execution")
          return
        end
        value = execution["value"]
        valid = case value_kind
                when "integer" then value.is_a?(Integer)
                when "string" then value.is_a?(String)
                when "boolean" then value == true || value == false
                when "unit" then value.nil?
                end
        result.add("E_EXECUTION", "execution.value does not match value_kind", "$.execution") unless valid
      end

      def validate_artifacts(response, result, require_all: false)
        artifacts = response["artifacts"]
        if artifacts.nil?
          result.add("E_MISSING_ARTIFACTS", "status ok requires artifacts", "$.artifacts") if require_all
          return
        end
        unless artifacts.is_a?(Hash)
          result.add("E_ARTIFACTS", "artifacts must be an object", "$.artifacts")
          return
        end
        emitted = artifacts["emitted"]
        if emitted.nil?
          result.add("E_MISSING_EMITTED", "stage requires artifacts.emitted", "$.artifacts.emitted") if require_all
          return
        end

        unless emitted.is_a?(Hash) && nonempty_string?(emitted["language"]) && emitted["text"].is_a?(String)
          result.add("E_EMITTED", "artifacts.emitted needs language and text", "$.artifacts.emitted")
          return
        end
        if emitted["language"] != response["language"]
          result.add("E_ADAPTER_MISROUTING", "emitted.language does not match response.language", "$.artifacts.emitted")
        end
        unless hash_string?(emitted["sha256"])
          result.add("E_MISSING_HASH", "emitted.sha256 is required", "$.artifacts.emitted")
        else
          actual = CanonicalJSON.sha256(emitted["text"].b)
          result.add("E_ARTIFACT_HASH_MISMATCH", "emitted.sha256 does not match emitted.text", "$.artifacts.emitted") unless actual == emitted["sha256"]
        end
      end

      def validate_diagnostics(diagnostics, source, result)
        sorted = Diagnostics.sort(diagnostics)
        unless diagnostics == sorted
          result.add("E_NON_DETERMINISTIC_DIAGNOSTICS", "diagnostics are not in deterministic source order")
        end
        diagnostics.each_with_index do |diagnostic, index|
          path = "$.diagnostics[#{index}]"
          unless diagnostic.is_a?(Hash)
            result.add("E_DIAGNOSTICS", "diagnostic must be an object", path)
            next
          end
          result.add("E_DIAGNOSTICS", "diagnostic.code is required", path) unless nonempty_string?(diagnostic["code"])
          unless SEVERITIES.include?(diagnostic["severity"])
            result.add("E_DIAGNOSTICS", "diagnostic.severity is invalid", path)
          end
          result.add("E_DIAGNOSTICS", "diagnostic.message is required", path) unless nonempty_string?(diagnostic["message"])
          next if diagnostic["span"].nil?

          validate_span(diagnostic["span"], source["content_sha256"], source["byte_size"], result, path)
        end
      end

      def nonempty_string?(value)
        value.is_a?(String) && !value.empty?
      end

      def hash_string?(value)
        value.is_a?(String) && value.match?(HASH_PATTERN)
      end
    end
  end
end
