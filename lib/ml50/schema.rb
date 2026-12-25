# frozen_string_literal: true

require "json"

module ML50
  # A deliberately small JSON Schema checker for the checked-in ML50 contracts.
  #
  # The repository must run offline without installing gems, so this validates
  # the subset of JSON Schema that the ML50 schemas actually use. It is not a
  # general JSON Schema implementation. Unsupported keywords are rejected rather
  # than silently ignored: a schema that asks for a check this module cannot
  # perform must fail closed instead of accepting every document.
  module Schema
    class InvalidSchema < ArgumentError; end

    SUPPORTED_KEYWORDS = %w[
      $schema $id $defs title description type required properties
      additionalProperties items minItems maxItems uniqueItems enum const
      pattern minLength maxLength minimum maximum oneOf anyOf allOf $ref
      format
    ].freeze

    module_function

    def load(path)
      JSON.parse(File.read(path, encoding: "utf-8"))
    end

    # @return [Array<String>] human-readable validation errors.
    def errors(document, schema, root: nil)
      root ||= schema
      found = []
      validate_node(document, schema, "$", root, found)
      found
    end

    def validate!(document, schema, root: nil, label: "document")
      found = errors(document, schema, root: root)
      raise InvalidSchema, "#{label} does not match the schema: #{found.join('; ')}" unless found.empty?

      true
    end

    def validate_node(value, schema, pointer, root, errors)
      raise InvalidSchema, "schema at #{pointer} must be an object" unless schema.is_a?(Hash)

      unknown = schema.keys - SUPPORTED_KEYWORDS
      raise InvalidSchema, "unsupported schema keywords at #{pointer}: #{unknown.join(', ')}" unless unknown.empty?

      if schema.key?("$ref")
        resolved = resolve_ref(schema.fetch("$ref"), root, pointer)
        validate_node(value, resolved, pointer, root, errors)
        return
      end

      check_types(value, schema, pointer, errors)
      return if errors.any? { |error| error.start_with?("#{pointer}: expected ") }

      check_enum_and_const(value, schema, pointer, errors)
      check_combinators(value, schema, pointer, root, errors)
      check_string(value, schema, pointer, errors) if value.is_a?(String)
      check_number(value, schema, pointer, errors) if value.is_a?(Numeric)
      check_array(value, schema, pointer, root, errors) if value.is_a?(Array)
      check_object(value, schema, pointer, root, errors) if value.is_a?(Hash)
    end

    def resolve_ref(ref, root, pointer)
      unless ref.start_with?("#/")
        raise InvalidSchema, "only local JSON pointers are supported at #{pointer}: #{ref.inspect}"
      end

      target = ref.delete_prefix("#/").split("/").inject(root) do |node, token|
        unescaped = token.gsub("~1", "/").gsub("~0", "~")
        raise InvalidSchema, "unresolvable $ref #{ref.inspect} at #{pointer}" unless node.is_a?(Hash) && node.key?(unescaped)

        node.fetch(unescaped)
      end
      raise InvalidSchema, "$ref #{ref.inspect} at #{pointer} does not point at a schema" unless target.is_a?(Hash)

      target
    end

    def check_types(value, schema, pointer, errors)
      expected = schema["type"]
      return if expected.nil?

      types = Array(expected)
      matches = types.any? do |type|
        case type
        when "object" then value.is_a?(Hash)
        when "array" then value.is_a?(Array)
        when "string" then value.is_a?(String)
        when "integer" then value.is_a?(Integer)
        when "number" then value.is_a?(Numeric)
        when "boolean" then [true, false].include?(value)
        when "null" then value.nil?
        else
          raise InvalidSchema, "unknown type #{type.inspect} at #{pointer}"
        end
      end
      errors << "#{pointer}: expected #{types.join(' or ')}, got #{value.class}" unless matches
    end

    def check_enum_and_const(value, schema, pointer, errors)
      if schema.key?("const") && value != schema["const"]
        errors << "#{pointer}: expected const #{schema['const'].inspect}, got #{value.inspect}"
      end
      return unless schema.key?("enum")

      unless Array(schema["enum"]).include?(value)
        errors << "#{pointer}: expected one of #{schema['enum'].inspect}, got #{value.inspect}"
      end
    end

    def check_combinators(value, schema, pointer, root, errors)
      Array(schema["allOf"]).each do |child|
        validate_node(value, child, pointer, root, errors)
      end
      if schema.key?("anyOf")
        results = schema.fetch("anyOf").map do |child|
          child_errors = []
          validate_node(value, child, pointer, root, child_errors)
          child_errors
        end
        errors << "#{pointer}: does not match any anyOf branch" unless results.any?(&:empty?)
      end
      return unless schema.key?("oneOf")

      matches = schema.fetch("oneOf").count do |child|
        child_errors = []
        validate_node(value, child, pointer, root, child_errors)
        child_errors.empty?
      end
      errors << "#{pointer}: matched #{matches} oneOf branches, expected exactly 1" unless matches == 1
    end

    def check_string(value, schema, pointer, errors)
      errors << "#{pointer}: string is shorter than minLength" if schema["minLength"] && value.length < schema["minLength"]
      errors << "#{pointer}: string is longer than maxLength" if schema["maxLength"] && value.length > schema["maxLength"]
      if schema["pattern"] && !Regexp.new(schema.fetch("pattern")).match?(value)
        errors << "#{pointer}: does not match pattern #{schema['pattern'].inspect}"
      end
      return unless schema["format"] == "date-time"

      begin
        require "time"
        Time.iso8601(value)
      rescue ArgumentError
        errors << "#{pointer}: is not an ISO 8601 date-time"
      end
    end

    def check_number(value, schema, pointer, errors)
      errors << "#{pointer}: is less than minimum" if schema["minimum"] && value < schema["minimum"]
      errors << "#{pointer}: is greater than maximum" if schema["maximum"] && value > schema["maximum"]
    end

    def check_array(value, schema, pointer, root, errors)
      errors << "#{pointer}: has fewer than minItems" if schema["minItems"] && value.length < schema["minItems"]
      errors << "#{pointer}: has more than maxItems" if schema["maxItems"] && value.length > schema["maxItems"]
      if schema["uniqueItems"] && value.uniq.length != value.length
        errors << "#{pointer}: items are not unique"
      end
      return unless schema["items"]

      value.each_with_index do |item, index|
        validate_node(item, schema.fetch("items"), "#{pointer}[#{index}]", root, errors)
      end
    end

    def check_object(value, schema, pointer, root, errors)
      Array(schema["required"]).each do |key|
        errors << "#{pointer}: missing required property #{key.inspect}" unless value.key?(key)
      end
      properties = schema["properties"] || {}
      value.each do |key, child|
        if properties.key?(key)
          validate_node(child, properties.fetch(key), "#{pointer}.#{key}", root, errors)
        elsif schema["additionalProperties"] == false
          errors << "#{pointer}: unexpected property #{key.inspect}"
        elsif schema["additionalProperties"].is_a?(Hash)
          validate_node(child, schema["additionalProperties"], "#{pointer}.#{key}", root, errors)
        end
      end
    end
  end
end
