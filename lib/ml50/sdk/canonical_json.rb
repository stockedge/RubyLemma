# frozen_string_literal: true

require "json"
require "digest"

module ML50
  module SDK
    # JSON encoding helpers shared by the host.  Adapters implement the same
    # hash recipe independently, in their own language, so that a response can
    # be validated without executing adapter code.
    module CanonicalJSON
      module_function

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

      def dump(value)
        JSON.generate(deep_sort(value))
      end

      def sha256(bytes)
        Digest::SHA256.hexdigest(bytes)
      end

      # JSON scalar rendering for the portable node-hash recipe.  Only strings,
      # integers and booleans are permitted as literal payloads.
      def scalar(value)
        case value
        when String, Integer, TrueClass, FalseClass
          JSON.generate(value)
        else
          raise ArgumentError, "non-scalar literal: #{value.inspect}"
        end
      end
    end

    # The node hash recipe is deliberately line oriented instead of canonical
    # JSON: Ruby, Python and JavaScript can reproduce it byte for byte without
    # depending on a JSON canonicalisation library.  See docs/ml50/adapter-sdk.md.
    module NodeHash
      module_function

      def content_text(node)
        case node.fetch("kind")
        when "literal"
          "literal:#{node.fetch('value_kind')}:#{CanonicalJSON.scalar(node.fetch('value'))}"
        when "let"
          "let:#{node.fetch('name')}"
        when "binary"
          "binary:#{node.fetch('operator')}"
        when "variable"
          "variable"
        when "program"
          "program"
        else
          raise ArgumentError, "unknown node kind: #{node['kind'].inspect}"
        end
      end

      def payload(node)
        span = node.fetch("span")
        type = node.fetch("type")
        symbol = node.fetch("symbol")
        children = node.fetch("children")
        [
          NODE_HASH_SCHEMA,
          node.fetch("id"),
          node.fetch("kind"),
          span.fetch("start_byte").to_s,
          span.fetch("end_byte").to_s,
          type.fetch("id"),
          symbol.fetch("role"),
          symbol["id"].to_s,
          children.join(","),
          content_text(node)
        ].join("\n")
      end

      def digest(node)
        CanonicalJSON.sha256(payload(node))
      end
    end
  end
end
