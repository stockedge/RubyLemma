# frozen_string_literal: true

require "json"

module ML50
  module NativeJSON
    module_function

    # Match json.dumps for ASCII strings, arrays and objects from the Python helpers.
    def encoded(value)
      case value
      when Hash then "{" + value.map { |k, v| "#{JSON.generate(k)}: #{encoded(v)}" }.join(", ") + "}"
      when Array then "[" + value.map { |v| encoded(v) }.join(", ") + "]"
      else JSON.generate(value)
      end
    end
  end
end
