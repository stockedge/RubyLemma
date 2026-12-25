# frozen_string_literal: true

require "digest"
require "json"

module ML50
  # Deterministic serialization and digests used by every ML50 artifact.
  module Canonical
    module_function

    def json(value)
      case value
      when Hash
        keys = value.keys.map(&:to_s).uniq.sort
        "{" + keys.map do |key|
          child = value.key?(key) ? value[key] : value[key.to_sym]
          "#{JSON.generate(key)}:#{json(child)}"
        end.join(",") + "}"
      when Array
        "[" + value.map { |item| json(item) }.join(",") + "]"
      when String
        JSON.generate(value)
      when Symbol
        JSON.generate(value.to_s)
      when NilClass, TrueClass, FalseClass, Integer
        JSON.generate(value)
      when Float
        raise ArgumentError, "non-finite float is not canonical" unless value.finite?

        JSON.generate(value)
      else
        JSON.generate(value.to_s)
      end
    end

    def sha256(value)
      Digest::SHA256.hexdigest(json(value))
    end

    def file_sha256(path)
      Digest::SHA256.hexdigest(File.binread(path).gsub("\r\n", "\n"))
    end

    def text_sha256(text)
      Digest::SHA256.hexdigest(text.to_s.gsub("\r\n", "\n"))
    end
  end
end
