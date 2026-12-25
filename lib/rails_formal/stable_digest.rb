# frozen_string_literal: true

require "digest"
require "json"
require "openssl"

module RailsFormal
  # Deterministic serialization and digests shared by the composition manifest
  # and the dual-path execution attestations. Canonical JSON sorts object keys
  # recursively so that the same content always hashes the same regardless of
  # the producer's key insertion order.
  module StableDigest
    module_function

    def canonical_json(value)
      case value
      when Hash
        keys = value.keys.map(&:to_s).uniq.sort
        "{" + keys.map do |key|
          child = value.key?(key) ? value[key] : value[key.to_sym]
          "#{JSON.generate(key)}:#{canonical_json(child)}"
        end.join(",") + "}"
      when Array
        "[" + value.map { |item| canonical_json(item) }.join(",") + "]"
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
      Digest::SHA256.hexdigest(canonical_json(value))
    end

    def file_sha256(path, normalize_newlines: false)
      data = File.binread(path)
      data = data.gsub("\r\n", "\n") if normalize_newlines
      Digest::SHA256.hexdigest(data)
    end

    def sign(payload, key)
      OpenSSL::HMAC.hexdigest("SHA256", key.to_s, canonical_json(payload))
    end

    def signature(payload, key)
      return nil if key.to_s.empty?

      {
        "algorithm" => "hmac-sha256",
        "key_id" => Digest::SHA256.hexdigest(key.to_s)[0, 16],
        "value" => sign(payload, key)
      }
    end

    def valid_signature?(payload, signature, key)
      return false if key.to_s.empty? || !signature.is_a?(Hash)
      return false unless signature["algorithm"] == "hmac-sha256"

      expected = sign(payload, key)
      actual = signature["value"].to_s
      return false unless actual.bytesize == expected.bytesize

      OpenSSL.fixed_length_secure_compare(expected, actual)
    end
  end
end
