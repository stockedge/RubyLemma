# frozen_string_literal: true

require "digest"
require "json"
require "openssl"
require "time"

module RailsFormal
  # Authenticated approval records shared by the spec-change route (#65) and
  # the descriptive/normative specification registry (#29).
  #
  # A reviewer name is never identity. A record is accepted only when:
  #   * the reviewer is configured with a secret HMAC-SHA256 key,
  #   * the key entry grants the required authority, and its scope covers the
  #     subject requirement,
  #   * the signature verifies over every other field,
  #   * the record is bound to the exact subject, version and content digests,
  #   * the record is currently valid and has not been revoked.
  #
  # The caller supplies the key material out of band; a self-declared
  # `authenticated: true` flag in the document is ignored.
  module TrustedApproval
    class Invalid < ArgumentError; end

    HASH_PATTERN = /\A[0-9a-f]{64}\z/
    ED25519_HEX_PATTERN = /\A[0-9a-f]{128}\z/
    APPROVAL_KIND = "normative_spec"
    SIGNATURE_SCHEMES = %w[hmac-sha256 ed25519].freeze

    module_function

    # Canonical bytes covered by the signature. `signature` itself is the only
    # excluded field; every binding field is signed, so ordinary JSON editing
    # invalidates the approval.
    def payload(record)
      JSON.generate(record.reject { |key, _value| key.to_s == "signature" }.sort.to_h)
    end

    # Signs with the legacy shared-secret HMAC-SHA256 by default, or with an
    # Ed25519 private key when `scheme: "ed25519"` is supplied. The Ed25519 path
    # is MAC-free asymmetric signing: verifiers only need the public key.
    def sign(record, key:, scheme: "hmac-sha256")
      record = record.transform_keys(&:to_s)
      case scheme.to_s
      when "hmac-sha256"
        record.merge("signature" => OpenSSL::HMAC.hexdigest("SHA256", key.to_s, payload(record)))
      when "ed25519"
        private_key = load_ed25519_private_key(key)
        signed_fields = record.merge("signature_scheme" => "ed25519")
        signature = private_key.sign(nil, payload(signed_fields))
        signed_fields.merge("signature" => signature.unpack1("H*"))
      else
        raise Invalid, "unsupported approval signature scheme #{scheme.inspect}"
      end
    rescue Invalid
      raise
    rescue StandardError => error
      raise Invalid, "cannot sign approval with #{scheme}: #{error.message}"
    end

    def load_ed25519_private_key(key)
      parsed = key.is_a?(OpenSSL::PKey::PKey) ? key : OpenSSL::PKey.read(key.to_s)
      unless parsed.respond_to?(:oid) && parsed.oid.to_s == "ED25519"
        raise Invalid, "approval signing key must be Ed25519"
      end
      if parsed.respond_to?(:private?) && !parsed.private?
        raise Invalid, "approval signing key must include private key material"
      end

      parsed
    rescue Invalid
      raise
    rescue StandardError => error
      raise Invalid, "cannot load Ed25519 private key: #{error.message}"
    end

    def load_ed25519_public_key(pem)
      raise Invalid, "reviewer key entry has no Ed25519 public_key" if pem.to_s.strip.empty?

      parsed = pem.is_a?(OpenSSL::PKey::PKey) ? pem : OpenSSL::PKey.read(pem.to_s)
      unless parsed.respond_to?(:oid) && parsed.oid.to_s == "ED25519"
        raise Invalid, "reviewer public_key must be Ed25519"
      end

      parsed
    rescue Invalid
      raise
    rescue StandardError => error
      raise Invalid, "cannot load Ed25519 public key: #{error.message}"
    end

    # @return [Hash] the record with authenticated/key metadata.
    # @raise [Invalid] when any authentication or binding check fails.
    def verify(record, reviewer_keys:, trusted_reviewers: [], now: Time.now.utc,
               revoked_ids: [], expected: {}, required_authority: nil, subject_scope: nil)
      raise Invalid, "approval must be an object" unless record.is_a?(Hash)

      reviewer = record["reviewer"].to_s
      raise Invalid, "approval has no reviewer" if reviewer.strip.empty?
      raise Invalid, "approval kind must be #{APPROVAL_KIND.inspect}" unless record["kind"].to_s == APPROVAL_KIND

      entry = reviewer_key_entry(reviewer_keys, reviewer)
      raise Invalid, "reviewer #{reviewer.inspect} has no trusted key" if entry.empty?
      raise Invalid, "reviewer key #{reviewer.inspect} is inactive" if entry["active"] == false

      record_scheme = record["signature_scheme"].to_s.strip
      record_scheme = "hmac-sha256" if record_scheme.empty?
      entry_scheme = entry["algorithm"].to_s.strip
      entry_scheme = "hmac-sha256" if entry_scheme.empty?
      unless SIGNATURE_SCHEMES.include?(record_scheme)
        raise Invalid, "reviewer #{reviewer.inspect} has unsupported signature scheme #{record_scheme.inspect}"
      end
      unless SIGNATURE_SCHEMES.include?(entry_scheme)
        raise Invalid, "reviewer #{reviewer.inspect} key has unsupported algorithm #{entry_scheme.inspect}"
      end
      unless record_scheme == entry_scheme
        raise Invalid, "approval signature scheme #{record_scheme.inspect} does not match reviewer key algorithm #{entry_scheme.inspect}"
      end

      signature = record["signature"].to_s
      if entry_scheme == "ed25519"
        raise Invalid, "reviewer #{reviewer.inspect} has no Ed25519 signature" if signature.empty?
        unless signature.match?(ED25519_HEX_PATTERN)
          raise Invalid, "reviewer #{reviewer.inspect} has malformed Ed25519 signature"
        end

        public_key = load_ed25519_public_key(entry["public_key"])
        unless public_key.verify(nil, [signature].pack("H*"), payload(record))
          raise Invalid, "reviewer #{reviewer.inspect} Ed25519 signature is invalid"
        end
      else
        key = entry["key"].to_s
        raise Invalid, "reviewer #{reviewer.inspect} has no trusted key" if key.length < 16
        raise Invalid, "reviewer #{reviewer.inspect} has no HMAC-SHA256 signature" unless signature.match?(HASH_PATTERN)

        expected_signature = OpenSSL::HMAC.hexdigest("SHA256", key, payload(record))
        unless secure_compare(expected_signature, signature)
          raise Invalid, "reviewer #{reviewer.inspect} signature is invalid"
        end
      end

      trusted = if trusted_reviewers.is_a?(Hash)
        trusted_reviewers.keys
      else
        Array(trusted_reviewers)
      end
      unless trusted.empty? || trusted.include?(reviewer)
        raise Invalid, "reviewer #{reviewer.inspect} is not in the trusted reviewer list"
      end

      authority = Array(entry["authority"]).map(&:to_s)
      if required_authority && !authority.include?(required_authority.to_s)
        raise Invalid, "reviewer #{reviewer.inspect} lacks #{required_authority} authority"
      end
      scope = entry["scope"]
      if subject_scope && !scope.nil?
        allowed = Array(scope).map(&:to_s)
        unless allowed.include?("*") || allowed.include?(subject_scope.to_s)
          raise Invalid, "reviewer #{reviewer.inspect} is not authorised for #{subject_scope}"
        end
      end

      expected.each do |field, value|
        actual = record[field]
        unless actual == value
          raise Invalid, "approval #{field} does not match #{value.inspect} (got #{actual.inspect})"
        end
      end

      issued_at = parse_time(record["issued_at"])
      expires_at = parse_time(record["expires_at"])
      unless issued_at && expires_at && issued_at <= now + 300 && expires_at > now
        raise Invalid, "approval is expired, not yet valid, or has invalid timestamps"
      end

      if record["revoked"] == true || !record["revoked_at"].to_s.strip.empty? ||
         revoked_ids.include?(record["approval_id"].to_s)
        raise Invalid, "approval was revoked"
      end

      record.merge(
        "authenticated" => true,
        "reviewer_authority" => authority,
        "reviewer_scope" => scope,
        "key_id" => entry["key_id"] || entry["id"],
        "verified_at" => now.utc.iso8601
      )
    end

    def reviewer_key_entry(reviewer_keys, reviewer)
      source = reviewer_keys.is_a?(Hash) ? reviewer_keys[reviewer] : nil
      case source
      when String
        { "key" => source }
      when Hash
        source.transform_keys(&:to_s)
      else
        {}
      end
    end

    def parse_time(value)
      return value.utc if value.is_a?(Time)

      Time.iso8601(value.to_s)
    rescue ArgumentError
      nil
    end

    def secure_compare(left, right)
      return false unless left.bytesize == right.bytesize

      OpenSSL.fixed_length_secure_compare(left, right)
    end
  end
end
