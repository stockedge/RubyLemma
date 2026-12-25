# frozen_string_literal: true

require "digest"
require "json"
require "openssl"
require "time"

module RailsFormal
  # Externally signed approval records for the specification workflow CLI
  # (Work 7 / G1). A typed approval record is signed with a detached Ed25519
  # asymmetric key; the shared secret HMAC path in TrustedApproval remains
  # available for existing internal records, but the CLI narrowing path requires
  # this MAC-free external signature and fails closed when it is absent, forged,
  # altered, signed by the wrong key, or bound to stale state/evidence.
  #
  # Key custody, enrolment, and the mapping from a public key to a human
  # identity remain external responsibilities. The local test key used by the
  # G1 demonstration proves integrity and binding only, not real-world identity.
  module ApprovalCli
    class Invalid < ArgumentError; end

    SCHEMA_VERSION = 1
    KIND = "rails_formal_cli_spec_approval"
    SIGNATURE_KIND = "rails_formal_detached_signature"
    SIGNATURE_SCHEME = "ed25519"
    REQUIRED_AUTHORITY = "spec_narrowing_approval"
    DECISION_KINDS = %w[single_point_answer general_rule_approval].freeze
    AUTO_APPROVERS = %w[system ci bot automated auto agent].freeze
    HEX128_PATTERN = /\A[0-9a-f]{128}\z/
    HEX64_PATTERN = /\A[0-9a-f]{64}\z/

    module_function

    def stringify_keys_deep(value)
      case value
      when Hash
        value.each_with_object({}) { |(key, val), memo| memo[key.to_s] = stringify_keys_deep(val) }
      when Array
        value.map { |item| stringify_keys_deep(item) }
      else
        value
      end
    end

    def canonicalize(value)
      case value
      when Hash
        value.each_with_object({}) { |(key, val), memo| memo[key.to_s] = canonicalize(val) }
             .sort_by { |key, _val| key.to_s }
             .to_h
      when Array
        value.map { |item| canonicalize(item) }
      else
        value
      end
    end

    def canonical_payload(record)
      raise Invalid, "approval record must be an object" unless record.is_a?(Hash)

      cleaned = stringify_keys_deep(record).reject { |key, _value| key == "signature" }
      JSON.generate(canonicalize(cleaned))
    end

    def payload_sha256(record)
      Digest::SHA256.hexdigest(canonical_payload(record))
    end

    def generate_keypair
      key = OpenSSL::PKey.generate_key("ED25519")
      {
        "algorithm" => SIGNATURE_SCHEME,
        "private_key" => key,
        "private_key_pem" => key.private_to_pem,
        "public_key_pem" => key.public_to_pem
      }
    rescue StandardError => error
      raise Invalid, "Ed25519 key generation is unavailable in this OpenSSL build: #{error.message}"
    end

    def load_private_key(source)
      key = case source
      when OpenSSL::PKey::PKey
        source
      when String
        pem = File.file?(source) ? File.read(source, encoding: "utf-8") : source
        OpenSSL::PKey.read(pem)
      else
        raise Invalid, "private key must be an OpenSSL key or PEM text/path"
      end
      unless key.respond_to?(:oid) && key.oid.to_s == "ED25519"
        raise Invalid, "approval signing key must be Ed25519, not #{key.respond_to?(:oid) ? key.oid : key.class}"
      end
      if key.respond_to?(:private?) && !key.private?
        raise Invalid, "approval signing key must include private key material"
      end

      key
    rescue Invalid
      raise
    rescue StandardError => error
      raise Invalid, "cannot load Ed25519 private key: #{error.message}"
    end

    def parse_keyring_content(content)
      raw = JSON.parse(content)
      raw = stringify_keys_deep(raw)
      keys = if raw["keys"].is_a?(Array)
        raw["keys"]
      elsif raw["keys"].is_a?(Hash)
        raw["keys"].map do |key_id, entry|
          entry.is_a?(Hash) ? entry.merge("key_id" => entry["key_id"] || key_id) : { "key_id" => key_id, "public_key" => entry }
        end
      elsif raw.key?("public_key")
        [raw]
      else
        []
      end
      raise Invalid, "trusted approval keyring has no keys" if keys.empty?

      keys.map { |entry| stringify_keys_deep(entry) }
    rescue JSON::ParserError => error
      raise Invalid, "trusted approval keyring is not valid JSON: #{error.message}"
    end

    def keyring_source?(source)
      return true if source.is_a?(Hash)

      content = if source.is_a?(String)
        File.file?(source) ? File.read(source, encoding: "utf-8") : source
      else
        ""
      end
      content.lstrip.start_with?("{")
    end

    def load_public_key_material(source)
      case source
      when OpenSSL::PKey::PKey
        [source, nil]
      when Hash
        # A keyring without a key_id is resolved in resolve_key_entry.
        [nil, source]
      when String
        content = File.file?(source) ? File.read(source, encoding: "utf-8") : source
        if content.lstrip.start_with?("{")
          [nil, { "keys" => parse_keyring_content(content) }]
        else
          key = OpenSSL::PKey.read(content)
          unless key.respond_to?(:oid) && key.oid.to_s == "ED25519"
            raise Invalid, "trusted approval public key must be Ed25519, not #{key.respond_to?(:oid) ? key.oid : key.class}"
          end
          [key, nil]
        end
      else
        raise Invalid, "trusted approval public key or keyring is required"
      end
    rescue Invalid
      raise
    rescue StandardError => error
      raise Invalid, "cannot load Ed25519 public key: #{error.message}"
    end

    def resolve_key_entry(key_id, keyring)
      keys = keyring["keys"]
      keys = parse_keyring_content(JSON.generate(keyring)) unless keys.is_a?(Array)
      if key_id.to_s.strip.empty?
        raise Invalid, "signature key_id is required when the trusted keyring has multiple keys" unless keys.length == 1

        entry = keys.first
      else
        entry = keys.find do |candidate|
          candidate["key_id"].to_s == key_id.to_s || candidate["id"].to_s == key_id.to_s
        end
        raise Invalid, "approval signature key_id #{key_id.inspect} is not in the trusted keyring" if entry.nil?
      end
      raise Invalid, "trusted approval key #{entry['key_id'] || entry['id']} is inactive" if entry["active"] == false
      raise Invalid, "trusted approval keyring entry has no public_key" if entry["public_key"].to_s.strip.empty?

      key = OpenSSL::PKey.read(entry["public_key"].to_s)
      unless key.respond_to?(:oid) && key.oid.to_s == "ED25519"
        raise Invalid, "trusted approval keyring public key must be Ed25519"
      end

      [key, entry]
    rescue JSON::ParserError => error
      raise Invalid, "trusted approval keyring is not valid JSON: #{error.message}"
    rescue Invalid
      raise
    rescue StandardError => error
      raise Invalid, "cannot load trusted approval keyring entry: #{error.message}"
    end

    def detached_signature(record, private_key:, key_id: nil)
      key = load_private_key(private_key)
      payload = canonical_payload(record)
      signature = key.sign(nil, payload)
      result = {
        "kind" => SIGNATURE_KIND,
        "scheme" => SIGNATURE_SCHEME,
        "signature_hex" => signature.unpack1("H*"),
        "payload_sha256" => Digest::SHA256.hexdigest(payload)
      }
      result["key_id"] = key_id.to_s unless key_id.nil?
      result
    rescue Invalid
      raise
    rescue StandardError => error
      raise Invalid, "cannot create Ed25519 detached signature: #{error.message}"
    end

    def sign_record(record, private_key:, key_id: nil)
      raise Invalid, "approval record must be an object" unless record.is_a?(Hash)

      cleaned = canonicalize(stringify_keys_deep(record).reject { |key, _value| key == "signature" })
      cleaned.merge("signature" => detached_signature(cleaned, private_key: private_key, key_id: key_id))
    end

    def build_record(approver:, rationale:, approved_at:, decision_kind:, domain:, subject_binding:,
                     approved_input: nil, approved_output: nil, approved_rule_id: nil,
                     opened_eval_ids: [], approval_id: nil, expires_at: nil, approved_example: nil)
      if approved_example.nil? && !approved_input.nil?
        approved_example = { "input" => approved_input, "output" => approved_output }
      end
      record = {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "approver" => approver.to_s,
        "rationale" => rationale.to_s,
        "approved_at" => approved_at.to_s,
        "decision_kind" => decision_kind.to_s,
        "domain" => domain.to_s,
        "approved_example" => approved_example,
        "approved_rule_id" => approved_rule_id,
        "opened_eval_ids" => Array(opened_eval_ids).map(&:to_s),
        "subject_binding" => canonicalize(subject_binding || {})
      }
      record["approval_id"] = approval_id.to_s unless approval_id.nil?
      record["expires_at"] = expires_at.to_s unless expires_at.nil?
      canonicalize(record)
    end

    def approval_binding(domain:, state:)
      state_hash = stringify_keys_deep(state || {})
      training = state_hash["training_examples"] ||
                 state_hash.dig("stages", "generalize", "artifact", "training_examples_checked") ||
                 state_hash.dig("stages", "generalize", "artifact", "training_examples") ||
                 []
      active_ids = Array(state_hash["active_candidate_ids"]).map(&:to_s).sort
      candidates = Array(state_hash.dig("stages", "generalize", "artifact", "candidates"))
      active_candidates = candidates.select do |candidate|
        candidate.is_a?(Hash) && active_ids.include?((candidate["candidate_id"] || candidate["id"]).to_s)
      end.sort_by { |candidate| (candidate["candidate_id"] || candidate["id"]).to_s }
      candidate_set_sha256 = if !active_ids.empty? && active_candidates.length == active_ids.length &&
                                active_candidates.map { |candidate| (candidate["candidate_id"] || candidate["id"]).to_s }.uniq.length == active_ids.length
                               Digest::SHA256.hexdigest(JSON.generate(canonicalize(active_candidates)))
                             end
      canonicalize(
        "schema_version" => 1,
        "subject" => "spec_narrowing",
        "domain" => domain.to_s,
        "active_candidate_ids" => active_ids,
        "candidate_set_sha256" => candidate_set_sha256,
        "target" => state_hash["target"] || {},
        "artifact_digests" => (state_hash["digests"] || {}).transform_keys(&:to_s).sort.to_h,
        "training_examples_sha256" => Digest::SHA256.hexdigest(JSON.generate(canonicalize(training)))
      )
    end

    # Rebuild a saved approval's binding using the digest keys that were
    # present when it was signed. Downstream evidence (for example a source
    # digest added by a later correspondence run) must not invalidate an
    # approval whose candidate set, training examples, and originally bound
    # artifacts are unchanged. Missing or changed originally bound digests are
    # kept as nil/current values so normal binding comparison rejects them.
    def approval_binding_for_record(domain:, state:, record:)
      state_hash = stringify_keys_deep(state || {})
      signed_binding = record.is_a?(Hash) ? stringify_keys_deep(record["subject_binding"] || {}) : {}
      signed_digests = signed_binding["artifact_digests"].is_a?(Hash) ? signed_binding["artifact_digests"] : {}
      current_digests = state_hash["digests"].is_a?(Hash) ? state_hash["digests"] : {}
      state_hash["digests"] = signed_digests.keys.each_with_object({}) do |key, bound|
        bound[key] = current_digests[key]
      end
      approval_binding(domain: domain, state: state_hash)
    end

    def verify_signature_only(record, public_key:)
      rec = stringify_keys_deep(record)
      signature = rec["signature"]
      raise Invalid, "approval has no external Ed25519 signature (unsigned approval rejected)" unless signature.is_a?(Hash)

      scheme = signature["scheme"].to_s
      raise Invalid, "approval signature scheme must be #{SIGNATURE_SCHEME.inspect}, got #{scheme.inspect}" unless scheme == SIGNATURE_SCHEME
      if signature["kind"] && signature["kind"].to_s != SIGNATURE_KIND
        raise Invalid, "approval signature kind must be #{SIGNATURE_KIND.inspect}"
      end
      signature_hex = signature["signature_hex"].to_s
      raise Invalid, "approval Ed25519 signature must be 128 lowercase hex characters" unless signature_hex.match?(HEX128_PATTERN)
      declared_digest = signature["payload_sha256"].to_s
      raise Invalid, "approval signature needs a valid payload_sha256 binding" unless declared_digest.match?(HEX64_PATTERN)
      actual_digest = payload_sha256(rec)
      raise Invalid, "approval payload_sha256 is stale or altered" unless declared_digest == actual_digest

      key, entry = load_public_key_material(public_key)
      if key.nil?
        key_id = signature["key_id"].to_s
        key, entry = resolve_key_entry(key_id, entry)
      elsif signature["key_id"] && entry.nil?
        # A plain PEM public key has no keyring id to cross-check; cryptographic
        # verification still rejects a wrong key.
        key_id = signature["key_id"].to_s
        raise Invalid, "approval signature key_id #{key_id.inspect} is missing from the record" if key_id.empty?
      end
      raise Invalid, "trusted approval key is inactive" if entry && entry["active"] == false

      raw_signature = [signature_hex].pack("H*")
      verified = key.verify(nil, raw_signature, canonical_payload(rec))
      raise Invalid, "approval signature is invalid (forged, altered payload, or wrong key)" unless verified

      [key, entry, signature]
    rescue Invalid
      raise
    rescue StandardError => error
      raise Invalid, "approval signature verification failed: #{error.message}"
    end

    def verify_record(record, public_key: nil, expected_binding: nil, expected_fields: {},
                      required_authority: REQUIRED_AUTHORITY, subject_scope: nil, now: Time.now.utc)
      raise Invalid, "approval record must be an object" unless record.is_a?(Hash)

      rec = stringify_keys_deep(record)
      raise Invalid, "approval schema_version must be #{SCHEMA_VERSION}" unless rec["schema_version"] == SCHEMA_VERSION
      raise Invalid, "approval kind must be #{KIND.inspect}" unless rec["kind"].to_s == KIND

      approver = rec["approver"].to_s.strip
      raise Invalid, "approval has no approver" if approver.empty?
      raise Invalid, "automated approver #{approver.inspect} cannot approve" if AUTO_APPROVERS.include?(approver.downcase)
      rationale = rec["rationale"].to_s.strip
      raise Invalid, "approval has no rationale" if rationale.empty?
      decision_kind = rec["decision_kind"].to_s
      unless DECISION_KINDS.include?(decision_kind)
        raise Invalid, "approval decision_kind must be one of #{DECISION_KINDS.join(', ')}"
      end
      raise Invalid, "approval has no domain" if rec["domain"].to_s.strip.empty?

      approved_at = begin
        Time.iso8601(rec["approved_at"].to_s)
      rescue ArgumentError
        nil
      end
      raise Invalid, "approval approved_at must be a valid ISO8601 timestamp" unless approved_at
      if rec["expires_at"] && !rec["expires_at"].to_s.strip.empty?
        expires_at = begin
          Time.iso8601(rec["expires_at"].to_s)
        rescue ArgumentError
          nil
        end
        raise Invalid, "approval expires_at must be a valid ISO8601 timestamp" unless expires_at
        raise Invalid, "approval is expired" unless expires_at > now
      end

      key, entry, signature = verify_signature_only(rec, public_key: public_key)
      if entry
        authority = Array(entry["authority"]).map(&:to_s)
        if !authority.empty? && required_authority && !authority.include?(required_authority.to_s)
          raise Invalid, "approved key #{entry['key_id'] || entry['id']} lacks #{required_authority} authority"
        end
        scope = entry["scope"]
        if subject_scope && !scope.nil?
          allowed = Array(scope).map(&:to_s)
          unless allowed.include?("*") || allowed.include?(subject_scope.to_s)
            raise Invalid, "approved key #{entry['key_id'] || entry['id']} is not authorised for #{subject_scope}"
          end
        end
        if entry["approvers"].is_a?(Array) && !entry["approvers"].map(&:to_s).empty? &&
           !entry["approvers"].map(&:to_s).include?(approver)
          raise Invalid, "approver #{approver.inspect} is not enrolled for the trusted approval key"
        end
      end

      if expected_binding
        actual_binding = canonicalize(rec["subject_binding"] || {})
        wanted_binding = canonicalize(stringify_keys_deep(expected_binding))
        unless actual_binding == wanted_binding
          raise Invalid, "approval subject binding is stale or mismatched (state/evidence changed since signing)"
        end
      end

      expected_fields.each do |field, expected_value|
        actual_value = canonicalize(rec[field.to_s])
        wanted_value = canonicalize(stringify_keys_deep(expected_value))
        unless actual_value == wanted_value
          raise Invalid, "approval field #{field} does not match expected value (altered or mismatched approval)"
        end
      end

      external_signature = {
        "scheme" => SIGNATURE_SCHEME,
        "key_id" => signature["key_id"],
        "payload_sha256" => signature["payload_sha256"],
        "public_key_sha256" => Digest::SHA256.hexdigest(key.public_to_pem),
        "verified_at" => now.utc.iso8601
      }
      rec.merge(
        "authenticated" => true,
        "signature_verified" => true,
        "external_signature" => external_signature,
        "approver_authority" => entry && Array(entry["authority"]).map(&:to_s),
        "reviewer_scope" => entry && entry["scope"]
      )
    rescue Invalid
      raise
    rescue StandardError => error
      raise Invalid, "approval verification failed: #{error.message}"
    end

    def verify_detached(record, signature:, public_key: nil, expected_binding: nil, expected_fields: {},
                        required_authority: REQUIRED_AUTHORITY, subject_scope: nil, now: Time.now.utc)
      raise Invalid, "detached signature must be an object" unless signature.is_a?(Hash)

      signed = canonicalize(stringify_keys_deep(record).reject { |key, _value| key == "signature" })
      signed = signed.merge("signature" => canonicalize(stringify_keys_deep(signature)))
      verify_record(
        signed, public_key: public_key, expected_binding: expected_binding,
        expected_fields: expected_fields, required_authority: required_authority,
        subject_scope: subject_scope, now: now
      )
    end
  end
end
