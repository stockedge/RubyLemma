# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/trusted_approval"
require_relative "../lib/rails_formal/proof_carrying"

class TrustedApprovalTest < Minitest::Test
  A = RailsFormal::TrustedApproval
  C = RailsFormal::ProofCarrying::ChangeAuthorization
  KEY = "neutral-shared-approval-key-0001"

  def record(**overrides)
    {
      "kind" => "normative_spec", "approval_id" => "appr-1", "reviewer" => "reviewer",
      "requirement_id" => "within_balance", "requirement_version" => "2.0.0",
      "formal_sha256" => "a" * 64, "natural_language_sha256" => "b" * 64,
      "reason" => "reviewed", "issued_at" => "2026-12-09T00:00:00Z",
      "expires_at" => "2030-01-01T00:00:00Z", "revoked" => false
    }.merge(overrides.transform_keys(&:to_s))
  end

  def keys
    { "reviewer" => { "key" => KEY, "authority" => ["normative_requirement_approval"],
                      "scope" => ["within_balance"], "active" => true } }
  end

  def verify(value, **options)
    A.verify(value, reviewer_keys: keys, now: Time.iso8601("2026-12-11T00:00:00Z"),
             expected: { "requirement_id" => "within_balance", "requirement_version" => "2.0.0" },
             required_authority: "normative_requirement_approval", subject_scope: "within_balance", **options)
  end

  def test_payload_is_the_same_canonical_form_as_the_change_authorization_route
    signed = A.sign(record, key: KEY)
    assert_equal C.approval_payload(signed), A.payload(signed)
    assert_equal true, verify(signed).fetch("authenticated")
  end

  def test_tampering_authority_scope_expiry_and_revocation_are_rejected
    signed = A.sign(record, key: KEY)
    assert_raises(A::Invalid) { verify(signed.merge("formal_sha256" => "c" * 64)) }
    assert_raises(A::Invalid) do
      A.verify(signed, reviewer_keys: { "reviewer" => { "key" => KEY, "authority" => [] } },
               now: Time.iso8601("2026-12-11T00:00:00Z"),
               required_authority: "normative_requirement_approval")
    end
    assert_raises(A::Invalid) do
      A.verify(signed, reviewer_keys: keys, now: Time.iso8601("2026-12-11T00:00:00Z"),
               subject_scope: "another_requirement")
    end
    assert_raises(A::Invalid) do
      A.verify(signed, reviewer_keys: keys, now: Time.iso8601("2031-01-01T00:00:00Z"))
    end
    assert_raises(A::Invalid) do
      A.verify(signed, reviewer_keys: keys, now: Time.iso8601("2026-12-11T00:00:00Z"),
               revoked_ids: ["appr-1"])
    end
  end

  def test_a_self_declared_authenticated_flag_is_not_enough
    unsigned = record("authenticated" => true)
    assert_raises(A::Invalid) { verify(unsigned) }
  end

  def ed25519_keys(public_key_pem)
    { "reviewer" => { "algorithm" => "ed25519", "public_key" => public_key_pem,
                      "authority" => ["normative_requirement_approval"],
                      "scope" => ["within_balance"], "active" => true, "key_id" => "ed-key-1" } }
  end

  def test_ed25519_external_signature_positive_and_negative_cases
    key = OpenSSL::PKey.generate_key("ED25519")
    other_key = OpenSSL::PKey.generate_key("ED25519")
    signed = A.sign(record, key: key, scheme: "ed25519")
    assert_equal "ed25519", signed["signature_scheme"]
    assert_match(/\A[0-9a-f]{128}\z/, signed["signature"])

    verified = A.verify(
      signed,
      reviewer_keys: ed25519_keys(key.public_to_pem),
      now: Time.iso8601("2026-12-11T00:00:00Z"),
      expected: { "requirement_id" => "within_balance", "requirement_version" => "2.0.0" },
      required_authority: "normative_requirement_approval",
      subject_scope: "within_balance"
    )
    assert_equal true, verified["authenticated"]
    assert_equal "ed-key-1", verified["key_id"]

    # Altered payload, forged signature, wrong public key, unsigned record, and
    # scheme mismatch are all rejected.
    assert_raises(A::Invalid) do
      A.verify(signed.merge("formal_sha256" => "c" * 64), reviewer_keys: ed25519_keys(key.public_to_pem),
               now: Time.iso8601("2026-12-11T00:00:00Z"))
    end
    forged = signed.merge("signature" => (signed["signature"].start_with?("0") ? "1" : "0") + signed["signature"][1..])
    assert_raises(A::Invalid) do
      A.verify(forged, reviewer_keys: ed25519_keys(key.public_to_pem), now: Time.iso8601("2026-12-11T00:00:00Z"))
    end
    assert_raises(A::Invalid) do
      A.verify(signed, reviewer_keys: ed25519_keys(other_key.public_to_pem),
               now: Time.iso8601("2026-12-11T00:00:00Z"))
    end
    unsigned = record.merge("signature_scheme" => "ed25519")
    assert_raises(A::Invalid) do
      A.verify(unsigned, reviewer_keys: ed25519_keys(key.public_to_pem), now: Time.iso8601("2026-12-11T00:00:00Z"))
    end
    hmac_signed = A.sign(record, key: KEY)
    error = assert_raises(A::Invalid) do
      A.verify(hmac_signed, reviewer_keys: ed25519_keys(key.public_to_pem), now: Time.iso8601("2026-12-11T00:00:00Z"))
    end
    assert_match(/scheme.*does not match|signature/i, error.message)
    error = assert_raises(A::Invalid) do
      A.verify(signed, reviewer_keys: keys, now: Time.iso8601("2026-12-11T00:00:00Z"))
    end
    assert_match(/scheme.*does not match|HMAC/i, error.message)
  end
end
