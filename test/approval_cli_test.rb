# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/approval_cli"

class ApprovalCliTest < Minitest::Test
  A = RailsFormal::ApprovalCli

  def setup
    @keypair = A.generate_keypair
    @other_keypair = A.generate_keypair
  end

  def binding(overrides = {})
    {
      "schema_version" => 1,
      "subject" => "spec_narrowing",
      "domain" => "discount",
      "active_candidate_ids" => %w[discount_A_floor_after discount_B_floor_discount],
      "target" => { "class" => "DiscountPricing", "method" => "discounted_price" },
      "artifact_digests" => { "spec_sha256" => "a" * 64 },
      "training_examples_sha256" => "b" * 64
    }.merge(overrides)
  end

  def build_record(overrides = {})
    options = {
      approver: "domain_owner",
      rationale: "Independent business approval: round after discount using floor",
      approved_at: "2026-12-18T00:00:00Z",
      decision_kind: "single_point_answer",
      domain: "discount",
      subject_binding: binding,
      approved_input: { "price" => 101, "rate" => 10 },
      approved_output: 90,
      approval_id: "approval-1"
    }.merge(overrides)
    A.build_record(**options)
  end

  def signed_record(overrides = {}, keypair: @keypair, key_id: "test-key-1")
    A.sign_record(build_record(overrides), private_key: keypair["private_key"], key_id: key_id)
  end

  def verify(record, **options)
    defaults = {
      public_key: @keypair["public_key_pem"],
      expected_binding: binding,
      subject_scope: "discount",
      now: Time.iso8601("2026-12-18T12:00:00Z")
    }
    A.verify_record(record, **defaults.merge(options))
  end

  def test_positive_ed25519_signed_record_and_keyring_verification
    signed = signed_record
    assert_equal "ed25519", signed.dig("signature", "scheme")
    assert_match(/\A[0-9a-f]{128}\z/, signed.dig("signature", "signature_hex"))
    assert_match(/\A[0-9a-f]{64}\z/, signed.dig("signature", "payload_sha256"))

    verified = verify(signed)
    assert_equal true, verified["authenticated"]
    assert_equal true, verified["signature_verified"]
    assert_equal "ed25519", verified.dig("external_signature", "scheme")
    assert_equal "test-key-1", verified.dig("external_signature", "key_id")
    assert_equal A.payload_sha256(signed), verified.dig("external_signature", "payload_sha256")

    # A JSON round-trip with reordered keys still verifies because canonical
    # payload keys are sorted recursively.
    roundtrip = JSON.parse(JSON.generate(signed.to_a.reverse.to_h))
    assert_equal true, verify(roundtrip)["signature_verified"]

    keyring = {
      "keys" => [{
        "key_id" => "test-key-1",
        "public_key" => @keypair["public_key_pem"],
        "authority" => ["spec_narrowing_approval"],
        "scope" => ["discount"],
        "approvers" => ["domain_owner"],
        "active" => true
      }]
    }
    verified_keyring = verify(signed, public_key: keyring)
    assert_equal ["spec_narrowing_approval"], verified_keyring["approver_authority"]
    assert_equal ["discount"], verified_keyring["reviewer_scope"]
  end

  def test_detached_signature_positive_and_altered_payload_negative
    record = build_record
    signature = A.detached_signature(record, private_key: @keypair["private_key"], key_id: "test-key-1")
    verified = A.verify_detached(
      record,
      signature: signature,
      public_key: @keypair["public_key_pem"],
      expected_binding: binding,
      subject_scope: "discount",
      now: Time.iso8601("2026-12-18T12:00:00Z")
    )
    assert_equal true, verified["signature_verified"]

    altered = record.merge("approved_example" => { "input" => { "price" => 101, "rate" => 10 }, "output" => 91 })
    assert_raises(A::Invalid) do
      A.verify_detached(
        altered,
        signature: signature,
        public_key: @keypair["public_key_pem"],
        expected_binding: binding
      )
    end
  end

  def test_unsigned_and_self_declared_flags_are_rejected
    unsigned = build_record
    error = assert_raises(A::Invalid) { verify(unsigned) }
    assert_match(/no external Ed25519 signature|unsigned/i, error.message)

    self_declared = unsigned.merge(
      "authenticated" => true,
      "signature_verified" => true,
      "signature" => { "scheme" => "ed25519", "authenticated" => true }
    )
    assert_raises(A::Invalid) { verify(self_declared) }
  end

  def test_forged_signature_altered_payload_and_wrong_key_are_rejected
    signed = signed_record

    forged = JSON.parse(JSON.generate(signed))
    forged["signature"]["signature_hex"] = (forged["signature"]["signature_hex"].start_with?("0") ? "1" : "0") +
                                           forged["signature"]["signature_hex"][1..]
    error = assert_raises(A::Invalid) { verify(forged) }
    assert_match(/invalid|forged|altered|wrong key/i, error.message)

    altered = JSON.parse(JSON.generate(signed))
    altered["approved_example"]["output"] = 91
    error = assert_raises(A::Invalid) { verify(altered) }
    assert_match(/payload_sha256|stale|altered/i, error.message)

    error = assert_raises(A::Invalid) { verify(signed, public_key: @other_keypair["public_key_pem"]) }
    assert_match(/invalid|forged|altered|wrong key/i, error.message)

    # Re-signing an altered payload with the right key still fails expected field
    # matching / binding checks at the CLI layer.
    re_signed_altered = A.sign_record(
      build_record(approved_input: { "price" => 101, "rate" => 10 }, approved_output: 91),
      private_key: @keypair["private_key"],
      key_id: "test-key-1"
    )
    error = assert_raises(A::Invalid) do
      verify(
        re_signed_altered,
        expected_fields: {
          "approved_example" => { "input" => { "price" => 101, "rate" => 10 }, "output" => 90 }
        }
      )
    end
    assert_match(/approved_example.*does not match expected/i, error.message)
  end

  def test_missing_approver_rationale_automated_approver_and_expired_record_are_rejected
    no_approver = signed_record({ approver: "  " })
    assert_raises(A::Invalid) { verify(no_approver) }

    no_rationale = signed_record({ rationale: "" })
    assert_raises(A::Invalid) { verify(no_rationale) }

    auto = signed_record({ approver: "ci" })
    error = assert_raises(A::Invalid) { verify(auto) }
    assert_match(/automated approver/i, error.message)

    expired = signed_record({ expires_at: "2026-12-18T00:00:00Z" })
    error = assert_raises(A::Invalid) do
      verify(expired, now: Time.iso8601("2026-12-19T00:00:00Z"))
    end
    assert_match(/expired/i, error.message)
  end

  def test_stale_evidence_binding_and_keyring_authority_scope_mismatches_are_rejected
    signed = signed_record
    stale_binding = binding(
      "active_candidate_ids" => ["discount_A_floor_after"],
      "artifact_digests" => { "spec_sha256" => "c" * 64 }
    )
    error = assert_raises(A::Invalid) { verify(signed, expected_binding: stale_binding) }
    assert_match(/binding is stale or mismatched/i, error.message)

    wrong_key_id = {
      "keys" => [{ "key_id" => "other-key", "public_key" => @keypair["public_key_pem"],
                   "authority" => ["spec_narrowing_approval"], "scope" => ["discount"] }]
    }
    assert_raises(A::Invalid) { verify(signed, public_key: wrong_key_id) }

    no_authority = {
      "keys" => [{ "key_id" => "test-key-1", "public_key" => @keypair["public_key_pem"],
                   "authority" => ["something_else"], "scope" => ["discount"] }]
    }
    error = assert_raises(A::Invalid) { verify(signed, public_key: no_authority) }
    assert_match(/lacks spec_narrowing_approval authority/i, error.message)

    wrong_scope = {
      "keys" => [{ "key_id" => "test-key-1", "public_key" => @keypair["public_key_pem"],
                   "authority" => ["spec_narrowing_approval"], "scope" => ["amount"] }]
    }
    error = assert_raises(A::Invalid) { verify(signed, public_key: wrong_scope) }
    assert_match(/not authorised for discount/i, error.message)

    missing_public_key = assert_raises(A::Invalid) { verify(signed, public_key: nil) }
    assert_match(/public key or keyring is required/i, missing_public_key.message)
  end

  def test_approval_binding_changes_when_candidate_set_or_evidence_digest_changes
    state = {
      "active_candidate_ids" => %w[discount_B_floor_discount discount_A_floor_after],
      "target" => { "class" => "DiscountPricing", "method" => "discounted_price" },
      "digests" => { "spec_sha256" => "a" * 64, "test_sha256" => "b" * 64 },
      "stages" => {
        "generalize" => {
          "artifact" => {
            "training_examples_checked" => [{ "price" => 100, "rate" => 10, "output" => 90 }]
          }
        }
      }
    }
    first = A.approval_binding(domain: "discount", state: state)
    second = A.approval_binding(domain: "discount", state: state)
    assert_equal first, second
    assert_equal %w[discount_A_floor_after discount_B_floor_discount], first["active_candidate_ids"]

    narrowed_state = state.merge("active_candidate_ids" => ["discount_A_floor_after"])
    refute_equal first, A.approval_binding(domain: "discount", state: narrowed_state)

    mutated_state = state.merge("digests" => state["digests"].merge("spec_sha256" => "c" * 64))
    refute_equal first, A.approval_binding(domain: "discount", state: mutated_state)

    signed_record = { "subject_binding" => first }
    downstream_state = state.merge("digests" => state["digests"].merge("source_sha256" => "d" * 64))
    assert_equal first, A.approval_binding_for_record(domain: "discount", state: downstream_state,
                                                     record: signed_record)
    changed_bound_state = downstream_state.merge(
      "digests" => downstream_state["digests"].merge("spec_sha256" => "c" * 64)
    )
    refute_equal first, A.approval_binding_for_record(domain: "discount", state: changed_bound_state,
                                                       record: signed_record)
  end

  def test_public_key_file_roundtrip
    Dir.mktmpdir("approval-cli-key-") do |dir|
      path = File.join(dir, "public.pem")
      File.write(path, @keypair["public_key_pem"], encoding: "utf-8")
      signed = signed_record
      assert_equal true, verify(signed, public_key: path)["signature_verified"]
    end
  end
end
