# frozen_string_literal: true

require "openssl"
require "base64"
require "time"
require_relative "canonical"

module ML50
  # Detached, offline public-key verification. No key or expected runner
  # configuration is read from the proposal or its evidence files.
  module OracleReceipt
    module_function

    def expected(proposal, entry, commit)
      {
        "purpose" => "ml50.oracle.execution.v1",
        "commit" => commit,
        "proposal_sha256" => Canonical.sha256(proposal),
        "spec_sha256" => LanguageAddition.spec_sha256(proposal),
        "evidence_id" => entry.fetch("id"),
        "artifact_sha256" => entry.fetch("artifact_sha256"),
        "producer" => entry.fetch("producer"),
        "verifier" => entry.fetch("verifier"),
        "oracle_sha256" => Canonical.sha256(proposal.fetch("oracle")),
        "positive" => proposal.dig("acceptance", "positive_fixtures").map { |f| f.fetch("sha256") },
        "negative" => proposal.dig("acceptance", "negative_fixtures").map { |f| f.fetch("sha256") },
        "status" => "passed"
      }
    end

    def executed?(proposal, entry, path)
      data = JSON.parse(File.read(path, encoding: "UTF-8"))
      return false unless data.is_a?(Hash) && data["kind"] == entry["kind"] &&
                          data["trust"] == "executed" && data["status"] == "passed" &&
                          data["spec_sha256"] == LanguageAddition.spec_sha256(proposal)
      %w[positive negative].all? do |kind|
        fixtures = proposal.dig("acceptance", "#{kind}_fixtures")
        observations = data.fetch(kind)
        next false unless observations.is_a?(Array) && observations.length == fixtures.length
        observations.zip(fixtures).all? do |row, fixture|
          row.is_a?(Hash) && row["fixture_sha256"] == fixture["sha256"] &&
            row["status"] == (kind == "positive" ? "matched" : "rejected") &&
            row["actual_sha256"].to_s.match?(/\A[a-f0-9]{64}\z/) && row["actual_sha256"] == row["expected_sha256"]
        end
      end
    rescue JSON::ParserError, KeyError
      false
    end

    def valid?(proposal:, entry:, commit:, keys:, receipts:, now:)
      return false unless commit.is_a?(String) && commit.match?(/\A[0-9a-f]{40}\z/) && commit != "0" * 40
      policy = keys.fetch(entry.fetch("producer"))
      return false unless policy.fetch("active") == true && policy.fetch("authority") == "oracle_execution"
      return false unless policy.fetch("proposal_id") == proposal.fetch("proposal_id")
      return false unless policy.fetch("verifier") == entry.fetch("verifier")
      return false unless policy.fetch("oracle_sha256") == Canonical.sha256(proposal.fetch("oracle"))
      public_key = OpenSSL::PKey.read(policy.fetch("public_key"))
      return false unless public_key.oid == "ED25519"
      receipt = receipts.fetch(entry.fetch("id"))
      signed = receipt.except("signature")
      payload = expected(proposal, entry, commit)
      return false if payload["positive"].empty? || payload["negative"].empty?
      return false unless signed.except("issued_at", "expires_at") == payload
      return false unless Time.iso8601(signed.fetch("issued_at")) <= now && now < Time.iso8601(signed.fetch("expires_at"))
      public_key.verify(nil, Base64.strict_decode64(receipt.fetch("signature")), Canonical.json(signed))
    rescue KeyError, ArgumentError, TypeError, NoMethodError, OpenSSL::OpenSSLError
      false
    end
  end
end
