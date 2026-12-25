# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "tmpdir"
require "open3"
require_relative "../lib/ml50/language_addition"

class ML50OracleReceiptTest < Minitest::Test
  L = ML50::LanguageAddition
  ROOT = File.expand_path("..", __dir__)
  REL = "test/fixtures/ml50/language"
  NOW = Time.utc(2026, 12, 14)
  COMMIT = "a" * 40

  def setup
    @root = Dir.mktmpdir("receipt107")
    @folder = File.join(@root, REL)
    FileUtils.mkdir_p(@folder)
    FileUtils.cp_r(File.join(ROOT, REL, "."), @folder)
    @proposal = JSON.parse(File.read(File.join(@folder, "neutral_example_proposal.json")))
    @entry = @proposal["evidence"].first
    @entry["trust"] = "executed"
    @key = OpenSSL::PKey.generate_key("ED25519")
    @policy = { "authority" => "oracle_execution", "active" => true, "proposal_id" => @proposal["proposal_id"],
                "verifier" => @entry["verifier"], "public_key" => @key.public_to_pem,
                "oracle_sha256" => ML50::Canonical.sha256(@proposal["oracle"]) }
    @artifact = { "kind" => @entry["kind"], "spec_sha256" => L.spec_sha256(@proposal),
                  "trust" => "executed", "status" => "passed" }
    # Synthetic signed test vectors only. No production credentials or proof.
    %w[positive negative].each do |kind|
      sha = @proposal.dig("acceptance", "#{kind}_fixtures", 0, "sha256")
      digest = Digest::SHA256.hexdigest("test vector #{kind}")
      @artifact[kind] = [{ "fixture_sha256" => sha, "status" => kind == "positive" ? "matched" : "rejected",
                           "expected_sha256" => digest, "actual_sha256" => digest }]
    end
    sign
  end

  def teardown
    FileUtils.remove_entry(@root)
  end

  def sign
    path = File.join(@root, @entry["artifact_path"])
    File.binwrite(path, JSON.generate(@artifact))
    @entry["artifact_sha256"] = ML50::Canonical.file_sha256(path)
    @receipt = ML50::OracleReceipt.expected(@proposal, @entry, COMMIT).merge(
      "issued_at" => (NOW - 60).iso8601, "expires_at" => (NOW + 60).iso8601)
    @receipt["signature"] = Base64.strict_encode64(@key.sign(nil, ML50::Canonical.json(@receipt)))
  end

  def check(commit: COMMIT, now: NOW, receipts: { @entry["id"] => @receipt })
    L.validate_proposal(root: @root, proposal: @proposal, commit: commit, now: now,
                        oracle_keys: { @entry["producer"] => @policy }, receipts: receipts)
  end

  def rejected(report)
    assert_equal "invalid", report["status"]
    refute report.dig("evidence", "authenticated_execution")
  end

  def test_detached_authority_and_freshness
    result = check
    assert_equal "valid", result["status"], result["blockers"].inspect
    assert result.dig("evidence", "authenticated_execution")
    rejected(check(receipts: {}))
    rejected(check(commit: "b" * 40))
    rejected(check(now: NOW + 60))
    rejected(check(now: NOW - 120))
    @policy["active"] = false
    rejected(check)
    @policy["active"] = true
    @policy["public_key"] = OpenSSL::PKey.generate_key("ED25519").public_to_pem
    rejected(check)
  end

  def test_even_a_signed_failed_or_partial_run_is_rejected
    @artifact["negative"][0]["status"] = "unknown"
    sign
    rejected(check)
    @artifact["negative"][0]["status"] = "rejected"
    @artifact["positive"][0]["actual_sha256"] = "b" * 64
    sign
    rejected(check)
    @artifact["positive"] = []
    sign
    rejected(check)
  end

  def test_resigned_oracle_substitution_does_not_change_trust_policy
    @proposal["oracle"]["command"][0] = "other-runtime"
    @artifact["spec_sha256"] = L.spec_sha256(@proposal)
    sign
    rejected(check)
  end

  def test_metadata_and_spec_drift
    @receipt["status"] = "unknown"
    rejected(check)
    sign
    @proposal["change_summary"] = "New summary."
    rejected(check)
    @proposal["scope"]["supported"].pop
    rejected(check)
  end

  def test_same_id_replacements
    %w[positive_fixtures negative_fixtures].each do |key|
      altered = JSON.parse(JSON.generate(@proposal))
      altered["acceptance"][key].first["sha256"] = "b" * 64
      assert L.spec_weakening(baseline: @proposal, candidate: altered)["weakened"]
    end
    altered = JSON.parse(JSON.generate(@proposal))
    altered["specification"]["references"].first["url"] = "https://example.invalid/different"
    assert L.spec_weakening(baseline: @proposal, candidate: altered)["weakened"]
  end

  def test_fixture_relabel_does_not_authenticate
    @artifact = JSON.parse(File.read(File.join(ROOT, @entry["artifact_path"])))
    sign
    rejected(check)
  end

  def test_cli_commit_cannot_be_selected_by_the_proposal
    _, error, status = Open3.capture3(RbConfig.ruby, File.join(ROOT, "tools/ml50_language.rb"),
      "validate", "--root", ROOT, "--proposal", File.join(ROOT, REL, "neutral_example_proposal.json"),
      "--commit", "0" * 40)
    refute status.success?
    assert_includes error, "differs from HEAD"
  end
end
