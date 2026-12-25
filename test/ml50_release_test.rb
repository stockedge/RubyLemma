# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/ml50_evidence"
require_relative "support/ml50_fixture"

class ML50ReleaseTest < Minitest::Test
  E = RailsFormal::ML50Evidence

  def setup
    @root = Dir.mktmpdir("ml50-release")
    @ledger, @contracts = ML50Fixture.build(@root)
    @snapshot = JSON.parse(File.read(File.expand_path("../ml50/github_conditions.json", __dir__)))
  end

  def teardown
    FileUtils.remove_entry(@root)
  end

  def check
    E.check(root: @root, ledger: @ledger, contracts: @contracts, git: false)
  end

  def test_projection_matches_original_github_capture
    raw = JSON.parse(File.read(File.expand_path("../audit/github-issues-2026-12-13.json", __dir__)))
    now = Time.iso8601(raw.fetch("captured_at"))
    issues = E.condition_snapshot(raw, now: now).fetch("issues")
    assert_equal 76, issues.size
    assert_equal 499, issues.sum { |row| row.fetch("conditions").size }
    assert_equal issues, @snapshot["issues"]
    raw["issues"].first["body"] << " altered"
    assert_raises(E::InvalidEvidence) { E.condition_snapshot(raw, now: now) }
  end

  def test_incomplete_review_cannot_authorize_release
    @ledger["criteria"].pop
    refute check["ok"]
    report = E.gate(root: @root, ledger: @ledger, contracts: @contracts, git: false,
                    snapshot: @snapshot, allow_incomplete: true)
    refute_equal "passed", report["status"]
    assert_includes report["blockers"], "the release gate requires Git verification"
  end

  def test_rehashed_proof_cannot_substitute_theorem
    row = @ledger["criteria"].first
    path = File.join(@root, "evidence/ruby/proof.json")
    proof = JSON.parse(File.read(path))
    proof["theorem"]["name"] = "Unrelated.trivial"
    File.binwrite(path, JSON.generate(proof))
    sha = E.digest_file(path)
    row["artifacts"].first["sha256"] = sha
    row["evidence"].first["theorem"]["artifact"]["sha256"] = sha
    assert_match(/does not match the bound theorem/, check["blockers"].join)
  end

  def test_rehashed_logs_must_match_counts
    row = @ledger["criteria"].find { |r| r["id"] == "ML50.PYTHON.M2S.C1" }
    item = row["evidence"].first
    path = File.join(@root, "evidence/python/test.log")
    ["", "0 runs, 0 assertions, 0 failures, 0 errors, 0 skips",
     "999 runs, 999 assertions, 0 failures, 0 errors, 0 skips"].each do |log|
      File.binwrite(path, log)
      sha = E.digest_file(path)
      row["artifacts"].first["sha256"] = item["artifacts"].first["sha256"] = sha
      item["execution"]["log_sha256"] = sha
      assert_match(/matching execution summary/, check["blockers"].join)
    end
  end

  def git(*args)
    out, err, status = Open3.capture3("git", "-c", "user.name=Fixture", "-c",
      "user.email=fixture@example.invalid", "-c", "commit.gpgsign=false", *args, chdir: @root)
    assert status.success?, err
    out.strip
  end

  def test_runner_signature_binds_ledger_and_git_policy
    key = OpenSSL::PKey.generate_key("ED25519")
    policy = "rails_formal/assurance/trusted_runners.json"
    runner = { "id" => "fixture", "public_key" => key.public_to_pem, "allowed_evidence_kinds" => %w[test proof] }
    ML50Fixture.write(@root, policy, JSON.generate("runners" => [runner]))
    ML50Fixture.write(@root, @ledger.fetch("contracts_path"), JSON.generate(@contracts))
    git("init", "-q")
    git("add", ".")
    git("commit", "-qm", "fixture")
    head = git("rev-parse", "HEAD")
    @ledger["head"] = head
    payload = -> { E.release_payload(@ledger, @contracts, @snapshot, head, "fixture") }
    bytes = JSON.generate(RailsFormal::Assurance.deep_sort(payload.call))
    @ledger["attestation"] = { "runner_id" => "fixture", "payload" => payload.call,
      "signature" => Base64.strict_encode64(key.sign(nil, bytes)) }
    verify = -> { E.verify_release!(@root, @ledger, @contracts, @snapshot, head) }
    verify.call
    @ledger["criteria"].first["commit"] = "b" * 40
    assert_match(/stale/, assert_raises(E::InvalidEvidence, &verify).message)
    @ledger["attestation"]["payload"] = payload.call
    assert_match(/signature/, assert_raises(E::InvalidEvidence, &verify).message)
    ML50Fixture.write(@root, policy, "{}")
    assert_raises(E::InvalidEvidence, &verify)
  end
end
