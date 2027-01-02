# frozen_string_literal: true

require "base64"
require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "openssl"
require "tmpdir"
require_relative "../lib/rails_formal/assurance"

# Negative regressions for the authenticity and relevance gates. Each fixture is
# self-contained in a temporary Git repository so the tests run offline and do
# not depend on the checked-in ledger state.
class AssuranceContractTest < Minitest::Test
  A = RailsFormal::Assurance

  def setup
    @root = Dir.mktmpdir("assurance-contract")
    FileUtils.mkdir_p(File.join(@root, "lib"))
    FileUtils.mkdir_p(File.join(@root, "test"))
    FileUtils.mkdir_p(File.join(@root, "runs"))
    File.write(File.join(@root, "lib/fixture.rb"), "module Fixture; VALUE = 1; end\n")
    File.write(File.join(@root, "test/fixture_test.rb"), "require_relative \"../lib/fixture\"\n")
    File.write(File.join(@root, "test/unrelated_test.rb"), "puts :unrelated\n")
    git("init", "-q")
    git("config", "user.email", "assurance-fixture@example.invalid")
    git("config", "user.name", "assurance fixture")
    git("add", "-A")
    git("commit", "-qm", "fixture base")
    @commit = git("rev-parse", "HEAD").strip
    @key = OpenSSL::PKey.generate_key("ED25519")
    @runner_id = "fixture-ed25519"
    @trust = {
      "schema_version" => A::TRUST_SCHEMA_VERSION,
      "kind" => "rails_formal_trusted_runners",
      "generated_artifacts" => {},
      "runners" => [{
        "id" => @runner_id,
        "kind" => "local",
        "public_key" => @key.public_to_pem,
        "allowed_evidence_kinds" => %w[test command model_check replay run proof]
      }],
      "approval" => { "reviewed_by" => "fixture", "reason" => "test" }
    }
    @catalog, @resolution, @contracts, @audit, @states, @attestations = fixture
  end

  def teardown
    FileUtils.remove_entry(@root) if @root && Dir.exist?(@root)
  end

  def git(*args)
    out, err, status = Open3.capture3("git", *args, chdir: @root)
    raise "git #{args.join(' ')} failed: #{err}" unless status.success?

    out
  end

  def digest(relative)
    A.digest_file(File.join(@root, relative))
  end

  def write_json(relative, document)
    path = File.join(@root, relative)
    FileUtils.mkdir_p(File.dirname(path))
    File.write(path, JSON.pretty_generate(document) + "\n")
    A.digest_file(path)
  end

  def fixture_contract
    {
      "property" => "issue_900_criterion_1",
      "subject" => "test/fixture_test.rb",
      "scope" => "fixture issue 900 acceptance criterion 1",
      "observed_property" => "trusted_execution_exit_and_structured_result",
      "check_method" => {
        "kind" => "test",
        "input" => "test/fixture_test.rb",
        "command" => "ruby -w test/fixture_test.rb"
      },
      "expected_proposition" => "The fixture test exits 0 with a passed structured result and zero skips.",
      "required_evidence" => ["test"],
      "boundary_ok" => false,
      "expected_executions" => [{
        "kind" => "test",
        "input" => "test/fixture_test.rb",
        "command" => "ruby -w test/fixture_test.rb"
      }],
      "expected_documents" => [],
      "expected_artifacts" => [],
      "expected_proof" => [],
      "expected_runs" => []
    }
  end

  def fixture
    artifact = {
      "schema_version" => 1,
      "kind" => "rails_formal_run_evidence",
      "argv" => %w[ruby -w test/fixture_test.rb],
      "command" => "ruby -w test/fixture_test.rb",
      "result" => "passed",
      "exit_code" => 0,
      "commit" => @commit,
      "dirty_worktree" => false,
      "input" => "test/fixture_test.rb",
      "input_sha256" => digest("test/fixture_test.rb"),
      "dependencies" => { "lib/fixture.rb" => digest("lib/fixture.rb") },
      "stdout_tail" => "9 runs, 9 assertions, 0 failures, 0 errors, 0 skips\n",
      "stderr_tail" => ""
    }
    artifact_sha = write_json("runs/run.json", artifact)
    item = {
      "id" => "E900-1", "kind" => "test", "path" => "test/fixture_test.rb",
      "command" => "ruby -w test/fixture_test.rb",
      "result" => "9 runs, 9 assertions, 0 failures, 0 errors, 0 skips",
      "sha256" => artifact["input_sha256"], "commit" => @commit,
      "supported_criteria" => ["900.C1"],
      "execution" => {
        "path" => "runs/run.json", "sha256" => artifact_sha,
        "command" => artifact["command"], "result" => "passed", "exit_code" => 0,
        "commit" => @commit, "input" => artifact["input"],
        "input_sha256" => artifact["input_sha256"],
        "dependencies" => artifact["dependencies"],
        "structured_result" => A.structured_result(artifact)
      },
      "boundary" => "neutral temporary fixture"
    }
    contract = fixture_contract
    contracts = {
      "schema_version" => A::CONTRACT_SCHEMA_VERSION,
      "kind" => "rails_formal_criterion_contracts",
      "criteria" => { "900.C1" => contract },
      "changes" => [{
        "id" => "CC-fixture", "reason" => "fixture", "diff" => "fixture",
        "approved_by" => "fixture review", "approval" => "fixture approval",
        "before" => {}, "after" => { "900.C1" => A.canonical_contract_sha256(contract) }
      }]
    }
    catalog = {
      "issues" => [{
        "number" => 900, "title" => "fixture", "priority" => "P0",
        "acceptance_criteria" => ["fixture criterion"]
      }]
    }
    resolution = {
      "issues" => {
        "900" => {
          "status" => "resolved", "criteria" => ["tested"],
          "evidence" => [item], "criterion_evidence" => [[0]]
        }
      }
    }
    audit = { "issues" => { "900" => { "verdict" => "verified", "blockers" => [], "required_to_close" => [] } } }
    states = {
      "schema_version" => A::STATE_SNAPSHOT_SCHEMA_VERSION,
      "kind" => "rails_formal_github_issue_state_snapshot",
      "captured_at" => "2026-12-10T00:00:00Z", "provider" => "fixture",
      "issues" => [{ "number" => 900, "state" => "CLOSED", "title" => "fixture", "url" => "fixture" }]
    }
    attestations = [attestation_for("runs/run.json", artifact)]
    [catalog, resolution, contracts, audit, states, attestations]
  end

  def attestation_for(relative, artifact)
    payload = {
      "artifact_path" => relative,
      "artifact_sha256" => digest(relative),
      "artifact_kind" => artifact["kind"],
      "issued_at" => "2026-12-10T00:00:00Z",
      "command" => artifact["command"],
      "commit" => artifact["commit"],
      "exit_code" => artifact["exit_code"],
      "input" => artifact["input"],
      "input_sha256" => artifact["input_sha256"],
      "dependencies" => artifact["dependencies"],
      "dirty_worktree" => artifact["dirty_worktree"],
      "structured_result" => A.structured_result(artifact)
    }
    signature = @key.sign(nil, JSON.generate(A.deep_sort(payload)))
    {
      "schema_version" => A::ATTESTATION_SCHEMA_VERSION,
      "kind" => "rails_formal_run_attestation",
      "runner_id" => @runner_id,
      "artifact_path" => relative,
      "artifact_sha256" => payload["artifact_sha256"],
      "payload" => payload,
      "signature" => Base64.strict_encode64(signature)
    }
  end

  def refresh_artifact!
    record = JSON.parse(File.read(File.join(@root, "runs/run.json"), encoding: "UTF-8"))
    artifact_sha = write_json("runs/run.json", record)
    item = @resolution.fetch("issues").fetch("900").fetch("evidence").first
    item["execution"]["sha256"] = artifact_sha
    item["execution"]["result"] = record["result"]
    item["execution"]["exit_code"] = record["exit_code"]
    item["execution"]["commit"] = record["commit"]
    item["execution"]["input"] = record["input"]
    item["execution"]["input_sha256"] = record["input_sha256"]
    item["execution"]["dependencies"] = record["dependencies"]
    item["execution"]["structured_result"] = A.structured_result(record)
    item["commit"] = record["commit"]
    item["sha256"] = record["input_sha256"] if item["path"] == record["input"]
    @attestations = [attestation_for("runs/run.json", record)]
    record
  end

  def validate
    A.validate!(
      catalog: @catalog, resolution: @resolution, root: @root, audit: @audit,
      contracts: @contracts, issue_states: @states,
      trusted_runners: @trust, attestations: @attestations
    )
  end

  def test_stale_file_does_not_mask_execution_or_status_errors
    entry = @resolution.fetch("issues").fetch("900")
    File.write(File.join(@root, "test/fixture_test.rb"), "puts :changed\n")
    entry.fetch("evidence").first["result"] = "failed"
    entry["status"] = "open"
    error = assert_raises(A::InvalidAssurance) { validate }
    assert_match(/issue 900: evidence digest is stale/, error.message)
    assert_match(/issue 900: criterion 900.C1: non-success result/, error.message)
    assert_match(/issue 900: status .* does not match/, error.message)
  end

  def test_batch_reader_preserves_boundaries_and_rejects_non_blobs
    context = A::Context.new(root: @root, git: true, blob_cache: {})
    A.with_blob_reader(context) do
      assert_nil A.committed_digest(@root, @commit, "missing.rb", context)
      assert_raises(A::InvalidAssurance) { A.committed_digest(@root, @commit, "lib", context) }
      assert_raises(A::InvalidAssurance) { A.committed_digest(@root, @commit, "x\nHEAD", context) }
      assert_equal digest("lib/fixture.rb"), A.committed_digest(@root, @commit, "lib/fixture.rb", context)
    end
    assert_nil context.blob_reader
  end

  def test_genuine_bound_execution_passes
    report = validate
    assert_equal true, report.fetch("ok")
    assert_equal "resolved", report.fetch("issues").first.fetch("status")
  end

  def test_unrelated_passing_test_with_a_criterion_id_is_rejected
    item = @resolution.fetch("issues").fetch("900").fetch("evidence").first
    unrelated = "test/unrelated_test.rb"
    item["path"] = unrelated
    item["sha256"] = digest(unrelated)
    item["command"] = "ruby -w #{unrelated}"
    item["execution"]["input"] = unrelated
    item["execution"]["input_sha256"] = digest(unrelated)
    item["execution"]["command"] = item["command"]
    record = JSON.parse(File.read(File.join(@root, "runs/run.json"), encoding: "UTF-8"))
    record["input"] = unrelated
    record["input_sha256"] = digest(unrelated)
    record["command"] = item["command"]
    record["argv"] = ["ruby", "-w", unrelated]
    write_json("runs/run.json", record)
    @attestations = [attestation_for("runs/run.json", record)]
    error = assert_raises(A::InvalidAssurance) { validate }
    assert_match(/independent contract/, error.message)
  end

  def test_signed_run_cannot_claim_a_different_argument_vector
    record = JSON.parse(File.binread(File.join(@root, "runs/run.json")))
    validate
    [%w[ruby -e exit], %w[ruby -w test/fixture_test.rb -n small], nil, [], [false]].each do |argv|
      changed = argv.nil? ? record.except("argv") : record.merge("argv" => argv)
      write_json("runs/run.json", changed)
      refresh_artifact!
      error = assert_raises(A::InvalidAssurance) { validate }
      assert_match(/structured result/, error.message)
    end
  end

  def test_hand_written_run_json_with_matching_hash_is_rejected
    record = JSON.parse(File.read(File.join(@root, "runs/run.json"), encoding: "UTF-8"))
    @attestations = []
    write_json("runs/run.json", record)
    refresh_artifact!
    @attestations = []
    error = assert_raises(A::InvalidAssurance) { validate }
    assert_match(/no trusted runner attestation/, error.message)
  end

  def test_forged_attestation_signature_is_rejected
    @attestations.first["signature"] = Base64.strict_encode64("forged" * 8)
    error = assert_raises(A::InvalidAssurance) { validate }
    assert_match(/signature is invalid/, error.message)
  end

  def test_required_skip_with_exit_zero_is_rejected
    record = JSON.parse(File.read(File.join(@root, "runs/run.json"), encoding: "UTF-8"))
    record["stdout_tail"] = "9 runs, 9 assertions, 0 failures, 0 errors, 1 skips\n"
    write_json("runs/run.json", record)
    refresh_artifact!
    @resolution.fetch("issues").fetch("900").fetch("evidence").first["result"] =
      "9 runs, 9 assertions, 0 failures, 0 errors, 1 skips"
    error = assert_raises(A::InvalidAssurance) { validate }
    assert_match(/skip/, error.message)
  end

  def test_stale_commit_is_rejected
    record = JSON.parse(File.read(File.join(@root, "runs/run.json"), encoding: "UTF-8"))
    record["commit"] = "deadbeefdeadbeefdeadbeefdeadbeefdeadbeef"
    write_json("runs/run.json", record)
    refresh_artifact!
    error = assert_raises(A::InvalidAssurance) { validate }
    assert_match(/not in the repository|stale/, error.message)
  end

  def test_dirty_dependency_not_matching_the_commit_blob_is_rejected
    record = JSON.parse(File.read(File.join(@root, "runs/run.json"), encoding: "UTF-8"))
    File.write(File.join(@root, "lib/fixture.rb"), "module Fixture; VALUE = 2; end\n")
    record["dependencies"] = { "lib/fixture.rb" => digest("lib/fixture.rb") }
    record["dirty_worktree"] = true
    write_json("runs/run.json", record)
    refresh_artifact!
    error = assert_raises(A::InvalidAssurance) { validate }
    assert_match(/dirty-tree input|does not match/, error.message)
  end

  def test_ledger_cannot_hide_attested_dependencies
    @resolution.fetch("issues").fetch("900").fetch("evidence").first.fetch("execution")["dependencies"] = {}
    error = assert_raises(A::InvalidAssurance) { validate }
    assert_match(/run artifact dependencies do not match/, error.message)
  end

  def test_untracked_dependency_is_rejected
    record = JSON.parse(File.read(File.join(@root, "runs/run.json"), encoding: "UTF-8"))
    File.write(File.join(@root, "lib/untracked.rb"), "module Untracked; end\n")
    record["dependencies"]["lib/untracked.rb"] = digest("lib/untracked.rb")
    write_json("runs/run.json", record)
    refresh_artifact!
    error = assert_raises(A::InvalidAssurance) { validate }
    assert_match(/untracked dependency/, error.message)
  end

  def test_closed_github_issue_with_open_ledger_is_rejected
    @resolution.fetch("issues").fetch("900")["status"] = "open"
    @resolution.fetch("issues").fetch("900")["criteria"] = ["not_run"]
    @resolution.fetch("issues").fetch("900")["criterion_evidence"] = [[]]
    error = assert_raises(A::InvalidAssurance) { validate }
    assert_match(/CLOSED on GitHub but the ledger/, error.message)
  end

  def test_open_github_issue_with_resolved_ledger_is_rejected
    @states.fetch("issues").first["state"] = "OPEN"
    error = assert_raises(A::InvalidAssurance) { validate }
    assert_match(/OPEN on GitHub but the ledger says resolved/, error.message)
  end

  def test_open_review_issue_outside_the_ledger_is_rejected
    @states.fetch("issues") << {
      "number" => 901, "state" => "OPEN", "title" => "[review] untracked fixture", "url" => "fixture"
    }
    error = assert_raises(A::InvalidAssurance) { validate }
    assert_match(/open review issue #901 is outside the ledger/, error.message)
  end

  def test_unapproved_contract_change_is_rejected
    @contracts.dig("criteria", "900.C1")["expected_proposition"] = "a different proposition"
    error = assert_raises(A::InvalidAssurance) { validate }
    assert_match(/changed without a recorded reason, diff, and approval/, error.message)
  end

  def test_contract_change_without_reason_diff_approval_is_rejected
    change = @contracts.fetch("changes").first
    change.delete("reason")
    error = assert_raises(A::InvalidAssurance) { validate }
    assert_match(/reason is required/, error.message)
  end
end
