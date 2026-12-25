# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require "fileutils"
require_relative "../lib/rails_formal/ml50_evidence"
require_relative "support/ml50_fixture"

class ML50EvidenceTest < Minitest::Test
  E = RailsFormal::ML50Evidence
  HEAD = ML50Fixture::HEAD

  def setup
    @root = Dir.mktmpdir("ml50-evidence")
    @ledger, @contracts = ML50Fixture.build(@root)
  end

  def teardown
    FileUtils.remove_entry(@root) if @root && Dir.exist?(@root)
  end

  def check(ledger: @ledger, contracts: @contracts, head: HEAD)
    E.check(ledger: ledger, contracts: contracts, root: @root, head: head, git: false)
  end

  def copy(document)
    JSON.parse(JSON.generate(document))
  end

  def criterion(document, id)
    document.fetch("criteria").find { |item| item["id"] == id }
  end

  def test_valid_ledger_binds_languages_directions_hashes_tcb_and_execution
    report = check

    assert report.fetch("ok"), report.fetch("blockers").join("\n")
    assert_equal 4, report.fetch("criterion_count")
    assert_equal({ "proved" => 0, "tested" => 0, "assumed" => 1, "unknown" => 3 },
                 report.fetch("status_counts"))
    ruby = criterion(report, "ML50.RUBY.S2M.C1")
    assert_equal "unknown", ruby.fetch("status")
    assert_equal "L0_unknown", ruby.fetch("level")
    assert_equal false, ruby.dig("evidence", 0, "kernel_verified")
    assert_equal "metadata_only", ruby.dig("evidence", 0, "result")
    assert_equal false, ruby.fetch("conditional")
    assert_equal 1, ruby.fetch("input_count")
    python = criterion(report, "ML50.PYTHON.M2S.C1")
    assert_equal "unknown", python.fetch("status")
    assert_equal "L0_unknown", python.fetch("level")
    assert_equal false, python.dig("evidence", 0, "replayed")
    assert_equal false, report.dig("languages", "ruby", "source_to_model", "successful")
    assert_equal false, report.dig("languages", "ruby", "model_to_source", "successful")
  end

  def test_git_proof_requires_independent_lean_binding_even_when_json_matches
    id = "ML50.RUBY.S2M.C1"
    row = criterion(@ledger, id)
    proof = row["evidence"].first
    contract = @contracts.fetch("criteria").fetch(id)
    context = E::Context.new(root: @root, ledger: @ledger, contracts: @contracts, git: true, head: HEAD)
    binding = { language: "ruby", commit: HEAD, tcb: row["tcb"], artifacts: row["artifacts"],
                toolchains: { "lean4" => row["toolchains"].first } }
    error = assert_raises(E::InvalidEvidence) do
      E.validate_proof!(id, proof["id"], proof, contract, binding, context)
    end
    assert_match(/missing independent Lean/, error.message)
    contract["expected_theorems"].first["lean_module"] = "ML50.ContractInputs"
    assert_raises(E::InvalidEvidence) { E.validate_contracts!(@contracts) }
  end

  def test_stale_input_hash_is_rejected
    ledger = copy(@ledger)
    criterion(ledger, "ML50.RUBY.S2M.C1")["inputs"].first["sha256"] = "0" * 64
    report = check(ledger: ledger)

    refute report.fetch("ok")
    assert(report.fetch("blockers").any? { |blocker| blocker.include?("digest is stale") })
  end

  def test_criterion_substituting_uncontracted_input_is_rejected
    ledger = copy(@ledger)
    ruby = criterion(ledger, "ML50.RUBY.S2M.C1")
    substituted = "examples/python/policy.py"
    substituted_digest = E.digest_file(File.join(@root, substituted))
    ruby["inputs"] = [{ "path" => substituted, "sha256" => substituted_digest }]
    test_evidence = ruby["evidence"].find { |item| item["kind"] == "test" }
    test_evidence["input"] = substituted
    test_evidence["execution"]["input"] = substituted
    test_evidence["execution"]["input_sha256"] = substituted_digest
    report = check(ledger: ledger)

    refute report.fetch("ok")
    assert(report.fetch("blockers").any? { |blocker| blocker.include?("missing required input") },
           report.fetch("blockers").join("\n"))
  end

  def test_execution_log_with_plural_failures_and_errors_is_rejected
    File.write(File.join(@root, "evidence/python/test.log"),
               "7 runs, 9 assertions, 2 failures, 1 errors, 0 skips\n")
    ledger = copy(@ledger)
    python = criterion(ledger, "ML50.PYTHON.M2S.C1")
    log_digest = E.digest_file(File.join(@root, "evidence/python/test.log"))
    python["artifacts"].first["sha256"] = log_digest
    python["evidence"].first["artifacts"].first["sha256"] = log_digest
    python["evidence"].first["execution"]["log_sha256"] = log_digest
    report = check(ledger: ledger)

    refute report.fetch("ok")
    assert(report.fetch("blockers").any? { |blocker| blocker.include?("log contains a failure") },
           report.fetch("blockers").join("\n"))
  end

  def test_wrong_language_evidence_is_rejected
    ledger = copy(@ledger)
    criterion(ledger, "ML50.RUBY.S2M.C1")["evidence"].first["language"] = "python"
    report = check(ledger: ledger)

    refute report.fetch("ok")
    assert(report.fetch("blockers").any? { |blocker| blocker.include?("language") })
  end

  def test_wrong_direction_evidence_is_rejected
    ledger = copy(@ledger)
    criterion(ledger, "ML50.RUBY.S2M.C1")["evidence"].first["direction"] = "model_to_source"
    report = check(ledger: ledger)

    refute report.fetch("ok")
    assert(report.fetch("blockers").any? { |blocker| blocker.include?("direction") })
  end

  def test_unrelated_theorem_is_rejected
    ledger = copy(@ledger)
    criterion(ledger, "ML50.RUBY.S2M.C1").dig("evidence", 0, "theorem")["name"] = "RailsFormal.Unrelated"
    report = check(ledger: ledger)

    refute report.fetch("ok")
    assert(report.fetch("blockers").any? { |blocker| blocker.include?("unrelated") })
  end

  def test_self_declared_proof_level_and_unverified_proof_are_rejected
    declared = copy(@ledger)
    criterion(declared, "ML50.PYTHON.M2S.C1")["declared_level"] = "L4_kernel_proved"
    report = check(ledger: declared)
    refute report.fetch("ok")
    assert(report.fetch("blockers").any? { |blocker| blocker.include?("self-declared level") })

    unverified = copy(@ledger)
    criterion(unverified, "ML50.RUBY.S2M.C1").dig("evidence", 0, "theorem")["kernel_verified"] = false
    report = check(ledger: unverified)
    refute report.fetch("ok")
    assert(report.fetch("blockers").any? { |blocker| blocker.include?("not kernel-verified") })

    wrong_version = copy(@ledger)
    criterion(wrong_version, "ML50.RUBY.S2M.C1").dig("evidence", 0, "theorem")["verifier_version"] = "4.35.0"
    report = check(ledger: wrong_version)
    refute report.fetch("ok")
    assert(report.fetch("blockers").any? { |blocker| blocker.include?("verifier version") })
  end

  def test_contract_change_without_rebinding_is_rejected
    contracts = copy(@contracts)
    contracts["criteria"]["ML50.RUBY.S2M.C1"]["approval"] =
      "a different approval that keeps the old ledger binding"
    report = check(contracts: contracts)

    refute report.fetch("ok")
    assert(report.fetch("blockers").any? { |blocker| blocker.include?("stale") })
  end

  def test_assumed_and_unknown_are_not_success_in_the_gate
    report = E.gate(ledger: @ledger, contracts: @contracts, root: @root, head: HEAD, git: false)

    assert_equal "failed", report.fetch("status")
    assert(report.fetch("blockers").any? { |blocker| blocker.include?("assumed") })
    assert(report.fetch("blockers").any? { |blocker| blocker.include?("unknown") })
    assert_equal 1, report.dig("evidence", "status_counts", "assumed")
    assert_equal 3, report.dig("evidence", "status_counts", "unknown")
  end

  def test_dependency_change_invalidates_and_requires_rebinding_at_head
    changed = E.invalidate(
      ledger: @ledger, changed_paths: ["examples/ruby/leave.rb"], head: HEAD
    )
    assert_equal "incremental_reverification", changed.fetch("status")
    row = changed.fetch("criteria").find { |item| item["criterion"] == "ML50.RUBY.S2M.C1" }
    assert_equal true, row.fetch("reverification_required")
    assert_equal true, row.fetch("reverified_at_head")
    assert_empty changed.fetch("blockers")

    stale = E.invalidate(
      ledger: @ledger, changed_paths: ["examples/ruby/leave.rb"], head: "b" * 40
    )
    assert_equal "failed", stale.fetch("status")
    assert(stale.fetch("blockers").any? { |blocker| blocker.fetch("kind") == "stale_reverification" })

    full = E.invalidate(
      ledger: @ledger, changed_paths: ["ml50/evidence_contracts.json"], head: HEAD
    )
    assert_equal "full_reverification", full.fetch("status")
    assert(full.fetch("global_dependency_changes").include?("ml50/evidence_contracts.json"))

    unrelated = E.invalidate(
      ledger: @ledger, changed_paths: ["docs/unrelated.md"], head: HEAD
    )
    assert_equal true, unrelated.fetch("fallback_full")
    assert_equal ["docs/unrelated.md"], unrelated.fetch("unmapped_paths")
  end

  def test_github_condition_sync_rejects_changed_body_condition_and_extra_conditions
    ledger = copy(@ledger)
    ledger["github_tracking"] = { "required" => true }
    ledger["criteria"].each_with_index do |item, index|
      item["github"] = {
        "issue" => index < 2 ? 92 : 93,
        "condition_id" => index < 2 ? "92.C#{index + 1}" : "93.C#{index - 1}",
        "body_sha256" => index < 2 ? "1" * 64 : "2" * 64,
        "condition_sha256" => format("%064x", index + 1),
        "revision" => index < 2 ? "rev-92" : "rev-93"
      }
    end
    snapshot = {
      "schema_version" => 1,
      "kind" => "rails_formal_ml50_github_condition_snapshot",
      "repository" => "stockedge/lean-ruby-transpiler",
      "captured_at" => "2026-12-13T00:00:00Z",
      "issues" => [
        {
          "number" => 92, "body_sha256" => "1" * 64, "revision" => "rev-92",
          "conditions" => [
            { "id" => "92.C1", "normalized_sha256" => format("%064x", 1) },
            { "id" => "92.C2", "normalized_sha256" => format("%064x", 2) }
          ]
        },
        {
          "number" => 93, "body_sha256" => "2" * 64, "revision" => "rev-93",
          "conditions" => [
            { "id" => "93.C1", "normalized_sha256" => format("%064x", 3) },
            { "id" => "93.C2", "normalized_sha256" => format("%064x", 4) }
          ]
        }
      ]
    }

    synced = E.synchronize(ledger: ledger, snapshot: snapshot)
    assert_equal "synchronized", synced.fetch("status"), synced.fetch("blockers").join("\n")

    changed_body = copy(snapshot)
    changed_body["issues"][0]["body_sha256"] = "9" * 64
    body_report = E.synchronize(ledger: ledger, snapshot: changed_body)
    assert_equal "stale", body_report.fetch("status")
    assert(body_report.fetch("blockers").any? { |blocker| blocker.include?("body changed") })

    changed_condition = copy(snapshot)
    changed_condition["issues"][1]["conditions"][1]["normalized_sha256"] = "8" * 64
    condition_report = E.synchronize(ledger: ledger, snapshot: changed_condition)
    assert_equal "stale", condition_report.fetch("status")
    assert(condition_report.fetch("blockers").any? { |blocker| blocker.include?("text changed") })

    extra = copy(snapshot)
    extra["issues"][0]["conditions"] << { "id" => "92.C3", "normalized_sha256" => "7" * 64 }
    extra_report = E.synchronize(ledger: ledger, snapshot: extra)
    assert_equal "stale", extra_report.fetch("status")
    assert(extra_report.fetch("blockers").any? { |blocker| blocker.include?("no ledger criterion") })
  end

  def test_checked_in_ml50_contracts_are_independently_valid
    contracts = E.contracts_file(File.join(File.expand_path("..", __dir__), "ml50/evidence_contracts.json"))
    E.validate_contracts!(contracts)

    assert_equal 8, contracts.fetch("criteria").length
    %w[ruby python go typescript].each do |language|
      assert contracts.fetch("languages").key?(language)
      assert contracts.fetch("criteria").keys.any? { |id| id.include?(".#{language.upcase}.") }
    end
  end

  def test_cli_exits_zero_for_valid_and_nonzero_for_stale_evidence
    Dir.mktmpdir("ml50-cli") do |directory|
      contracts_path = File.join(directory, "contracts.json")
      ledger_path = File.join(directory, "ledger.json")
      output = File.join(directory, "report.json")
      File.write(contracts_path, JSON.pretty_generate(@contracts) + "\n")
      File.write(ledger_path, JSON.pretty_generate(@ledger) + "\n")

      stdout, stderr, status = Open3.capture3(
        RbConfig.ruby, "scripts/check_ml50_evidence.rb",
        "--root", @root, "--contracts", contracts_path, "--ledger", ledger_path,
        "--head", HEAD, "--no-git", "--output", output, chdir: File.expand_path("..", __dir__)
      )
      assert status.success?, "#{stdout}\n#{stderr}"
      assert_equal "verified", JSON.parse(File.read(output)).fetch("status")

      stale = copy(@ledger)
      criterion(stale, "ML50.RUBY.S2M.C1")["inputs"].first["sha256"] = "0" * 64
      File.write(ledger_path, JSON.pretty_generate(stale) + "\n")
      stdout, stderr, status = Open3.capture3(
        RbConfig.ruby, "scripts/check_ml50_evidence.rb",
        "--root", @root, "--contracts", contracts_path, "--ledger", ledger_path,
        "--head", HEAD, "--no-git", "--output", output, chdir: File.expand_path("..", __dir__)
      )
      refute status.success?, "#{stdout}\n#{stderr}"
      assert_equal "failed", JSON.parse(File.read(output)).fetch("status")
    end
  end
end
