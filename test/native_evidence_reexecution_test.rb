# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "tempfile"
require_relative "../lib/rails_formal/dependency_registry"
require_relative "../lib/rails_formal/native_contract"

# #21.R1 / #60.R2 / #21.G3 helper: a signed attestation is necessary, but a
# trusted runner must also be able to re-execute the attested argv. This test
# runs the real CBMC 6.11.0 and Kani 0.68.0 commands when WSL is available.
# Hosted CI without WSL must report a skip; the parent binds the clean-runner
# replay and must not treat a skip as proof.
class NativeEvidenceReexecutionTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  EVIDENCE = File.join(ROOT, "test/fixtures/contracts/native_evidence")
  CONTRACT = File.join(EVIDENCE, "native_evidence_contract.json")
  NATIVE = File.join(EVIDENCE, "native_evidence_verification.json")
  FAILED_CONTRACT = File.join(EVIDENCE, "native_evidence_contract_failed.json")
  FAILED_NATIVE = File.join(EVIDENCE, "native_evidence_verification_failed.json")
  LOCKFILE = File.join(ROOT, "test/fixtures/contracts/multi_gem.lock")

  def wsl_available?
    _stdout, _stderr, status = Open3.capture3("wsl", "-e", "bash", "-lc", "true")
    status.success?
  rescue Errno::ENOENT
    false
  end

  def skip_without_wsl
    return if wsl_available?

    skip "WSL with the pinned CBMC 6.11.0 / Kani 0.68.0 runner is not available; clean-runner re-execution (#21.G3 / #60.G3) remains pending."
  end

  def attestation_for(entry)
    reference = entry.dig("verification", "attestation")
    refute_nil reference, "#{entry['id']} has no signed attestation"
    JSON.parse(File.read(File.join(ROOT, reference.fetch("path"))))
  end

  def run_cli(contract, *args)
    out, err, status = Open3.capture3(
      RbConfig.ruby, File.join(ROOT, "tools/verify_native_evidence.rb"),
      "--root", ROOT, "--contract", contract, "--lockfile", LOCKFILE, *args
    )
    assert_empty err
    [status.exitstatus, JSON.parse(out)]
  end

  def test_empty_replay_is_not_a_successful_replay
    contract = JSON.parse(File.read(File.join(ROOT, "test/fixtures/contracts/multi_gem_contract.json")))
    contract.fetch("dependencies").select! { |dep| dep["language"] == "ruby" }
    %w[CDigest NativeAuth].each do |gem|
      contract.fetch("declared_unsupported") << { "gem" => gem, "reason" => "Outside this Ruby-only fixture" }
    end
    Tempfile.create(["ruby-only", ".json"]) do |file|
      file.write(JSON.generate(contract))
      file.close
      assert_equal 0, run_cli(file.path).first
      code, report = run_cli(file.path, "--reexecute")
      assert_equal 3, code
      assert_equal "registered", report.dig("audit", "status")
      assert_includes report.fetch("reexecution_issues"), "no native dependencies to replay"
      assert_empty report.fetch("reexecution")
    end
  end

  def test_rejected_audit_never_starts_the_runner
    code, report = run_cli(CONTRACT, "--native", NATIVE, "--target-commit", "a" * 40, "--reexecute")
    assert_equal 3, code
    assert_includes report.fetch("reexecution_issues"), "dependency audit failed"
    assert_empty report.fetch("reexecution")
  end

  def test_duplicate_native_id_fails_audit_even_without_reexecution
    registry = JSON.parse(File.read(NATIVE))
    rows = registry.fetch("dependencies")
    rows.unshift({ "id" => rows.first.fetch("id") })
    Tempfile.create(["duplicate-native", ".json"]) do |file|
      file.write(JSON.generate(registry))
      file.close
      [[], ["--reexecute"]].each do |options|
        code, report = run_cli(CONTRACT, "--native", file.path, *options)
        assert_equal 3, code
        assert_equal "failed", report.fetch("status")
        assert_includes report.dig("audit", "issues").join(" "), "duplicate native dependency id"
        assert_empty report.fetch("reexecution")
      end
    end
  end

  def test_cli_replays_the_complete_signed_batch
    skip_without_wsl
    code, report = run_cli(CONTRACT, "--native", NATIVE, "--reexecute")
    assert_equal 0, code, report["reexecution_issues"].inspect
    assert_equal %w[0.68.0 6.11.0], report.fetch("reexecution").map { |row| row.dig("result", "observed_tool_version") }.sort
  end

  def recorded_run(tool)
    entry = JSON.parse(File.read(NATIVE)).fetch("dependencies").find { |row| row.dig("verification", "tool") == tool }
    document = attestation_for(entry)
    [document, File.read(File.join(ROOT, document.dig("output", "path")))]
  end

  def replay_recording(document, text, stderr: "", exit_status: 0, validator: RailsFormal::NativeContract)
    executor = lambda do |request, _|
      if request.fetch("command").last == "--version"
        version = document.fetch("tool_version")
        label = document.fetch("tool") == "kani" ? "Kani Rust Verifier #{version}" : version
        { "stdout" => label, "stderr" => "", "exit_status" => 0 }
      else
        { "stdout" => text, "stderr" => stderr, "exit_status" => exit_status }
      end
    end
    validator.reexecute(attestation: document, executor: executor, root: ROOT)
  end

  def test_kani_requires_individual_successes_for_exact_attested_harnesses
    document, text = recorded_run("kani")
    assert_equal "matched", replay_recording(document, text)["status"]
    retimed = text.gsub(/^Verification Time: .+$/, "Verification Time: 1.0s")
    refute_equal text, retimed
    assert_equal "matched", replay_recording(document, retimed)["status"]
    altered = replay_recording(document, "unattested output\n" + text)
    assert_equal "mismatched", altered["status"]
    assert_includes altered["issues"], "re-execution normalized output digest differs from the attestation"
    assert_equal "mismatched", replay_recording(document, "Verification Time: other text\n" + text)["status"]
    other = text.sub("Checking harness no_self_approval...", "Checking harness no_self_approval_other...")
    rejected = replay_recording(document, other, stderr: "warning: no_self_approval\n")
    assert_equal "mismatched", rejected["status"]
    refute_includes rejected.fetch("properties_seen"), "no_self_approval"
    [text.sub("0 of 1 failed", "0 of 0 failed"),
     text.sub("0 of 1 failed", "0 of 2 failed"),
     text.sub("no_self_approval...", "allowed_matches_inequality..."),
     text.sub("VERIFICATION:- SUCCESSFUL", "VERIFICATION:- SKIPPED"),
     text.sub("2 total.", "3 total."), text.lines[0...-1].join].each do |changed|
      refute_equal text, changed
      digest = Digest::SHA256.hexdigest(RailsFormal::NativeContract.normalized_output(changed, tool: "kani"))
      updated = document.merge("output" => document["output"].merge("normalized_sha256" => digest))
      assert_equal "mismatched", replay_recording(updated, changed)["status"]
    end
    assert_equal "mismatched", replay_recording(document, "", stderr: text)["status"]
    assert_equal "mismatched", replay_recording(document.merge("properties" => []), text)["status"]
    assert_equal "mismatched", replay_recording(document.merge("exit_status" => 1), text, exit_status: 1)["status"]
  end

  def test_removing_property_comparison_accepts_the_wrong_harness_despite_consistent_digests
    path = File.join(ROOT, "lib/rails_formal/native_contract.rb")
    source = File.read(path)
    gate = 'issues.concat(binding.fetch("issues"))'
    assert_equal 1, source.lines.count { |line| line.strip == gate }
    sandbox = Module.new
    sandbox.module_eval(source.sub(gate, ""), path, 1)
    mutant = sandbox.const_get(:RailsFormal).const_get(:NativeContract)

    document, text = recorded_run("kani")
    changed = text.sub("Checking harness no_self_approval...", "Checking harness no_self_approval_other...")
    digest = Digest::SHA256.hexdigest(RailsFormal::NativeContract.normalized_output(changed, tool: "kani"))
    updated = document.merge("output" => document["output"].merge("normalized_sha256" => digest))
    assert_equal "mismatched", replay_recording(updated, changed).fetch("status")
    assert_equal "matched", replay_recording(updated, changed, validator: mutant).fetch("status")
  end

  def test_cbmc_property_names_descriptions_and_totals_must_match_even_with_recomputed_digest
    document, text = recorded_run("cbmc")
    assert_equal "matched", replay_recording(document, text)["status"]
    [text.sub("fixture_digest.unwind.0]", "fixture_digest.unwind.01]"),
     text.sub("one-byte FNV-1a step", "different assertion"),
     text.sub("0 of 10 failed", "0 of 11 failed"),
     text.sub(": SUCCESS", ": UNKNOWN"),
     text.sub("** Results:", "** Results:\n[extra] line 10 unrelated: SUCCESS")].each do |changed|
      refute_equal text, changed
      output = document.fetch("output").merge("normalized_sha256" => Digest::SHA256.hexdigest(changed))
      result = replay_recording(document.merge("output" => output), changed)
      assert_equal "mismatched", result.fetch("status")
      assert_equal output.fetch("normalized_sha256"), result.fetch("observed_normalized_sha256")
    end
  end

  def test_zero_error_counters_never_suppress_other_failure_signals
    ["0 errors: UNKNOWN", "0 of 2 failed: TIMEOUT", "VERIFICATION FAILED: SUCCESS",
     '{"errors":0,"encountered-error":true}', "verification timed out"].each do |diagnostic|
      scan = RailsFormal::NativeContract.scan_output("#{diagnostic}\nVERIFICATION SUCCESSFUL\n", tool: "cbmc")
      assert_equal "failure", scan.fetch("status"), diagnostic
    end
  end

  def test_kani_version_is_checked_before_running_the_harness
    attestation = { "tool" => "kani", "tool_version" => "0.68.0", "command" => ["kani-driver", "proof.rs"] }
    calls = []
    executor = lambda do |request, _root|
      calls << request.fetch("command")
      { "stdout" => "Kani Rust Verifier 0.67.0 (standalone)\nCBMC 0.68.0\n", "exit_status" => 0 }
    end
    result = RailsFormal::NativeContract.reexecute(attestation: attestation, executor: executor, root: ROOT)
    assert_equal "mismatched", result.fetch("status")
    assert_equal "0.67.0", result.fetch("observed_tool_version")
    assert_equal [["kani-driver", "--version"]], calls
  end

  def test_signed_real_evidence_reexecutes_with_the_same_semantics
    skip_without_wsl
    contract = JSON.parse(File.read(CONTRACT))
    native = JSON.parse(File.read(NATIVE))
    report = RailsFormal::DependencyRegistry.audit(
      contract: contract, lockfile: LOCKFILE, native_registry: native, root: ROOT
    )
    assert_equal "registered", report.fetch("status"), report.fetch("dependencies").flat_map { _1.fetch("issues") }.join("\n")

    executor = RailsFormal::NativeContract.wsl_executor
    report.fetch("dependencies").each do |dependency|
      entry = native.fetch("dependencies").find { _1.fetch("id") == dependency.fetch("id") }
      result = RailsFormal::NativeContract.reexecute(
        attestation: attestation_for(entry), executor: executor, root: ROOT
      )
      assert_equal "matched", result.fetch("status"), "#{dependency['id']}: #{result.fetch('issues').join('; ')}"
      assert_equal 0, result.fetch("exit_status")
      assert_equal entry.dig("verification", "version"), result.fetch("observed_tool_version")
    end
  end

  def test_deliberately_failing_runs_stay_failed_on_reexecution
    skip_without_wsl
    native = JSON.parse(File.read(FAILED_NATIVE))
    executor = RailsFormal::NativeContract.wsl_executor
    native.fetch("dependencies").each do |entry|
      result = RailsFormal::NativeContract.reexecute(
        attestation: attestation_for(entry), executor: executor, root: ROOT
      )
      assert_equal "mismatched", result.fetch("status")
      assert_equal entry.dig("verification", "version"), result.fetch("observed_tool_version")
      assert_equal entry.dig("verification", "tool_run", "exit_status"), result.fetch("exit_status")
      refute_empty result.fetch("issues"), "#{entry['id']} unexpectedly re-executed as a success"
    end
  end
end
