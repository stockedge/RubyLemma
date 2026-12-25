# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "openssl"
require "tmpdir"
require_relative "../lib/rails_formal/dependency_registry"
require_relative "../lib/rails_formal/native_contract"

class DependencyRegistryTest < Minitest::Test
  D = RailsFormal::DependencyRegistry
  ROOT = File.expand_path("..", __dir__)
  LOCKFILE = File.join(ROOT, "test/fixtures/contracts/native_auth.lock")
  EXTRA_LOCKFILE = File.join(ROOT, "test/fixtures/contracts/native_auth_with_extra.lock")
  REAL_LOCKFILE = File.join(ROOT, "rails_example/Gemfile.lock")
  CERTIFICATE_SHA = "e206e157cf2ae83d1028be63489ab639dc25772112b786102ae2a1825a5f9458"

  def contract
    JSON.parse(File.read(File.join(ROOT, "test/fixtures/contracts/native_auth_contract.json")))
  end

  def native
    JSON.parse(File.read(File.join(ROOT, "test/fixtures/contracts/native_auth_verification.json")))
  end

  def audit(overrides = {})
    D.audit(contract: overrides.fetch(:contract, contract), lockfile: overrides.fetch(:lockfile, LOCKFILE),
            native_registry: overrides.fetch(:native, native), root: ROOT)
  end

  def test_native_contract_binds_version_source_and_certificate_but_synthetic_is_not_a_proof
    report = audit
    assert_equal "registered", report.fetch("status")
    dependency = report.fetch("dependencies").first
    assert_equal "1.2.3", dependency.fetch("version")
    assert_equal "1.2.3", dependency.fetch("lockfile_version")
    assert_equal "kani", dependency.dig("native_verification", "tool")
    assert_equal "proved", dependency.dig("native_verification", "status")
    assert_equal true, dependency.dig("native_verification", "synthetic")
    assert_equal true, dependency.dig("native_verification", "certificate", "exists")
    assert_equal "S2", dependency.fetch("assurance_cap")
    assert_includes dependency.fetch("warnings").join(" "), "synthetic"
    assert_equal "complete", report.dig("lockfile", "status")
    assert_equal ["rack"], report.dig("lockfile", "declared_unsupported").keys
    assert_equal 1, report.dig("lockfile", "coverage", "declared_unsupported")
    assert_equal({ "NativeAuth" => "1.2.3", "rack" => "2.2.8" }, report.dig("lockfile", "gems"))
    assert_equal "not_pinned", report.dig("binding", "status")
    assert_match(/\A[0-9a-f]{64}\z/, report.dig("binding", "binding_sha256"))
  end

  def test_the_real_lockfile_fails_closed_when_most_gems_are_unreviewed
    report = audit(lockfile: REAL_LOCKFILE)
    assert_equal "incomplete", report.fetch("status")
    assert_equal "incomplete", report.dig("lockfile", "status")
    assert_operator report.dig("lockfile", "unregistered_gems").length, :>, 0
    assert_operator report.dig("lockfile", "coverage", "unreviewed"), :>, 0
    dependency = report.fetch("dependencies").first
    assert_equal "incomplete", dependency.fetch("status")
    assert_includes dependency.fetch("issues").join(" "), "not present in"
  end

  def test_version_mismatch_and_missing_version_pin_fail_closed
    mismatched = contract
    mismatched["dependencies"].first["version"] = "9.9.9"
    report = audit(contract: mismatched)
    assert_equal "incomplete", report.fetch("status")
    assert_includes report.fetch("dependencies").first.fetch("issues").join(" "), "differs from the contract version"

    unpinned = contract
    unpinned["dependencies"].first.delete("version")
    report = audit(contract: unpinned)
    assert_equal "incomplete", report.fetch("status")
    assert_includes report.fetch("dependencies").first.fetch("issues").join(" "), "does not pin a lockfile version"
  end

  def test_unreviewed_lockfile_gems_must_be_declared_unsupported_with_a_reason
    Dir.mktmpdir do |dir|
      lockfile = File.join(dir, "Gemfile.lock")
      File.write(lockfile, <<~LOCK)
        GEM
          remote: https://rubygems.org/
          specs:
            NativeAuth (1.2.3)
              rack (>= 2.0)
            rack (2.2.8)
            mystery (0.0.1)

        PLATFORMS
          ruby
      LOCK
      report = audit(lockfile: lockfile)
      assert_equal "incomplete", report.fetch("status")
      assert_equal ["mystery"], report.dig("lockfile", "unregistered_gems")

      allowed = contract
      allowed["declared_unsupported"] << { "gem" => "mystery", "reason" => "not on the authorization path" }
      report = audit(contract: allowed, lockfile: lockfile)
      assert_equal "registered", report.fetch("status")
      assert_equal "complete", report.dig("lockfile", "status")
    end
  end

  def test_declared_unsupported_gem_that_is_absent_from_the_lockfile_is_incomplete
    broken = contract
    broken["declared_unsupported"] << { "gem" => "not_installed", "reason" => "typo" }
    report = audit(contract: broken)
    assert_equal "incomplete", report.dig("lockfile", "status")
    assert_equal ["not_installed"], report.dig("lockfile", "missing_declared_gems")
  end

  def test_operation_surface_must_appear_in_the_declared_source
    missing = contract
    missing["dependencies"].first["source_paths"] = ["test/fixtures/contracts/does_not_exist.rb"]
    report = audit(contract: missing)
    assert_equal "incomplete", report.fetch("status")
    assert_includes report.fetch("dependencies").first.fetch("issues").join(" "), "source is missing"

    renamed = contract
    renamed["dependencies"].first["operation"] = "NativeAuth.renamed?"
    renamed["dependencies"].first["native_calls"] = ["NativeAuth.renamed?"]
    report = audit(contract: renamed)
    assert_equal "incomplete", report.fetch("status")
    assert_includes report.fetch("dependencies").first.fetch("issues").join(" "), "is not present"
  end

  def test_missing_or_stale_native_certificate_is_incomplete
    broken = native
    broken["dependencies"].first["verification"]["certificate"]["sha256"] = "0" * 64
    report = audit(native: broken)
    assert_equal "incomplete", report.fetch("status")
    assert_includes report.fetch("dependencies").first.fetch("issues").join(" "), "stale"
    assert_equal "S2", report.fetch("dependencies").first.fetch("assurance_cap")

    missing = native
    missing["dependencies"].first["verification"]["certificate"]["path"] = "missing.log"
    report = audit(native: missing)
    assert_equal "incomplete", report.fetch("status")
    assert_includes report.fetch("dependencies").first.fetch("issues").join(" "), "missing"
  end

  def test_a_real_proved_status_without_a_recorded_tool_run_is_not_promoted_to_s4
    real = native
    real["dependencies"].first["verification"]["synthetic"] = false
    real["dependencies"].first["verification"]["execution_kind"] = "executed"
    report = audit(native: real)
    dependency = report.fetch("dependencies").first
    assert_equal "incomplete", report.fetch("status")
    assert_includes dependency.fetch("issues").join(" "), "needs a recorded tool_run"
    assert_equal "S3", dependency.fetch("assurance_cap")
  end

  # #60.R1 / #21.R3: flipping the synthetic fixture to executed and supplying
  # a self-consistent tool_run must not turn the unchanged synthetic log into
  # executed evidence. Without a signed attestation the cap stays below S4.
  def test_self_declared_executed_flags_without_signed_attestation_cannot_reach_s4
    proved = contract
    proved["dependencies"].first["contract"]["status"] = "proved"

    executed = native
    verification = executed["dependencies"].first["verification"]
    verification["version"] = "0.68.0"
    verification["synthetic"] = false
    verification["execution_kind"] = "executed"
    verification["trust"] = { "kind" => "external_tool_not_kernel_checked", "not_kernel_checked" => true }
    verification["tool_run"] = {
      "command" => ["kani", "proof.rs"],
      "exit_status" => 0,
      "tool_version" => "0.68.0",
      "language" => "rust",
      "output_sha256" => CERTIFICATE_SHA,
      "certificate_sha256" => CERTIFICATE_SHA,
      "source_sha256" => executed["dependencies"].first.dig("source", "sha256"),
      "ffi_boundary_sha256" => D.ffi_boundary_digest(executed["dependencies"].first["ffi_boundary"]),
      "trust" => { "kind" => "external_tool_not_kernel_checked", "not_kernel_checked" => true },
      "captured_at" => "2026-12-10T00:00:00Z"
    }

    report = audit(contract: proved, native: executed)
    dependency = report.fetch("dependencies").first
    assert_equal "incomplete", report.fetch("status")
    assert_equal "S3", dependency.fetch("assurance_cap")
    assert_nil dependency.dig("native_verification", "attestation")
    assert_equal false, dependency.dig("native_verification", "external_evidence_valid")
    assert_includes dependency.fetch("issues").join(" "), "needs a signed native_tool_run_attestation"
  end

  # The attestation pins raw artifact digests, so the committed bytes must be
  # stable across Windows and Linux checkouts.
  def test_native_evidence_artifacts_use_lf_line_endings
    Dir[File.join(ROOT, "test/fixtures/contracts/native_evidence/*")].select { File.file?(_1) }.each do |path|
      refute_includes File.binread(path), "\r\n", "#{path} must use LF line endings"
    end
  end

  NATIVE_EVIDENCE = File.join(ROOT, "test/fixtures/contracts/native_evidence")
  NATIVE_EVIDENCE_CONTRACT = File.join(NATIVE_EVIDENCE, "native_evidence_contract.json")
  NATIVE_EVIDENCE_VERIFICATION = File.join(NATIVE_EVIDENCE, "native_evidence_verification.json")
  NATIVE_EVIDENCE_FAILED_CONTRACT = File.join(NATIVE_EVIDENCE, "native_evidence_contract_failed.json")
  NATIVE_EVIDENCE_FAILED_VERIFICATION = File.join(NATIVE_EVIDENCE, "native_evidence_verification_failed.json")

  def evidence_contract = JSON.parse(File.read(NATIVE_EVIDENCE_CONTRACT))

  def evidence_native = JSON.parse(File.read(NATIVE_EVIDENCE_VERIFICATION))

  def evidence_audit(contract: evidence_contract, native: evidence_native, trust_store: nil)
    D.audit(contract:, lockfile: MULTI_LOCK, native_registry: native, root: ROOT, trust_store:)
  end

  def with_repo_temp_file(name, content)
    directory = Dir.mktmpdir("native-evidence-test-", ROOT)
    path = File.join(directory, name)
    File.binwrite(path, content)
    yield path
  ensure
    FileUtils.remove_entry(directory) if directory && Dir.exist?(directory)
  end

  def trust_store_document
    JSON.parse(File.read(File.join(ROOT, "rails_formal/native_evidence_trust.json")))
  end

  def evidence_entry(native, id) = native.fetch("dependencies").find { _1.fetch("id") == id }

  def test_duplicate_contract_or_native_ids_cannot_shadow_missing_evidence
    [:contract, :native].each do |kind|
      [:push, :unshift].each do |order|
        registry = kind == :contract ? evidence_contract : evidence_native
        rows = registry.fetch("dependencies")
        rows.public_send(order, { "id" => rows.first.fetch("id") })
        error = assert_raises(D::InvalidRegistry) { evidence_audit(**{ kind => registry }) }
        assert_includes error.message, "duplicate #{kind} dependency id"
      end
    end
    registry = evidence_native
    registry.fetch("dependencies") << { "id" => "dep:unbound" }
    assert_raises(D::InvalidRegistry) { evidence_audit(native: registry) }
  end

  def test_multiple_locked_builds_never_select_the_last_proof_by_name
    original = "    CDigest (2.0.1)"
    variant = "    CDigest (2.0.1-x86_64-linux)"
    [[original, variant], [variant, original]].each do |rows|
      with_repo_temp_file("Gemfile.lock", File.read(MULTI_LOCK).sub(original, rows.join("\n"))) do |path|
        assert_raises(D::InvalidRegistry) { D.parse_lockfile(path) }
        report = D.audit(contract: evidence_contract, native_registry: evidence_native, lockfile: path, root: ROOT)
        assert_equal "incomplete", report.fetch("status")
        assert_equal ["CDigest"], report.dig("lockfile", "ambiguous_registered_gems")
        assert_nil report.dig("lockfile", "gems", "CDigest")
        item = evidence_entry(report, "dep:c_digest")
        assert_includes item.fetch("issues").join(" "), "ambiguous lockfile builds"
        refute_equal "S4", item.fetch("assurance_cap")
      end
    end
  end

  def test_revalidation_cannot_leave_stale_dependencies_at_s4
    changed = evidence_contract
    changed.fetch("revalidation")["expected_lockfile_sha256"] = "0" * 64
    report = evidence_audit(contract: changed)
    assert_equal "version_changed", report.dig("revalidation", "status")
    %w[dep:c_digest dep:native_auth_allowed].each do |id|
      item = evidence_entry(report, id)
      assert_equal "incomplete", item.fetch("status")
      assert_equal "S3", item.fetch("assurance_cap")
      assert_includes item.fetch("issues").join(" "), "registry revalidation required"
    end
  end

  def test_native_pins_are_reproducible_and_cannot_be_shadowed
    registry = evidence_native
    digest = evidence_audit.dig("binding", "binding_sha256")
    registry["revalidation"] = { "expected_binding_sha256" => digest }
    assert_equal "pinned", evidence_audit(native: registry).dig("binding", "status")
    changed = evidence_contract
    changed.fetch("revalidation")["expected_binding_sha256"] = "0" * 64
    assert_raises(D::InvalidRegistry) { evidence_audit(contract: changed, native: registry) }
    registry["revalidation"] = { "expected_versions" => { "CDigest" => "9.9.9" } }
    assert_raises(D::InvalidRegistry) { evidence_audit(native: registry) }
    registry["revalidation"] = { "expected_versions" => { "MissingGem" => "3" } }
    assert_equal "version_changed", evidence_audit(native: registry).dig("revalidation", "status")
    registry["revalidation"] = { "expected_versions" => { "MissingGem" => nil } }
    assert_equal "version_changed", evidence_audit(native: registry).dig("revalidation", "status")
    changed.fetch("revalidation")["expected_lockfile_sha256"] = "a" * 64
    registry["revalidation"] = { "expected_lockfile_sha256" => "b" * 64 }
    assert_raises(D::InvalidRegistry) { evidence_audit(contract: changed, native: registry) }
  end

  def test_real_cbmc_and_kani_tool_runs_are_consumed_as_external_s4_evidence
    report = evidence_audit
    assert_equal "registered", report.fetch("status"), report.fetch("dependencies").flat_map { _1.fetch("issues") }.join("\n")

    c_dependency = report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }
    assert_equal "cbmc", c_dependency.dig("native_verification", "tool")
    assert_equal true, c_dependency.dig("native_verification", "real_execution")
    assert_equal false, c_dependency.dig("native_verification", "synthetic")
    assert_equal "valid", c_dependency.dig("native_verification", "tool_run", "status")
    assert_equal 0, c_dependency.dig("native_verification", "tool_run", "exit_status")
    assert_equal "6.11.0", c_dependency.dig("native_verification", "tool_run", "tool_version")
    assert_equal "c", c_dependency.dig("native_verification", "tool_run", "language")
    assert_equal "external_tool_not_kernel_checked", c_dependency.dig("native_verification", "tool_run", "trust", "kind")
    assert_equal "test/fixtures/contracts/native_evidence/c_digest_cbmc_proof.txt",
                 c_dependency.dig("native_verification", "tool_run", "output_path")
    assert_equal Digest::SHA256.file(File.join(ROOT, "test/fixtures/contracts/native_evidence/c_digest_cbmc_proof.txt")).hexdigest,
                 c_dependency.dig("native_verification", "tool_run", "output_sha256")
    assert_equal c_dependency.dig("native_verification", "ffi_boundary_sha256"),
                 c_dependency.dig("native_verification", "tool_run", "ffi_boundary_sha256")
    assert_equal "verified", c_dependency.dig("native_verification", "attestation", "signature_status")
    assert_equal "neutral-native-evidence-2026-12", c_dependency.dig("native_verification", "attestation", "key_id")
    assert_equal "valid", c_dependency.dig("native_verification", "certificate_binding", "status")
    assert_equal "valid", c_dependency.dig("native_verification", "proof_binding", "status")
    assert_equal "valid", c_dependency.dig("native_verification", "target_binding", "status")
    assert_equal "external_tool_not_kernel_checked", c_dependency.dig("native_verification", "trust_boundary")
    assert_equal "635cdb177190df00e7715093cebc5cdbb8fb6af8", c_dependency.dig("native_verification", "attestation", "target_commit")
    assert_equal "S4", c_dependency.fetch("assurance_cap")
    assert_empty c_dependency.fetch("issues")

    rust_dependency = report.fetch("dependencies").find { _1.fetch("id") == "dep:native_auth_allowed" }
    assert_equal "kani", rust_dependency.dig("native_verification", "tool")
    assert_equal "0.68.0", rust_dependency.dig("native_verification", "tool_run", "tool_version")
    assert_equal "rust", rust_dependency.dig("native_verification", "tool_run", "language")
    assert_equal "external_tool_not_kernel_checked", rust_dependency.dig("native_verification", "tool_run", "trust", "kind")
    assert_equal "verified", rust_dependency.dig("native_verification", "attestation", "signature_status")
    assert_equal "valid", rust_dependency.dig("native_verification", "certificate_binding", "status")
    assert_equal "valid", rust_dependency.dig("native_verification", "proof_binding", "status")
    assert_equal "valid", rust_dependency.dig("native_verification", "target_binding", "status")
    assert_equal "S4", rust_dependency.fetch("assurance_cap")
    assert_empty rust_dependency.fetch("issues")
    assert_equal "pinned", report.dig("revalidation", "status")
    assert_equal "complete", report.dig("lockfile", "status")
    assert_equal "635cdb177190df00e7715093cebc5cdbb8fb6af8", report.fetch("target_commit")
    assert_equal ["neutral-native-evidence-2026-12"], report.dig("trust_store", "key_ids")
    assert_equal "unsupported", report.dig("verifier_support", "frama-c", "status")
  end

  def test_a_real_failed_cbmc_run_is_never_a_proof
    report = D.audit(
      contract: JSON.parse(File.read(NATIVE_EVIDENCE_FAILED_CONTRACT)),
      lockfile: MULTI_LOCK,
      native_registry: JSON.parse(File.read(NATIVE_EVIDENCE_FAILED_VERIFICATION)),
      root: ROOT
    )
    assert_equal "incomplete", report.fetch("status")
    dependency = report.fetch("dependencies").first
    issues = dependency.fetch("issues").join(" ")
    assert_includes issues, "exited 10"
    assert_includes issues, "reports a failed verification"
    assert_includes issues, "does not support proved"
    assert_equal "invalid", dependency.dig("native_verification", "tool_run", "status")
    assert_equal "S3", dependency.fetch("assurance_cap")
  end

  # #60.R2 / #21.R3: a detached signature over the canonical attestation is
  # required. Corrupting the signature or its pinned digest must fail closed.
  def test_attestation_signature_and_signature_digest_are_checked
    native = evidence_native
    reference = evidence_entry(native, "dep:c_digest").dig("verification", "attestation")
    original = File.binread(File.join(ROOT, reference.fetch("signature_path")))
    raw_signature = original.unpack1("m0")
    raw_signature.setbyte(0, raw_signature.getbyte(0) ^ 0xff)
    with_repo_temp_file("corrupt.sig", [raw_signature].pack("m0")) do |path|
      reference["signature_path"] = path
      reference["signature_sha256"] = Digest::SHA256.file(path).hexdigest
      report = evidence_audit(native: native)
      dependency = report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }
      assert_equal "incomplete", report.fetch("status")
      assert_equal "S3", dependency.fetch("assurance_cap")
      assert_includes dependency.fetch("issues").join(" "), "signature does not verify"
    end

    native = evidence_native
    evidence_entry(native, "dep:c_digest")["verification"]["attestation"]["signature_sha256"] = "0" * 64
    report = evidence_audit(native: native)
    dependency = report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }
    assert_includes dependency.fetch("issues").join(" "), "signature digest is stale"
    assert_equal "S3", dependency.fetch("assurance_cap")

    native = evidence_native
    evidence_entry(native, "dep:c_digest")["verification"]["attestation"].delete("signature_path")
    report = evidence_audit(native: native)
    dependency = report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }
    assert_includes dependency.fetch("issues").join(" "), "needs signature_path"
    assert_equal "S3", dependency.fetch("assurance_cap")
  end

  # #21.R3 / #60.R4: a verifier version mismatch cannot be hidden by a
  # structurally consistent tool_run.
  def test_tool_version_must_match_the_verification_and_attestation
    native = evidence_native
    evidence_entry(native, "dep:c_digest")["verification"]["version"] = "6.6.0"
    report = evidence_audit(native: native)
    dependency = report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }
    assert_includes dependency.fetch("issues").join(" "), "tool_version"
    assert_equal "S3", dependency.fetch("assurance_cap")

    native = evidence_native
    evidence_entry(native, "dep:c_digest")["verification"]["tool_run"]["tool_version"] = "6.6.0"
    report = evidence_audit(native: native)
    dependency = report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }
    assert_includes dependency.fetch("issues").join(" "), "tool_version"
    assert_equal "S3", dependency.fetch("assurance_cap")
  end

  # #60.R2: key purpose/principal/tool/language/scope/validity are part of the
  # trust decision, not decoration on the certificate.
  def test_attestation_key_scope_validity_and_identity_are_enforced
    wrong_tool = trust_store_document
    wrong_tool["keys"].first["allowed_tools"] = ["kani"]
    report = evidence_audit(trust_store: wrong_tool)
    issues = report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }.fetch("issues").join(" ")
    assert_includes issues, "is not authorized by key"
    assert_equal "S3", report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }.fetch("assurance_cap")

    expired = trust_store_document
    expired["keys"].first["not_after"] = "2020-01-01T00:00:00Z"
    report = evidence_audit(trust_store: expired)
    issues = report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }.fetch("issues").join(" ")
    assert_includes issues, "expired"

    foreign_key = trust_store_document
    foreign_key["keys"].first["public_key_pem"] = OpenSSL::PKey::RSA.new(2048).public_key.to_pem
    report = evidence_audit(trust_store: foreign_key)
    issues = report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }.fetch("issues").join(" ")
    assert_includes issues, "signature does not verify"
    assert_equal "S3", report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }.fetch("assurance_cap")
  end

  # #60.R2 / #21.R1: the attestation must bind the reviewed contract digest,
  # gem version, operation, boundary, source, harness, certificate, and output.
  def test_attestation_must_bind_contract_version_operation_and_ffi_boundary
    wrong_contract = evidence_contract
    wrong_contract["dependencies"].first["proof_obligations"].first["proposition"] = "an unrelated property"
    report = evidence_audit(contract: wrong_contract)
    issues = report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }.fetch("issues").join(" ")
    assert_includes issues, "contract_sha256"
    assert_includes issues, "proposition"

    wrong_version = evidence_native
    evidence_entry(wrong_version, "dep:c_digest")["gem_version"] = "9.9.9"
    report = evidence_audit(native: wrong_version)
    issues = report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }.fetch("issues").join(" ")
    assert_includes issues, "gem_version"
    assert_equal "S3", report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }.fetch("assurance_cap")

    wrong_platform = evidence_native
    evidence_entry(wrong_platform, "dep:c_digest")["platform"] = "aarch64-unknown-linux-gnu"
    report = evidence_audit(native: wrong_platform)
    issues = report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }.fetch("issues").join(" ")
    assert_includes issues, "platform"
    assert_equal "S3", report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }.fetch("assurance_cap")

    wrong_operation = evidence_contract
    changed = wrong_operation["dependencies"].first
    changed["operation"] = "fixture_digest_v2"
    changed["native_calls"] = ["fixture_digest_v2"]
    report = evidence_audit(contract: wrong_operation)
    issues = report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }.fetch("issues").join(" ")
    assert_includes issues, "operation"
    assert_includes issues, "contract_sha256"

    wrong_boundary = evidence_native
    evidence_entry(wrong_boundary, "dep:c_digest")["ffi_boundary"]["return_type"] = "bool"
    report = evidence_audit(native: wrong_boundary)
    issues = report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }.fetch("issues").join(" ")
    assert_includes issues, "FFI boundary digest"
    assert_includes issues, "return_type"
  end

  # #60.R2 / #21.R1: target commit is not a decorative string; it must be the
  # source snapshot that contains the attested source blobs.
  def test_target_commit_must_be_pinned_to_the_attested_source_snapshot
    wrong_target = evidence_contract
    wrong_target["target_commit"] = "0" * 40
    report = evidence_audit(contract: wrong_target)
    dependency = report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }
    assert_includes dependency.fetch("issues").join(" "), "target commit"
    assert_equal "invalid", dependency.dig("native_verification", "target_binding", "status")
    assert_equal "S3", dependency.fetch("assurance_cap")

    no_target = evidence_contract
    no_target.delete("target_commit")
    no_target_native = evidence_native
    no_target_native.delete("target_commit")
    report = evidence_audit(contract: no_target, native: no_target_native)
    dependency = report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }
    assert_includes dependency.fetch("issues").join(" "), "no target commit binding"
    assert_equal "S3", dependency.fetch("assurance_cap")

    root_commit = `git -C "#{ROOT}" rev-list --max-parents=0 HEAD`.strip
    root_target = evidence_contract
    root_target["target_commit"] = root_commit
    report = evidence_audit(contract: root_target)
    issues = report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }.fetch("issues").join(" ")
    assert_includes issues, "does not contain"
  end

  # #60.R3 / #21.R2: a contract without proof obligations is not a proved
  # contract even when a certificate and signature exist.
  def test_missing_proof_obligations_are_not_a_proved_contract
    missing = evidence_contract
    missing["dependencies"].first.delete("proof_obligations")
    report = evidence_audit(contract: missing)
    dependency = report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }
    assert_includes dependency.fetch("issues").join(" "), "no contract proof_obligations"
    assert_equal "invalid", dependency.dig("native_verification", "proof_binding", "status")
    assert_equal "S3", dependency.fetch("assurance_cap")
  end

  # #60.R3 / #21.R5: changing the certificate after signing must be detected by
  # the attestation digest, not silently accepted because hashes match locally.
  def test_certificate_mutation_is_rejected
    native = evidence_native
    entry = evidence_entry(native, "dep:c_digest")
    path = File.join(ROOT, entry.dig("verification", "certificate", "path"))
    certificate = JSON.parse(File.read(path))
    certificate["properties"].first["detail"] = "tampered after signing"
    with_repo_temp_file("tampered_certificate.json", JSON.pretty_generate(certificate)) do |tampered|
      entry["verification"]["certificate"]["path"] = tampered
      entry["verification"]["certificate"]["sha256"] = Digest::SHA256.file(tampered).hexdigest
      report = evidence_audit(native: native)
      dependency = report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }
      assert_includes dependency.fetch("issues").join(" "), "certificate digest differs"
      assert_equal "S3", dependency.fetch("assurance_cap")
    end
  end

  # #60.R4 / #21.R3: success/failure/timeout/unknown markers are read from
  # captured output, so a log containing both cannot be promoted to success.
  def test_output_scan_rejects_failure_timeout_unknown_and_mixed_logs
    scanner = RailsFormal::NativeContract
    assert_equal "success", scanner.scan_output("** 0 of 10 failed\nVERIFICATION SUCCESSFUL\n", tool: "cbmc").fetch("status")
    mixed = scanner.scan_output("VERIFICATION SUCCESSFUL\nVERIFICATION FAILED\n", tool: "cbmc")
    assert_equal "failure", mixed.fetch("status")
    assert_includes mixed.fetch("issues").join(" "), "failure evidence"
    assert_equal "failure", scanner.scan_output("VERIFICATION:- FAILED\nTimeout\n", tool: "kani").fetch("status")
    assert_equal "failure", scanner.scan_output("VERIFICATION RESULT: UNKNOWN\n", tool: "cbmc").fetch("status")
  end

  # #21.R2 / #60.R3: unchecked/timeout/unknown properties and boundary aspects
  # stay explicit and make the full contract unproved.
  def test_proof_binding_rejects_unchecked_timeout_unknown_and_proposition_drift
    obligations = evidence_contract["dependencies"].first["proof_obligations"]
    certificate = JSON.parse(File.read(File.join(NATIVE_EVIDENCE, "c_digest_cbmc_certificate.json")))
    binding = RailsFormal::NativeContract
    valid = binding.proof_binding(properties: certificate["properties"],
                                  coverage: certificate["boundary_coverage"],
                                  unchecked: certificate["unchecked"], obligations: obligations)
    assert_equal "valid", valid.fetch("status"), valid.fetch("issues").join("\n")

    timeout = JSON.parse(JSON.generate(certificate["properties"]))
    timeout.first["status"] = "timeout"
    report = binding.proof_binding(properties: timeout, coverage: certificate["boundary_coverage"],
                                   unchecked: certificate["unchecked"], obligations: obligations)
    assert_equal "invalid", report.fetch("status")
    assert_includes report.fetch("issues").join(" "), "not a successful proof"

    unchecked_coverage = JSON.parse(JSON.generate(certificate["boundary_coverage"]))
    unchecked_coverage["side_effects"] = { "status" => "unchecked", "reason" => "not checked" }
    report = binding.proof_binding(properties: certificate["properties"], coverage: unchecked_coverage,
                                   unchecked: (certificate["unchecked"] + ["side_effects"]).uniq,
                                   obligations: obligations)
    assert_equal "invalid", report.fetch("status")
    assert_includes report.fetch("issues").join(" "), "unchecked"

    drift = JSON.parse(JSON.generate(certificate["properties"]))
    drift.first["proposition"] = "an unrelated property"
    report = binding.proof_binding(properties: drift, coverage: certificate["boundary_coverage"],
                                   unchecked: certificate["unchecked"], obligations: obligations)
    assert_equal "invalid", report.fetch("status")
    assert_includes report.fetch("issues").join(" "), "proposition"
  end

  # #21.R4 / #60.R4: Frama-C is not installed on the trusted runner. It must be
  # classified unsupported rather than silently accepted as a C verifier.
  def test_unsupported_frama_c_is_explicit_and_not_registered
    native = multi_native
    native_entry(native, "dep:c_digest")["verification"]["tool"] = "frama-c"
    native_entry(native, "dep:c_digest")["verification"]["version"] = "32.0"
    native["verifier_support"] = {
      "frama-c" => { "status" => "unsupported", "reason" => "Frama-C is not installed on the trusted runner; no Frama-C certificate is claimed." }
    }
    report = multi_audit(native: native)
    dependency = report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }
    assert_equal "incomplete", report.fetch("status")
    assert_includes dependency.fetch("issues").join(" "), "classified unsupported"
    assert_equal "unsupported", report.dig("verifier_support", "frama-c", "status")
    assert_equal "S2", dependency.fetch("assurance_cap")
  end

  # #21.R2 / #60.R3: assumptions are named and axioms must be closed. An
  # unclosed axiom is not a proved contract.
  def test_assumption_and_axiom_closure_is_explicit
    certificate = JSON.parse(File.read(File.join(NATIVE_EVIDENCE, "c_digest_cbmc_certificate.json")))
    closure = RailsFormal::NativeContract.assumption_closure(
      assumptions: certificate["assumptions"], axioms: certificate["axioms"]
    )
    assert_equal "closed", closure.fetch("status"), closure.fetch("issues").join("\n")
    assert_includes closure.fetch("assumption_ids"), "external_verifier_soundness"

    open_axiom = RailsFormal::NativeContract.assumption_closure(
      assumptions: certificate["assumptions"], axioms: [{ "id" => "trust_the_solver" }]
    )
    assert_equal "open", open_axiom.fetch("status")
    assert_includes open_axiom.fetch("issues").join(" "), "unclosed"

    no_assumptions = RailsFormal::NativeContract.assumption_closure(assumptions: [], axioms: [])
    assert_equal "open", no_assumptions.fetch("status")
    assert_includes no_assumptions.fetch("issues").join(" "), "nonempty assumptions"

    native = evidence_native
    evidence_entry(native, "dep:c_digest")["verification"]["trust"]["assumption_id"] = "missing_assumption"
    report = evidence_audit(native: native)
    dependency = report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }
    assert_includes dependency.fetch("issues").join(" "), "assumption_id"
    assert_equal "S3", dependency.fetch("assurance_cap")
  end

  # #21.R4: Verus was located and executed for a neutral smoke proof. It is
  # recorded as available but not bound as Gem evidence; a Verus claim cannot
  # borrow the Kani attestation or skip the signed-attestation gate.
  def test_verus_smoke_proof_is_real_but_not_bound_as_s4_evidence
    positive = JSON.parse(File.read(File.join(NATIVE_EVIDENCE, "verus_allowed_spec_output.json")))
    assert_equal true, positive.dig("verification-results", "success")
    assert_equal 0, positive.dig("verification-results", "errors")
    assert_equal "0.2026.12.06.d8ac11a", positive.dig("verus", "version")

    negative = JSON.parse(File.read(File.join(NATIVE_EVIDENCE, "verus_allowed_failed_spec_output.json")))
    assert_equal false, negative.dig("verification-results", "success")
    assert_equal 1, negative.dig("verification-results", "errors")

    report = evidence_audit
    assert_equal "available_not_used", report.dig("verifier_support", "verus", "status")

    native = evidence_native
    entry = evidence_entry(native, "dep:native_auth_allowed")
    entry["verification"]["tool"] = "verus"
    entry["verification"]["version"] = "0.2026.12.06.d8ac11a"
    entry["verification"].delete("attestation")
    report = evidence_audit(native: native)
    dependency = report.fetch("dependencies").find { _1.fetch("id") == "dep:native_auth_allowed" }
    assert_equal "S3", dependency.fetch("assurance_cap")
    assert_includes dependency.fetch("issues").join(" "), "needs a signed native_tool_run_attestation"
  end

  # #60.R4 / #21.R3: one signed attestation cannot prove two dependencies.
  def test_reusing_one_attestation_for_two_dependencies_is_rejected
    native = evidence_native
    duplicate = JSON.parse(JSON.generate(evidence_entry(native, "dep:c_digest")))
    duplicate["id"] = "dep:c_digest_copy"
    native["dependencies"] << duplicate
    contract = evidence_contract
    copied = JSON.parse(JSON.generate(contract["dependencies"].find { _1.fetch("id") == "dep:c_digest" }))
    copied["id"] = "dep:c_digest_copy"
    contract["dependencies"] << copied
    report = evidence_audit(contract: contract, native: native)
    assert_equal "incomplete", report.fetch("status")
    %w[dep:c_digest dep:c_digest_copy].each do |id|
      dependency = report.fetch("dependencies").find { _1.fetch("id") == id }
      assert_includes dependency.fetch("issues").join(" "), "reused by another dependency"
      assert_equal "S3", dependency.fetch("assurance_cap")
    end
  end

  # #21.R2: external verifier trust is never Lean kernel checked, and an
  # unpinned key cannot authorize evidence.
  def test_executed_evidence_cannot_claim_kernel_checked_and_needs_pinned_key
    native = evidence_native
    evidence_entry(native, "dep:c_digest")["verification"]["trust"] = { "kind" => "kernel_checked" }
    report = evidence_audit(native: native)
    dependency = report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }
    assert_includes dependency.fetch("issues").join(" "), "cannot claim kernel_checked"
    assert_equal "S3", dependency.fetch("assurance_cap")

    native = evidence_native
    evidence_entry(native, "dep:c_digest")["verification"]["attestation"]["key_id"] = "unknown-key"
    report = evidence_audit(native: native)
    dependency = report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }
    assert_includes dependency.fetch("issues").join(" "), "is not pinned in the trust store"
  end

  # #60.R4 / #21.R3: a dependency update cannot keep an old signed proof.
  def test_dependency_update_invalidates_the_signed_attestation
    Dir.mktmpdir do |directory|
      lockfile = File.join(directory, "Gemfile.lock")
      File.write(lockfile, File.read(MULTI_LOCK).sub("CDigest (2.0.1)", "CDigest (2.0.2)"))
      report = D.audit(contract: evidence_contract, lockfile: lockfile, native_registry: evidence_native, root: ROOT)
      dependency = report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }
      issues = dependency.fetch("issues").join(" ")
      assert_includes issues, "differs from the contract version"
      assert_includes issues, "gem_version"
      assert_equal "S3", dependency.fetch("assurance_cap")
    end
  end

  def test_tool_run_tool_and_language_must_match_the_contract
    borrowed = evidence_native
    entry = evidence_entry(borrowed, "dep:c_digest")
    entry["verification"]["tool"] = "kani"
    entry["verification"]["version"] = "0.68.0"
    entry["verification"]["tool_run"]["tool_version"] = "0.68.0"
    report = evidence_audit(native: borrowed)
    assert_equal "incomplete", report.fetch("status")
    issues = report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }.fetch("issues").join(" ")
    assert_includes issues, "not a declared verifier for c"
    assert_includes issues, "does not match tool"

    wrong_language = evidence_native
    evidence_entry(wrong_language, "dep:c_digest")["verification"]["tool_run"]["language"] = "rust"
    report = evidence_audit(native: wrong_language)
    assert_equal "incomplete", report.fetch("status")
    issues = report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }.fetch("issues").join(" ")
    assert_includes issues, "does not match dependency language"
  end

  def test_tool_run_output_certificate_source_and_boundary_digests_are_bound
    stale_certificate = evidence_native
    evidence_entry(stale_certificate, "dep:c_digest")["verification"]["certificate"]["sha256"] = "0" * 64
    report = evidence_audit(native: stale_certificate)
    assert_includes report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }.fetch("issues").join(" "),
                    "certificate digest is stale"

    stale_certificate_echo = evidence_native
    evidence_entry(stale_certificate_echo, "dep:c_digest")["verification"]["tool_run"]["certificate_sha256"] = "0" * 64
    report = evidence_audit(native: stale_certificate_echo)
    assert_includes report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }.fetch("issues").join(" "),
                    "certificate digest differs from the certificate digest"

    stale_output = evidence_native
    evidence_entry(stale_output, "dep:c_digest")["verification"]["tool_run"]["output_sha256"] = "0" * 64
    report = evidence_audit(native: stale_output)
    assert_includes report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }.fetch("issues").join(" "),
                    "output digest is stale"

    compact_mismatch = evidence_native
    compact_run = evidence_entry(compact_mismatch, "dep:c_digest")["verification"]["tool_run"]
    compact_run.delete("output_path")
    compact_run["output_sha256"] = "0" * 64
    report = evidence_audit(native: compact_mismatch)
    assert_includes report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }.fetch("issues").join(" "),
                    "output digest differs from the certificate digest"

    stale_source = evidence_native
    evidence_entry(stale_source, "dep:c_digest")["verification"]["tool_run"]["source_sha256"] = "0" * 64
    report = evidence_audit(native: stale_source)
    assert_includes report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }.fetch("issues").join(" "),
                    "source digest differs"

    stale_boundary = evidence_native
    evidence_entry(stale_boundary, "dep:c_digest")["verification"]["tool_run"]["ffi_boundary_sha256"] = "0" * 64
    report = evidence_audit(native: stale_boundary)
    assert_includes report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }.fetch("issues").join(" "),
                    "FFI boundary digest differs"
  end

  def test_structured_tool_run_certificate_fields_must_match_the_record
    Dir.mktmpdir do |directory|
      certificate = JSON.parse(File.read(File.join(NATIVE_EVIDENCE, "c_digest_cbmc_certificate.json")))
      certificate["tool"] = "kani"
      path = File.join(directory, "c_digest_cbmc_certificate.json")
      File.write(path, JSON.generate(certificate))
      digest = Digest::SHA256.file(path).hexdigest

      native = evidence_native
      entry = evidence_entry(native, "dep:c_digest")
      entry["verification"]["certificate"]["path"] = path
      entry["verification"]["certificate"]["sha256"] = digest
      entry["verification"]["tool_run"]["certificate_sha256"] = digest
      report = evidence_audit(native: native)
      dependency = report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }
      assert_equal "incomplete", report.fetch("status")
      assert_includes dependency.fetch("issues").join(" "), "certificate tool"
      assert_equal "inconsistent", dependency.dig("native_verification", "tool_run", "certificate", "status")
    end
  end

  def test_missing_tool_run_or_non_external_trust_is_not_promoted_to_s4
    missing = evidence_native
    evidence_entry(missing, "dep:c_digest")["verification"].delete("tool_run")
    report = evidence_audit(native: missing)
    dependency = report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }
    assert_includes dependency.fetch("issues").join(" "), "needs a recorded tool_run"
    assert_equal "S3", dependency.fetch("assurance_cap")

    fixture_trust = evidence_native
    evidence_entry(fixture_trust, "dep:c_digest")["verification"]["tool_run"]["trust"] = { "kind" => "fixture_only" }
    report = evidence_audit(native: fixture_trust)
    dependency = report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }
    assert_includes dependency.fetch("issues").join(" "), "must record external_tool_not_kernel_checked"
    assert_equal "S3", dependency.fetch("assurance_cap")

    missing_version = evidence_native
    evidence_entry(missing_version, "dep:native_auth_allowed")["verification"]["tool_run"].delete("tool_version")
    report = evidence_audit(native: missing_version)
    assert_includes report.fetch("dependencies").find { _1.fetch("id") == "dep:native_auth_allowed" }.fetch("issues").join(" "),
                    "needs a tool_version"
  end

  def test_native_entry_must_match_contract_version_and_artifacts
    missing_version = native
    missing_version["dependencies"].first.delete("gem_version")
    report = audit(native: missing_version)
    assert_equal "incomplete", report.fetch("status")
    assert_includes report.fetch("dependencies").first.fetch("issues").join(" "), "gem_version"

    stale_source = native
    stale_source["dependencies"].first["source"]["sha256"] = "0" * 64
    report = audit(native: stale_source)
    assert_equal "incomplete", report.fetch("status")
    assert_includes report.fetch("dependencies").first.fetch("issues").join(" "), "source digest is stale"

    version_mismatch = native
    version_mismatch["dependencies"].first["gem_version"] = "9.9.9"
    report = audit(native: version_mismatch)
    assert_equal "incomplete", report.fetch("status")
    assert_includes report.fetch("dependencies").first.fetch("issues").join(" "), "does not match lockfile"
  end

  def test_unreviewed_gems_in_the_extra_lockfile_fail_closed
    report = audit(lockfile: EXTRA_LOCKFILE)
    assert_equal "incomplete", report.fetch("status")
    assert_equal "incomplete", report.dig("lockfile", "status")
    assert_equal ["mystery"], report.dig("lockfile", "unregistered_gems")
    assert_equal "registered", report.fetch("dependencies").first.fetch("status")
  end

  def test_effectful_or_unregistered_native_dependency_fails_closed
    effectful = contract
    effectful["dependencies"].first["effect_frame"] = "may_mutate_state"
    effectful["dependencies"].first["contract"]["status"] = "proved"
    report = audit(contract: effectful)
    assert_equal "incomplete", report.fetch("status")
    assert_includes report.fetch("dependencies").first.fetch("issues").join(" "), "proved return-only"
    assert_equal "S2", report.fetch("dependencies").first.fetch("assurance_cap")

    report = audit(native: nil)
    assert_equal "incomplete", report.fetch("status")
    assert_includes report.fetch("dependencies").first.fetch("issues").join(" "), "no native verification"
  end

  def test_revalidation_binding_pins_or_reports_stale
    base = audit
    digest = base.dig("binding", "binding_sha256")

    pinned = contract
    pinned["revalidation"] = { "expected_binding_sha256" => digest }
    assert_equal "pinned", audit(contract: pinned).dig("binding", "status")

    stale = contract
    stale["revalidation"] = { "expected_binding_sha256" => "0" * 64 }
    assert_equal "stale", audit(contract: stale).dig("binding", "status")
  end

  def test_lockfile_parser_keeps_versions_sources_and_edges
    assert_equal({ "NativeAuth" => "1.2.3", "rack" => "2.2.8" }, D.parse_lockfile(LOCKFILE))
    entries = D.parse_lockfile_entries(LOCKFILE)
    native_entry = entries.find { |entry| entry.fetch("gem") == "NativeAuth" }
    assert_equal "1.2.3", native_entry.fetch("version")
    assert_equal "GEM:https://rubygems.org/", native_entry.fetch("source")
    assert_equal [{ "gem" => "rack", "requirement" => ">= 2.0", "pinned_to_source" => false }],
                 native_entry.fetch("dependencies")
  end

  MULTI_CONTRACT = File.join(ROOT, "test/fixtures/contracts/multi_gem_contract.json")
  MULTI_LOCK = File.join(ROOT, "test/fixtures/contracts/multi_gem.lock")
  MULTI_NATIVE = File.join(ROOT, "test/fixtures/contracts/multi_gem_verification.json")

  def multi_contract = JSON.parse(File.read(MULTI_CONTRACT))

  def multi_native = JSON.parse(File.read(MULTI_NATIVE))

  def multi_audit(contract: multi_contract, native: multi_native)
    D.audit(contract:, lockfile: MULTI_LOCK, native_registry: native, root: ROOT)
  end

  def native_entry(native, id) = native.fetch("dependencies").find { _1.fetch("id") == id }

  def dependency_entry(contract, id) = contract.fetch("dependencies").find { _1.fetch("id") == id }

  def test_mixed_language_contracts_are_registered_and_revalidated_against_pinned_versions
    report = multi_audit
    assert_equal "registered", report.fetch("status")
    assert_equal %w[dep:c_digest dep:native_auth_allowed dep:policy_guard], report.fetch("dependencies").map { _1.fetch("id") }.sort
    c_dependency = report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }
    assert_equal "cbmc", c_dependency.dig("native_verification", "tool")
    assert_equal "int", c_dependency.dig("native_verification", "ffi_boundary", "return_type")
    assert_equal "S2", c_dependency.fetch("assurance_cap")
    ruby_dependency = report.fetch("dependencies").find { _1.fetch("id") == "dep:policy_guard" }
    assert_equal "valid", ruby_dependency.dig("contract_evidence", "status")
    assert_equal %w[policy-guard-check], ruby_dependency.dig("contract_evidence", "tests").map { _1.fetch("id") }
    assert_equal "pinned", report.dig("revalidation", "status")
    assert_empty report.dig("revalidation", "changed_versions")
    assert_equal "complete", report.dig("lockfile", "status")
  end

  def test_a_c_gem_cannot_borrow_a_rust_verifier_and_vice_versa
    borrowed = multi_native
    native_entry(borrowed, "dep:c_digest")["verification"]["tool"] = "kani"
    report = multi_audit(native: borrowed)
    assert_equal "incomplete", report.fetch("status")
    assert_includes report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }.fetch("issues").join(" "),
                    "not a declared verifier for c"

    borrowed = multi_native
    native_entry(borrowed, "dep:native_auth_allowed")["verification"]["tool"] = "cbmc"
    report = multi_audit(native: borrowed)
    assert_equal "incomplete", report.fetch("status")
    assert_includes report.fetch("dependencies").find { _1.fetch("id") == "dep:native_auth_allowed" }.fetch("issues").join(" "),
                    "not a declared verifier for rust"
  end

  def test_ffi_boundary_digest_is_canonical_across_object_key_order
    boundary = {
      "argument_types" => [{ "name" => "bytes", "type" => "uint8_t*" }],
      "return_type" => "int", "error_channel" => "none", "memory_ownership" => "caller",
      "side_effects" => [], "callbacks" => [], "symbols" => ["fixture_digest"],
      "thread_safety" => "reentrant"
    }
    reordered = boundary.to_a.reverse.to_h
    assert_equal D.ffi_boundary_digest(boundary), D.ffi_boundary_digest(reordered)
    refute_equal D.ffi_boundary_digest(boundary), D.ffi_boundary_digest(boundary.merge("thread_safety" => "not-reentrant"))
  end

  def test_ffi_boundary_must_declare_types_errors_ownership_and_cover_calls
    missing = multi_native
    native_entry(missing, "dep:c_digest").delete("ffi_boundary")
    report = multi_audit(native: missing)
    assert_equal "incomplete", report.fetch("status")
    assert_includes report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }.fetch("issues").join(" "),
                    "FFI boundary declaration is required"

    mismatch = multi_native
    native_entry(mismatch, "dep:c_digest")["ffi_boundary"]["return_type"] = "bool"
    report = multi_audit(native: mismatch)
    assert_includes report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }.fetch("issues").join(" "),
                    "does not match return_domain"

    uncovered = multi_native
    native_entry(uncovered, "dep:c_digest")["ffi_boundary"]["symbols"] = ["another_symbol"]
    report = multi_audit(native: uncovered)
    assert_includes report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }.fetch("issues").join(" "),
                    "FFI boundary symbols do not cover native calls"

    bad_ownership = multi_native
    native_entry(bad_ownership, "dep:c_digest")["ffi_boundary"]["memory_ownership"] = "wizard"
    report = multi_audit(native: bad_ownership)
    assert_includes report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }.fetch("issues").join(" "),
                    "memory_ownership"
  end

  def test_effect_frames_must_match_the_declared_normal_exception_effect_nondeterminism_and_callback_contract
    pure_with_effects = multi_contract
    dependency_entry(pure_with_effects, "dep:c_digest")["effect_contract"]["side_effects"] = [{ "target" => "global", "mutation" => "write" }]
    report = multi_audit(contract: pure_with_effects)
    assert_equal "incomplete", report.fetch("status")
    assert_includes report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }.fetch("issues").join(" "),
                    "pure_return_only cannot declare side effects"

    raise_without_exception = multi_contract
    dependency_entry(raise_without_exception, "dep:policy_guard")["effect_contract"]["exceptions"] = []
    report = multi_audit(contract: raise_without_exception)
    assert_includes report.fetch("dependencies").find { _1.fetch("id") == "dep:policy_guard" }.fetch("issues").join(" "),
                    "may_raise needs at least one declared exception"

    mutate_without_effect = multi_contract
    dependency_entry(mutate_without_effect, "dep:policy_guard")["effect_frame"] = "may_mutate_state"
    report = multi_audit(contract: mutate_without_effect)
    assert_includes report.fetch("dependencies").find { _1.fetch("id") == "dep:policy_guard" }.fetch("issues").join(" "),
                    "may_mutate_state needs a declared side effect or callback"

    undeclared_nondeterminism = multi_contract
    dependency_entry(undeclared_nondeterminism, "dep:policy_guard")["effect_contract"]["nondeterminism"] = { "present" => true, "sources" => [] }
    report = multi_audit(contract: undeclared_nondeterminism)
    assert_includes report.fetch("dependencies").find { _1.fetch("id") == "dep:policy_guard" }.fetch("issues").join(" "),
                    "nondeterministic effects need a declared source"
  end

  def test_contract_tests_must_exist_pass_and_stay_byte_identical
    failed = multi_contract
    dependency_entry(failed, "dep:policy_guard")["contract"]["contract_tests"].first["status"] = "failed"
    report = multi_audit(contract: failed)
    assert_equal "incomplete", report.fetch("status")
    assert_includes report.fetch("dependencies").find { _1.fetch("id") == "dep:policy_guard" }.fetch("issues").join(" "),
                    "did not pass"

    stale = multi_contract
    dependency_entry(stale, "dep:policy_guard")["contract"]["contract_tests"].first["sha256"] = "0" * 64
    report = multi_audit(contract: stale)
    assert_includes report.fetch("dependencies").find { _1.fetch("id") == "dep:policy_guard" }.fetch("issues").join(" "),
                    "digest is stale"

    missing = multi_contract
    dependency_entry(missing, "dep:policy_guard")["contract"]["contract_tests"] = []
    dependency_entry(missing, "dep:policy_guard")["contract"]["evidence_refs"] = []
    report = multi_audit(contract: missing)
    assert_includes report.fetch("dependencies").find { _1.fetch("id") == "dep:policy_guard" }.fetch("issues").join(" "),
                    "needs evidence_refs or contract_tests"
  end

  def test_a_dependency_update_is_stale_and_blocks_registration_until_revalidated
    updated = multi_contract
    updated["revalidation"]["expected_versions"]["CDigest"] = "1.9.9"
    report = multi_audit(contract: updated)
    assert_equal "incomplete", report.fetch("status")
    assert_equal "version_changed", report.dig("revalidation", "status")
    assert_equal ["CDigest: expected 1.9.9, lockfile \"2.0.1\""], report.dig("revalidation", "changed_versions")
    refute_empty report.dig("revalidation", "required_actions")
  end

  def test_a_failed_verifier_result_or_kernel_trust_with_synthetic_evidence_is_not_a_proof
    failed = multi_native
    native_entry(failed, "dep:c_digest")["verification"]["result"] = "FAILED: counterexample"
    report = multi_audit(native: failed)
    assert_equal "incomplete", report.fetch("status")
    assert_includes report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }.fetch("issues").join(" "),
                    "does not support proved"

    kernel = multi_native
    native_entry(kernel, "dep:c_digest")["verification"]["trust"] = { "kind" => "kernel_checked" }
    report = multi_audit(native: kernel)
    assert_includes report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }.fetch("issues").join(" "),
                    "kernel_checked trust requires executed"
    assert_equal "S2", report.fetch("dependencies").find { _1.fetch("id") == "dep:c_digest" }.fetch("assurance_cap")
  end

  def test_unknown_language_or_effects_cannot_be_reported_as_tested_or_proved
    unknown = multi_contract
    dependency = dependency_entry(unknown, "dep:policy_guard")
    dependency["language"] = "unknown"
    dependency["effect_frame"] = "unknown_effects"
    dependency["contract"]["status"] = "proved"
    report = multi_audit(contract: unknown)
    assert_equal "incomplete", report.fetch("status")
    assert_includes report.fetch("dependencies").find { _1.fetch("id") == "dep:policy_guard" }.fetch("issues").join(" "),
                    "must stay assumed or unsupported"
  end

  def test_a_failed_c_or_rust_verifier_certificate_is_never_a_proof
    {
      "dep:c_digest" => ["test/fixtures/contracts/c_digest_cbmc_failed.txt", "b8add2f3d432fd48dbf803e556576828a1538df5681c32b56d6622059a6fe02e"],
      "dep:native_auth_allowed" => ["test/fixtures/contracts/native_auth_kani_failed.txt", "7b49ac1887dcad88b3bbe814b6ed8166d298e5169d10ff6f2cc2ff2cb0a776c1"]
    }.each do |id, (path, digest)|
      native = multi_native
      verification = native_entry(native, id)["verification"]
      verification["certificate"] = { "kind" => "external_verifier_log", "path" => path, "sha256" => digest }
      report = multi_audit(native:)
      assert_equal "incomplete", report.fetch("status")
      assert_includes report.fetch("dependencies").find { _1.fetch("id") == id }.fetch("issues").join(" "),
                      "reports a failed verification"
    end
  end

  def external_api(overrides = {})
    {
      "id" => "api:atlas_check", "name" => "AtlasAPI", "version" => "2026-12-01",
      "endpoint" => "https://api.example.invalid/v1/check", "language" => "unknown",
      "return_domain" => "bool", "effect_frame" => "may_raise",
      "effect_contract" => {
        "normal" => { "description" => "returns an authorization decision", "return" => "bool" },
        "exceptions" => [{ "class" => "Timeout", "condition" => "remote timeout", "state_effect" => "none" }],
        "side_effects" => [], "nondeterminism" => { "present" => false, "sources" => [] },
        "callbacks" => [], "thread_safety" => "stateless"
      },
      "contract" => { "status" => "tested", "evidence_refs" => ["contract_test:atlas"] }
    }.merge(overrides)
  end

  def test_external_api_contracts_are_audited_separately_from_the_lockfile
    contract = multi_contract
    contract["external_apis"] = [external_api]
    contract["revalidation"]["expected_versions"]["AtlasAPI"] = "2026-12-01"
    report = multi_audit(contract:)
    assert_equal "registered", report.fetch("status")
    assert_equal "complete", report.dig("external_apis", "status")
    api = report.fetch("external_apis").fetch("apis").first
    assert_equal "https://api.example.invalid/v1/check", api.fetch("endpoint")
    assert_equal "may_raise", api.fetch("effect_frame")
    assert_equal "pinned", report.dig("revalidation", "status")
    assert_equal "2026-12-01", report.dig("revalidation", "current_versions", "AtlasAPI")
  end

  def test_external_api_requires_its_own_pin_and_cannot_shadow_another_version
    contract = multi_contract
    contract["external_apis"] = [external_api]
    report = multi_audit(contract:)
    assert_equal "incomplete", report.fetch("status")
    assert_equal "version_changed", report.dig("revalidation", "status")
    pins = contract.fetch("revalidation").fetch("expected_versions")
    gem, version = pins.first
    contract["external_apis"] = [external_api("name" => gem, "version" => version)]
    assert_raises(RailsFormal::DependencyRegistry::InvalidRegistry) { multi_audit(contract:) }
    pins["AtlasAPI"] = "2026-12-01"
    contract["external_apis"] = [external_api("id" => "api:another", "version" => "old"), external_api]
    assert_raises(RailsFormal::DependencyRegistry::InvalidRegistry) { multi_audit(contract:) }
    contract["external_apis"] = [external_api, external_api]
    assert_raises(RailsFormal::DependencyRegistry::InvalidRegistry) { multi_audit(contract:) }
    contract["external_apis"].last.merge!("id" => "api:another", "endpoint" => "https://api.example.invalid/v1/other")
    assert_equal "registered", multi_audit(contract:).fetch("status")
    contract.delete("revalidation")
    assert_equal "incomplete", multi_audit(contract:).fetch("status")
  end

  def test_unknown_external_api_effects_or_unpinned_versions_fail_closed
    unknown = multi_contract
    unknown["external_apis"] = [external_api("effect_frame" => "unknown_effects", "contract" => { "status" => "proved", "evidence_refs" => ["x"] })]
    report = multi_audit(contract: unknown)
    assert_equal "incomplete", report.fetch("status")
    assert_includes report.fetch("external_apis").fetch("apis").first.fetch("issues").join(" "),
                    "unknown external API effects"

    stale = multi_contract
    stale["external_apis"] = [external_api]
    stale["revalidation"]["expected_versions"]["AtlasAPI"] = "2025-01-01"
    report = multi_audit(contract: stale)
    assert_equal "version_changed", report.dig("revalidation", "status")
    assert_equal "incomplete", report.fetch("status")
  end
end
