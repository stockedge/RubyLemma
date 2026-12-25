# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/gap_191_native_identity"

# Issue #191 appended GAP.191 acceptance conditions:
# real C/Rust native extension gem metadata, loaded binary path/SHA-256/ABI
# identity against a build/locked expectation, rejection of replacement,
# tampering, ABI mismatch and unregistered native binaries, explicit external
# TCB boundary, CLI behavior, and honest not_run evidence inspection.
class Gap191NativeIdentityTest < Minitest::Test
  V = RailsFormal::Gap191NativeIdentity
  ROOT = File.expand_path("..", __dir__)
  CLI = File.join(ROOT, "tools", "gap_191_native_identity.rb")
  CANDIDATE_FEATURES = %w[digest/sha2 json/ext/parser psych prism].freeze

  def self.available_features
    @available_features ||= begin
      probe = V.probe_process(features: CANDIDATE_FEATURES, root: ROOT, timeout: 60)
      failed = Array(probe["feature_errors"]).map { |entry| entry["feature"].to_s }
      loaded_entries = probe.fetch("loaded_native_extensions")
      logical_names = loaded_entries.flat_map { |entry| Array(entry["logical_names"]).map(&:to_s) }
      selected = CANDIDATE_FEATURES.select do |feature|
        next false if failed.include?(feature)

        names_match = logical_names.include?(feature)
        basename_match = loaded_entries.any? do |entry|
          entry["basename"].to_s.include?(feature.split("/").last)
        end
        names_match || basename_match
      end
      if selected.empty?
        selected = CANDIDATE_FEATURES.reject { |feature| failed.include?(feature) }
      end
      selected
    end
  end

  def available_features
    self.class.available_features
  end

  def cli(*args)
    Open3.capture3(RbConfig.ruby, CLI, *args, chdir: ROOT)
  end

  def clone_json(value)
    JSON.parse(JSON.generate(value))
  end

  def feature_cli_args(features)
    features.flat_map { |feature| ["--feature", feature] }
  end

  # ---- GAP.191.1 real process observation -------------------------------

  def test_real_ruby_process_probe_captures_loaded_native_paths_digests_abi_and_gem_metadata
    features = available_features
    refute_empty features, "no candidate native feature was loadable"

    observation = V.probe_process(features: features, root: ROOT, timeout: 60)
    assert_equal V::OBSERVATION_KIND, observation.fetch("kind")
    assert_equal 191, observation.fetch("issue_id")
    assert_equal 1, observation.fetch("schema_version")
    assert_equal "observed", observation.fetch("status"), observation.fetch("feature_errors").inspect
    assert_empty observation.fetch("feature_errors")
    assert_equal features.sort, observation.fetch("requested_features").sort

    abi = observation.fetch("abi")
    V::REQUIRED_ABI_KEYS.each do |key|
      refute_empty abi.fetch(key).to_s, "runtime abi #{key} must be observed"
    end
    assert_match(/\A\d+\.\d+\.\d+\z/, abi.fetch("ruby_api_version"))
    assert_match(/\A[0-9a-f]{64}\z/, V.sha256_hex(V.canonical_json(abi)))

    entries = observation.fetch("loaded_native_extensions")
    refute_empty entries
    assert_equal entries.map { |entry| entry.fetch("path") }.uniq.length, entries.length

    entries.each do |entry|
      binary_path = entry.fetch("path")
      assert File.file?(binary_path), "loaded native path must exist: #{binary_path}"
      assert_includes V::NATIVE_EXTENSIONS, entry.fetch("extension")
      assert_match(/\A[0-9a-f]{64}\z/, entry.fetch("sha256"))
      assert_equal Digest::SHA256.file(binary_path).hexdigest, entry.fetch("sha256")
      assert_operator entry.fetch("size"), :>, 0
      assert_kind_of Array, entry.fetch("logical_names")
      refute_empty entry.fetch("feature_identifier").to_s

      binary_abi = entry.fetch("abi")
      assert_equal abi.fetch("ruby_version"), binary_abi.fetch("ruby_version")
      assert_equal abi.fetch("ruby_api_version"), binary_abi.fetch("ruby_api_version")
      assert_equal abi.fetch("ruby_platform"), binary_abi.fetch("ruby_platform")
      if binary_abi["path_api_version"]
        assert_equal true, binary_abi.fetch("path_matches_ruby_api_version"), binary_path
      end
    end

    requested_loaded = entries.any? do |entry|
      logical_names = Array(entry["logical_names"]).map(&:to_s)
      stem = entry["basename"].to_s.split(".").first
      features.any? do |feature|
        logical_names.include?(feature) || feature.split("/").last == stem
      end
    end
    assert requested_loaded, "expected at least one requested native feature loaded: #{features.inspect}"

    gem_entries = entries.select { |entry| entry["gem"].is_a?(Hash) }
    refute_empty gem_entries, "expected real Gem metadata for a loaded native extension"
    gem_entries.each do |entry|
      gem_info = entry.fetch("gem")
      refute_empty gem_info.fetch("name").to_s
      refute_empty gem_info.fetch("version").to_s
      assert_kind_of Hash, gem_info.fetch("metadata")
      assert_match(/\A[0-9a-f]{64}\z/, gem_info.fetch("metadata_digest"))
      assert_kind_of Array, gem_info.fetch("extensions")
      build_observations = gem_info.fetch("build_system_observations")
      assert_kind_of Hash, build_observations
      %w[extconf_present rakefile_present cargo_toml_in_extensions cargo_toml_in_gem_root
         rust_related_metadata_keys].each do |key|
        assert build_observations.key?(key), "missing gem build observation #{key}"
      end
      assert_includes %w[
        extconf_native_extension rust_native_extension_build_metadata_hint
        prebuilt_or_stdlib_native_extension rakefile_built_native_extension
        other_native_extension
      ], gem_info.fetch("extension_build_kind")
      assert_equal "observed_from_gem_loaded_specs_not_native_code_proof", gem_info.fetch("metadata_status")
    end

    tcb = observation.fetch("tcb")
    assert_equal V::TCB_KIND, tcb.fetch("kind")
    assert_equal "external_trust_unproved_native_code", tcb.fetch("status")
  end

  # ---- GAP.191.1 lock identity positive path ----------------------------

  def test_lock_and_verify_loaded_binary_identity_across_fresh_processes
    features = available_features
    observation_first = V.probe_process(features: features, root: ROOT, timeout: 60)
    lock = V.lock_from_observation(observation_first)

    assert_equal V::LOCK_KIND, lock.fetch("kind")
    assert_equal 191, lock.fetch("issue_id")
    assert_equal "locked", lock.fetch("status")
    assert_equal V::WORK_IDS.sort, lock.fetch("work_ids").sort
    assert_equal features.sort, lock.dig("scope", "allowed_features").sort
    assert_equal observation_first.fetch("loaded_native_extensions").length, lock.fetch("entries").length
    lock.fetch("entries").each do |lock_entry|
      assert_match(/\A[0-9a-f]{64}\z/, lock_entry.fetch("expected_sha256"))
      assert_equal true, lock_entry.key?("symbols")
      assert_kind_of Hash, lock_entry.fetch("abi")
    end
    assert_equal false, lock.dig("non_claims", "native_code_proved")
    assert_equal false, lock.dig("non_claims", "lean_proof_claimed")

    observation_second = V.probe_process(features: features, root: ROOT, timeout: 60)
    report = V.verify_observation(observation: observation_second, lock: lock)
    assert_equal "verified", report.fetch("status"), report.fetch("issues").inspect
    assert_equal true, report.fetch("accepted")
    assert_equal true, report.fetch("identity_verified")
    assert_equal false, report.fetch("native_safety_proved")
    assert_equal false, report.fetch("static_ruby_analysis_sufficient_for_native_safety")
    assert_equal false, report.fetch("lean_proof_claimed")
    assert_empty report.fetch("issues")
    assert_equal observation_second.fetch("loaded_native_extensions").length, report.fetch("entries").length
    report.fetch("entries").each do |entry_detail|
      assert_equal "verified", entry_detail.fetch("status")
      assert_equal true, entry_detail.fetch("digest_matched")
      assert_equal true, entry_detail.fetch("path_matched")
      assert_equal entry_detail.fetch("expected_sha256"), entry_detail.fetch("observed_sha256")
      assert_equal entry_detail.fetch("observed_sha256"), entry_detail.fetch("disk_sha256")
    end

    process_report = V.verify_process(features: features, lock: lock, root: ROOT, timeout: 60)
    assert_equal "verified", process_report.fetch("status"), process_report.fetch("issues").inspect
    assert_equal true, process_report.fetch("accepted")
    refute_nil process_report.fetch("observation_sha256")
  end

  # ---- GAP.191.2 negative identity cases --------------------------------

  def test_replaced_digest_tampered_binary_and_same_gem_version_different_build_are_rejected
    features = available_features
    observation = V.probe_process(features: features, root: ROOT, timeout: 60)
    lock = V.lock_from_observation(observation)
    first_lock_entry = lock.fetch("entries").first

    replaced_lock = clone_json(lock)
    replaced_lock.fetch("entries").first["expected_sha256"] = "0" * 64
    replaced_report = V.verify_observation(observation: observation, lock: replaced_lock)
    assert_equal "rejected", replaced_report.fetch("status")
    assert_equal false, replaced_report.fetch("accepted")
    assert_equal false, replaced_report.fetch("identity_verified")
    assert replaced_report.fetch("issues").any? { |issue| issue.include?("binary_digest_mismatch") },
           replaced_report.fetch("issues").inspect

    path_replaced_lock = clone_json(lock)
    path_replaced_lock.fetch("entries").first["path"] = "/nonexistent/gap191/replaced/#{first_lock_entry['basename']}"
    path_report = V.verify_observation(observation: observation, lock: path_replaced_lock)
    assert_equal "rejected", path_report.fetch("status")
    assert path_report.fetch("issues").any? { |issue| issue.include?("binary_path_mismatch_replacement") },
           path_report.fetch("issues").inspect

    Dir.mktmpdir("gap191-tamper-") do |dir|
      original_entry = observation.fetch("loaded_native_extensions").first
      tampered_path = File.join(dir, File.basename(original_entry.fetch("path")))
      FileUtils.cp(original_entry.fetch("path"), tampered_path)
      File.open(tampered_path, "ab") { |file| file.write("GAP191_TAMPERED_BINARY") }
      tampered_observation = clone_json(observation)
      tampered_entry = tampered_observation.fetch("loaded_native_extensions").first
      tampered_entry["path"] = tampered_path
      tampered_entry["sha256"] = Digest::SHA256.file(tampered_path).hexdigest
      tampered_entry["size"] = File.size(tampered_path)
      tampered_entry["logical_names"] = []
      tampered_entry["basename"] = File.basename(tampered_path)
      tampered_entry["extension"] = File.extname(tampered_path).downcase
      tampered_report = V.verify_observation(observation: tampered_observation, lock: lock)
      assert_equal "rejected", tampered_report.fetch("status")
      assert tampered_report.fetch("issues").any? { |issue| issue.include?("binary_digest_mismatch") },
             tampered_report.fetch("issues").inspect
      assert tampered_report.fetch("issues").any? { |issue| issue.include?("binary_path_mismatch_replacement") },
             tampered_report.fetch("issues").inspect

      stale_dir = File.join(dir, "stale")
      Dir.mkdir(stale_dir)
      stale_path = File.join(stale_dir, File.basename(original_entry.fetch("path")))
      FileUtils.cp(original_entry.fetch("path"), stale_path)
      stale_observation = clone_json(observation)
      stale_entry = stale_observation.fetch("loaded_native_extensions").first
      stale_entry["path"] = stale_path
      stale_entry["logical_names"] = []
      stale_entry["basename"] = File.basename(stale_path)
      stale_entry["extension"] = File.extname(stale_path).downcase
      stale_lock = clone_json(lock)
      stale_lock_entry = stale_lock.fetch("entries").find { |entry| entry["id"] == first_lock_entry["id"] }
      stale_lock_entry["path"] = stale_path
      File.open(stale_path, "ab") { |file| file.write("GAP191_AFTER_OBSERVATION") }
      stale_report = V.verify_observation(observation: stale_observation, lock: stale_lock)
      assert_equal "rejected", stale_report.fetch("status")
      assert stale_report.fetch("issues").any? { |issue| issue.include?("tampered_or_stale_binary_observation") },
             stale_report.fetch("issues").inspect
    end
  end

  def test_unregistered_native_binary_and_outside_inspection_boundary_are_rejected
    features = available_features
    base_feature = features.first
    base_observation = V.probe_process(features: [base_feature], root: ROOT, timeout: 60)
    lock = V.lock_from_observation(base_observation)
    base_paths = base_observation.fetch("loaded_native_extensions").map { |entry| entry.fetch("path") }

    extra_observation = nil
    extra_feature = nil
    features.drop(1).each do |candidate|
      candidate_observation = V.probe_process(features: [base_feature, candidate], root: ROOT, timeout: 60)
      candidate_paths = candidate_observation.fetch("loaded_native_extensions").map { |entry| entry.fetch("path") }
      next if (candidate_paths - base_paths).empty?

      extra_observation = candidate_observation
      extra_feature = candidate
      break
    end

    refute_nil extra_feature, "expected at least one candidate feature to add a real loaded native binary"
    report = V.verify_observation(observation: extra_observation, lock: lock)
    assert_equal "rejected", report.fetch("status")
    assert_equal false, report.fetch("accepted")
    assert report.fetch("issues").any? { |issue| issue.include?("unregistered_native_binary:") },
           report.fetch("issues").inspect
    assert report.fetch("issues").any? { |issue| issue.include?("outside_inspection_boundary_features:#{extra_feature}") },
           report.fetch("issues").inspect
  end

  def test_abi_mismatch_missing_symbol_and_gem_version_mismatch_are_rejected
    features = available_features
    observation = V.probe_process(features: features, root: ROOT, timeout: 60)
    lock = V.lock_from_observation(observation)

    abi_lock = clone_json(lock)
    abi_lock.fetch("expected_abi")["ruby_api_version"] = "0.0.0"
    abi_report = V.verify_observation(observation: observation, lock: abi_lock)
    assert_equal "rejected", abi_report.fetch("status")
    assert abi_report.fetch("issues").any? { |issue| issue.include?("runtime_abi_mismatch_ruby_api_version") },
           abi_report.fetch("issues").inspect

    path_version_observation = clone_json(observation)
    path_version_observation.fetch("loaded_native_extensions").first.fetch("abi")["path_api_version"] = "0.0.0"
    path_version_report = V.verify_observation(observation: path_version_observation, lock: lock)
    assert_equal "rejected", path_version_report.fetch("status")
    assert path_version_report.fetch("issues").any? { |issue| issue.include?("abi_path_version_mismatch") },
           path_version_report.fetch("issues").inspect

    symbol_lock = clone_json(lock)
    symbol_lock.fetch("entries").first["symbols"] = ["__gap191_missing_symbol_probe__"]
    symbol_report = V.verify_observation(observation: observation, lock: symbol_lock)
    assert_equal "rejected", symbol_report.fetch("status")
    assert symbol_report.fetch("issues").any? { |issue| issue.include?("missing_native_symbol") },
           symbol_report.fetch("issues").inspect

    gem_lock = clone_json(lock)
    gem_entry = gem_lock.fetch("entries").find { |entry| !entry["gem_version"].to_s.empty? }
    refute_nil gem_entry, "expected a loaded native extension with Gem version metadata"
    gem_entry["gem_version"] = "0.0.0-gap191-mismatch"
    gem_report = V.verify_observation(observation: observation, lock: gem_lock)
    assert_equal "rejected", gem_report.fetch("status")
    assert gem_report.fetch("issues").any? { |issue| issue.include?("gem_metadata_mismatch") },
           gem_report.fetch("issues").inspect
  end

  # ---- GAP.191 explicit TCB boundary ------------------------------------

  def test_tcb_boundary_marks_native_code_unproved_and_static_ruby_analysis_insufficient
    features = available_features
    observation = V.probe_process(features: features, root: ROOT, timeout: 60)
    lock = V.lock_from_observation(observation)
    report = V.verify_observation(observation: observation, lock: lock)
    assert_equal "verified", report.fetch("status"), report.fetch("issues").inspect

    tcb = report.fetch("tcb")
    assert_equal V::TCB_KIND, tcb.fetch("kind")
    assert_equal 191, tcb.fetch("issue_id")
    assert_equal "external_trust_unproved_native_code", tcb.fetch("status")
    assert_equal false, tcb.fetch("inside_lean_kernel_proof")
    assert_equal true, tcb.fetch("outside_lean_kernel_proof")
    assert_equal false, tcb.fetch("lean_proof_claimed")
    assert_equal true, tcb.fetch("external_trust")
    assert_equal false, tcb.fetch("static_ruby_analysis_sufficient_for_native_gem_safety")
    assert_equal "unproved_c_or_rust_external_tcb", tcb.fetch("native_extension_internal_code")

    regions = tcb.fetch("unproved_regions")
    assert_equal observation.fetch("loaded_native_extensions").length, regions.length
    assert_equal report.fetch("entries").length, regions.length
    regions.each do |region|
      assert_equal "native_extension_internal_c_or_rust_implementation", region.fetch("region")
      assert_equal "unproved_outside_lean_kernel", region.fetch("status")
      assert_equal "external_tcb", region.fetch("trust")
      assert_equal false, region.fetch("static_ruby_analysis_covers")
      assert_match(/\A[0-9a-f]{64}\z/, region.fetch("sha256"))
    end
    assumptions_text = tcb.fetch("assumptions").join("\n")
    assert_includes assumptions_text, "outside any Lean kernel proof"
    assert_includes assumptions_text, "Static analysis of Ruby source alone cannot establish safety of native gems"

    assert_equal false, report.fetch("native_safety_proved")
    assert_equal false, report.fetch("static_ruby_analysis_sufficient_for_native_safety")
    assert_equal false, report.fetch("lean_proof_claimed")
    assert_equal tcb, lock.fetch("tcb")
  end

  # ---- CLI ---------------------------------------------------------------

  def test_cli_help_probe_lock_verify_tcb_and_error_exit_codes
    stdout, stderr, status = cli("--help")
    assert_equal 0, status.exitstatus, stderr
    assert_includes stdout, "Usage:"
    assert_includes stdout, "probe"
    assert_includes stdout, "lock"
    assert_includes stdout, "verify"
    assert_includes stdout, "tcb"

    stdout, stderr, status = cli("unknown-mode")
    assert_equal 2, status.exitstatus
    assert_empty stdout
    assert_includes stderr, "unknown mode"

    stdout, stderr, status = cli
    assert_equal 2, status.exitstatus
    assert_empty stdout
    assert_includes stderr, "mode"

    stdout, stderr, status = cli("verify", "--lock", "does_not_exist_gap191.json")
    assert_equal 2, status.exitstatus
    assert_empty stdout
    assert_includes stderr, "missing_file"

    stdout, stderr, status = cli("verify")
    assert_equal 2, status.exitstatus
    assert_empty stdout
    assert_includes stderr, "--lock"

    features = available_features
    Dir.mktmpdir("gap191-cli-") do |dir|
      observation_path = File.join(dir, "observation.json")
      lock_path = File.join(dir, "lock.json")
      report_path = File.join(dir, "report.json")
      tcb_path = File.join(dir, "tcb.json")
      tampered_lock_path = File.join(dir, "tampered_lock.json")
      tampered_report_path = File.join(dir, "tampered_report.json")

      stdout, stderr, status = cli("probe", *feature_cli_args(features), "--output", observation_path)
      assert_equal 0, status.exitstatus, stderr
      assert_empty stdout
      observation = JSON.parse(File.read(observation_path, encoding: "utf-8"))
      assert_equal V::OBSERVATION_KIND, observation.fetch("kind")
      refute_empty observation.fetch("loaded_native_extensions")

      stdout, stderr, status = cli("lock", "--observation", observation_path, "--output", lock_path)
      assert_equal 0, status.exitstatus, stderr
      assert_empty stdout
      lock = JSON.parse(File.read(lock_path, encoding: "utf-8"))
      assert_equal V::LOCK_KIND, lock.fetch("kind")
      assert_equal "locked", lock.fetch("status")

      stdout, stderr, status = cli(
        "verify", "--lock", lock_path, "--observation", observation_path, "--output", report_path
      )
      assert_equal 0, status.exitstatus, stderr
      assert_empty stdout
      report = JSON.parse(File.read(report_path, encoding: "utf-8"))
      assert_equal "verified", report.fetch("status")
      assert_equal true, report.fetch("accepted")
      assert_equal false, report.fetch("native_safety_proved")

      stdout, stderr, status = cli("verify", "--lock", lock_path, *feature_cli_args(features))
      assert_equal 0, status.exitstatus, stderr
      process_report = JSON.parse(stdout)
      assert_equal "verified", process_report.fetch("status")

      stdout, stderr, status = cli("tcb", "--observation", observation_path, "--output", tcb_path)
      assert_equal 0, status.exitstatus, stderr
      assert_empty stdout
      tcb = JSON.parse(File.read(tcb_path, encoding: "utf-8"))
      assert_equal V::TCB_KIND, tcb.fetch("kind")
      assert_equal false, tcb.fetch("lean_proof_claimed")

      tampered_lock = clone_json(lock)
      tampered_lock.fetch("entries").first["expected_sha256"] = "1" * 64
      File.write(tampered_lock_path, JSON.pretty_generate(tampered_lock), encoding: "utf-8")
      stdout, stderr, status = cli(
        "verify", "--lock", tampered_lock_path, "--observation", observation_path,
        "--output", tampered_report_path
      )
      assert_equal 1, status.exitstatus, stderr
      assert_empty stdout
      tampered_report = JSON.parse(File.read(tampered_report_path, encoding: "utf-8"))
      assert_equal "rejected", tampered_report.fetch("status")
      assert_equal false, tampered_report.fetch("accepted")
    end
  end

  # ---- Evidence ----------------------------------------------------------

  def test_gap_191_evidence_is_honest_and_records_tcb_boundary
    evidence_path = File.join(ROOT, "rails_formal/evidence/gap_191_evidence.json")
    evidence = JSON.parse(File.read(evidence_path, encoding: "utf-8"))

    assert_equal 191, evidence.fetch("issue_id")
    assert_equal 161, evidence.fetch("parent_issue_id")
    assert_includes %w[
      not_run implemented_not_run
      verified_locally_pending_clean_checkout_and_independent_review verified
    ], evidence.fetch("status")
    assert_equal V::WORK_IDS.sort, evidence.fetch("work_ids").sort
    V::WORK_IDS.each do |work_id|
      assert_equal work_id, evidence.dig("criteria", work_id, "work_id")
      refute_empty evidence.dig("criteria", work_id, "implemented")
    end
    assert_equal false, evidence.dig("shared_files_modified", "value")

    commands = evidence.fetch("commands")
    refute_empty commands
    commands.each do |command|
      if command.fetch("status") == "not_run"
        assert_nil command["exit_code"], command.inspect
      else
        assert_equal 0, command["exit_code"], command.inspect
      end
    end

    counts = evidence.fetch("test_counts")
    if counts.fetch("status") == "not_run"
      assert_nil counts["runs"], counts.inspect
      assert_nil counts["failures"], counts.inspect
      assert_nil counts["errors"], counts.inspect
    else
      assert_equal 0, counts.fetch("failures")
      assert_equal 0, counts.fetch("errors")
    end

    non_claims = evidence.fetch("native_non_claims")
    assert_equal false, non_claims.fetch("native_safety_proved")
    assert_equal false, non_claims.fetch("static_ruby_analysis_sufficient_for_native_safety")
    assert_equal false, non_claims.fetch("lean_proof_claimed")
    assert_equal true, non_claims.fetch("native_code_outside_lean_proof")

    tcb_text = JSON.generate(evidence.fetch("TCB"))
    assert_includes tcb_text, "Lean"
    assert_includes tcb_text, "external"
    assert_includes tcb_text, "C/Rust"
    assert_includes tcb_text, "Static analysis of Ruby source alone cannot establish safety"

    counterexamples = evidence.fetch("counterexamples")
    refute_empty counterexamples
    counterexamples.each do |counterexample|
      refute_empty counterexample.fetch("id").to_s
      refute_empty counterexample.fetch("expected").to_s
      refute_empty counterexample.fetch("observed").to_s
    end
  end
end
