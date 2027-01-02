# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/gap_212_distribution"

class Gap212DistributionTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  V = RailsFormal::Gap212Distribution
  CLI = File.join(ROOT, "tools/gap_212_distribution.rb")
  NEUTRAL_TARGET = File.join(ROOT, "test/fixtures/rails_demo/neutral_rails_consumer")

  def run_cli(*args)
    Open3.capture3(RbConfig.ruby, CLI, *args, chdir: ROOT)
  end

  def snapshot_tree(dir)
    Dir.glob(File.join(dir, "**", "*"), File::FNM_DOTMATCH).sort.each_with_object({}) do |path, acc|
      next if File.basename(path) == "." || File.basename(path) == ".."
      next unless File.file?(path)

      rel = path.delete_prefix("#{dir}/")
      acc[rel] = Digest::SHA256.file(path).hexdigest
    end
  end

  def test_build_verify_offline_install_readonly_diagnose_and_dev_parity
    Dir.mktmpdir("gap212-e2e") do |work|
      pkg = File.join(work, "dist-v1")
      install_root = File.join(work, "install")
      target = File.join(work, "target_rails_app")
      FileUtils.cp_r(NEUTRAL_TARGET, target)
      before_tree = snapshot_tree(target)

      out, err, status = run_cli("build", "--output", pkg, "--version", "v1", "--source-root", ROOT)
      assert_equal 0, status.exitstatus, "build failed: #{out}\n#{err}"

      out, err, status = run_cli("verify", "--package", pkg, "--version", "v1")
      assert_equal 0, status.exitstatus, "verify failed: #{out}\n#{err}"

      out, err, status = run_cli("install", "--package", pkg, "--install-root", install_root, "--version", "v1", "--offline")
      assert_equal 0, status.exitstatus, "install failed: #{out}\n#{err}"

      out, err, status = run_cli("verify-install", "--install-root", install_root)
      assert_equal 0, status.exitstatus, "verify-install failed: #{out}\n#{err}"

      dist_report = File.join(work, "dist_report.json")
      dev_report = File.join(work, "dev_report.json")

      out, err, status = run_cli("diagnose", "--install-root", install_root, "--target", target, "--repository", "neutral_rails_app", "--output", dist_report, "--offline")
      assert_equal 0, status.exitstatus, "diagnose failed: #{out}\n#{err}"
      assert_equal before_tree, snapshot_tree(target), "read-only diagnosis modified target files!"

      out, err, status = run_cli("diagnose-dev", "--target", target, "--repository", "neutral_rails_app", "--output", dev_report)
      assert_equal 0, status.exitstatus, "diagnose-dev failed: #{out}\n#{err}"

      out, err, status = run_cli("compare", "--reference", dev_report, "--candidate", dist_report)
      assert_equal 0, status.exitstatus, "compare parity failed: #{out}\n#{err}"

      # Negative: tampered candidate must be detected
      tampered = JSON.parse(File.read(dist_report))
      tampered["status"] = "tampered_verdict"
      tampered_path = File.join(work, "tampered_report.json")
      File.write(tampered_path, JSON.pretty_generate(tampered))
      _out, _err, bad_status = run_cli("compare", "--reference", dev_report, "--candidate", tampered_path)
      refute_equal 0, bad_status.exitstatus
    end
  end

  def diagnose_release(install_root, target, version, previous_ids)
    state = V.load_state(install_root, required: true)
    assert_equal version, state.fetch("current_version")
    assert_equal 47, state.fetch("config").fetch("diagnostic_timeout_seconds")
    history = state.fetch("evidence")
    assert_equal previous_ids, history.map { |row| row.fetch("evidence_id") }
    assert_equal ["invalidated"] * previous_ids.size, history.map { |row| row.fetch("status") }

    out, err, status = run_cli("diagnose", "--install-root", install_root, "--target", target, "--offline")
    assert status.success?, "#{out}\n#{err}"
    report = JSON.parse(out)
    assert_equal "passed", report.fetch("status")
    assert_equal version, report.fetch("package_version")
    package = File.join(install_root, "versions", version, "manifest.json")
    digest = Digest::SHA256.file(package).hexdigest
    assert_equal digest, report.fetch("package_manifest_sha256")
    entry = report.fetch("recorded_evidence")
    assert_equal digest, entry.fetch("package_manifest_sha256")
    assert_equal version, entry.fetch("version")
    assert_equal "valid", entry.fetch("status")
    refute_includes previous_ids, entry.fetch("evidence_id")
    saved = V.load_state(install_root, required: true).fetch("evidence")
    assert_equal history + [entry], saved
    entry
  end

  def test_upgrade_v1_to_v2_rollback_and_corrupted_package_rejection
    Dir.mktmpdir("gap212-upgrade") do |work|
      pkg_v1 = File.join(work, "dist-v1")
      pkg_v2 = File.join(work, "dist-v2")
      install_root = File.join(work, "install")

      _, _, s1 = run_cli("build", "--output", pkg_v1, "--version", "v1", "--source-root", ROOT)
      assert_equal 0, s1.exitstatus
      _, _, s2 = run_cli("build", "--output", pkg_v2, "--version", "v2", "--source-root", ROOT)
      assert_equal 0, s2.exitstatus

      target = File.join(work, "neutral")
      FileUtils.cp_r(NEUTRAL_TARGET, target)
      before = snapshot_tree(target)
      config = File.join(work, "config.json")
      File.write(config, JSON.generate("diagnostic_timeout_seconds" => 47))
      _, _, s3 = run_cli("install", "--package", pkg_v1, "--install-root", install_root, "--version", "v1",
                         "--offline", "--config", config)
      assert_equal 0, s3.exitstatus
      original = diagnose_release(install_root, target, "1.0.0", [])
      assert_equal before, snapshot_tree(target)

      _, _, s4 = run_cli("upgrade", "--package", pkg_v2, "--install-root", install_root, "--version", "v2", "--offline")
      assert_equal 0, s4.exitstatus
      upgraded = diagnose_release(install_root, target, "2.0.0", [original.fetch("evidence_id")])
      assert_equal before, snapshot_tree(target)

      _, _, s5 = run_cli("rollback", "--install-root", install_root, "--version", "v1")
      assert_equal 0, s5.exitstatus
      prior = [original, upgraded].map { |entry| entry.fetch("evidence_id") }
      restored = diagnose_release(install_root, target, "1.0.0", prior)
      assert_equal before, snapshot_tree(target)
      %w[input_tree_sha256 input_manifest_sha256 verdict_digest].each do |key|
        assert_match(/\A[0-9a-f]{64}\z/, original.fetch(key))
        assert_equal original.fetch(key), upgraded.fetch(key)
        assert_equal original.fetch(key), restored.fetch(key)
      end
      good_state = V.load_state(install_root, required: true)

      # Negative: corrupted package must fail verify and upgrade without breaking active v1 install
      corrupt = File.join(work, "dist-corrupt")
      FileUtils.cp_r(pkg_v2, corrupt)
      manifest_file = Dir.glob(File.join(corrupt, "**", "*.rb")).first
      File.write(manifest_file, "# tampered\n") if manifest_file
      _out, _err, bad_verify = run_cli("verify", "--package", corrupt, "--version", "v2")
      refute_equal 0, bad_verify.exitstatus

      _out, _err, bad_upgrade = run_cli("upgrade", "--package", corrupt, "--install-root", install_root, "--version", "v2", "--offline")
      refute_equal 0, bad_upgrade.exitstatus

      _, _, still_ok = run_cli("verify-install", "--install-root", install_root)
      assert_equal 0, still_ok.exitstatus
      recovered = V.load_state(install_root, required: true)
      assert_equal good_state.except("history", "sequence"), recovered.except("history", "sequence")
      assert_equal good_state.fetch("sequence") + 1, recovered.fetch("sequence")
      history = recovered.fetch("history")
      assert_equal good_state.fetch("history"), history.take(history.size - 1)
      assert_equal ["update_failed_recovered", "recovered", "1.0.0", "1.0.0", recovered.fetch("sequence")],
                   history.last.fetch_values("action", "status", "from_version", "to_version", "sequence")
    end
  end

  def test_ja_and_en_install_docs_and_verify_docs
    assert File.file?(File.join(ROOT, "docs/rails_formal/INSTALL_JA.md"))
    assert File.file?(File.join(ROOT, "docs/rails_formal/INSTALL_EN.md"))

    Dir.mktmpdir("gap212-docs") do |work|
      out, err, status = run_cli("verify-docs", "--target", NEUTRAL_TARGET, "--work", work, "--source-root", ROOT)
      assert_equal 0, status.exitstatus, "verify-docs failed: #{out}\n#{err}"
    end
  end

  def test_gap_212_evidence_record_exists
    evidence_path = File.join(ROOT, "rails_formal/evidence/gap_212_evidence.json")
    assert File.file?(evidence_path)
    evidence = JSON.parse(File.read(evidence_path, encoding: "utf-8"))
    assert_equal 212, evidence.fetch("issue_id")
  end

  def test_package_bundles_the_read_only_inventory_git_dependency
    Dir.mktmpdir("gap212-checkout-git") do |work|
      package = File.join(work, "package")
      result = V.build_package(root: ROOT, version: "v1", output: package)
      assert_equal "built", result.fetch("status")

      dependency = "payload/lib/rails_formal/checkout_git.rb"
      files = V.read_package_files(package)
      assert_equal File.binread(File.join(ROOT, "lib/rails_formal/checkout_git.rb")), files.fetch(dependency)

      File.delete(File.join(package, dependency))
      rejected = V.verify_package(package, expected_version: "1.0.0")
      assert_equal "rejected", rejected.fetch("status")
      assert_equal "missing_file", rejected.fetch("reason")
    end
  end
end
