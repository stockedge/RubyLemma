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

  def test_upgrade_v1_to_v2_rollback_and_corrupted_package_rejection
    Dir.mktmpdir("gap212-upgrade") do |work|
      pkg_v1 = File.join(work, "dist-v1")
      pkg_v2 = File.join(work, "dist-v2")
      install_root = File.join(work, "install")

      _, _, s1 = run_cli("build", "--output", pkg_v1, "--version", "v1", "--source-root", ROOT)
      assert_equal 0, s1.exitstatus
      _, _, s2 = run_cli("build", "--output", pkg_v2, "--version", "v2", "--source-root", ROOT)
      assert_equal 0, s2.exitstatus

      _, _, s3 = run_cli("install", "--package", pkg_v1, "--install-root", install_root, "--version", "v1", "--offline")
      assert_equal 0, s3.exitstatus

      _, _, s4 = run_cli("upgrade", "--package", pkg_v2, "--install-root", install_root, "--version", "v2", "--offline")
      assert_equal 0, s4.exitstatus

      _, _, s5 = run_cli("rollback", "--install-root", install_root, "--version", "v1")
      assert_equal 0, s5.exitstatus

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
end
