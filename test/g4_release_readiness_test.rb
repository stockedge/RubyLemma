# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/g4_release_readiness"

class G4ReleaseReadinessTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  G = RailsFormal::G4ReleaseReadiness

  def write(root, relative, content)
    path = File.join(root, *relative.split("/"))
    FileUtils.mkdir_p(File.dirname(path))
    File.binwrite(path, content)
    path
  end

  def copy_fixture(root, relative)
    source = File.join(ROOT, *relative.split("/"))
    target = File.join(root, *relative.split("/"))
    FileUtils.mkdir_p(File.dirname(target))
    FileUtils.cp(source, target)
    target
  end

  def valid_workflow
    <<~YAML
      name: Fixture CI
      on:
        push:
          branches: [main]
        pull_request:
      permissions:
        contents: read
      jobs:
        verify:
          runs-on: ubuntu-latest
          steps:
            - run: |
                ruby -w test/gap_50_release_gate_test.rb
                ruby -w test/gap_212_distribution_test.rb
                ruby -w test/understanding_debt_eval_test.rb
                ruby -w test/work8_real_ai_eval_test.rb
    YAML
  end

  def copy_disclosure_fixture(root)
    %w[
      README.md
      README.ja.md
      rails_formal/evidence/g4_offline_demo_transcript.json
      rails_formal/evidence/work8_understanding_50q_report.json
      rails_formal/evidence/work8_real_ai_understanding_eval.json
    ].each { |relative| copy_fixture(root, relative) }
  end

  def test_distribution_build_includes_license_and_rejects_missing_license
    Dir.mktmpdir("g4-dist") do |work|
      report = G.distribution_report(root: ROOT, package_dir: File.join(work, "dist"))
      assert_equal "passed", report["status"], report["blockers"].inspect
      assert_equal true, report["verified"]
      assert_equal true, report["license_bundled"]
      assert_equal "MIT", report["license"]
      assert_equal false, report["publication_included"]
      assert_equal "verified", report["verification_status"]

      package_dir = File.join(work, "dist")
      files = RailsFormal::Gap212Distribution.read_package_files(package_dir)
      assert_equal File.binread(File.join(ROOT, "LICENSE")), files["payload/LICENSE"]

      # Negative: removing the bundled LICENSE must fail package verification.
      File.delete(File.join(package_dir, "payload", "LICENSE"))
      tampered = RailsFormal::Gap212Distribution.verify_package(package_dir, expected_version: "v1")
      assert_equal "rejected", tampered["status"]
      assert_equal "missing_file", tampered["reason"]
    end

    Dir.mktmpdir("g4-dist-no-license") do |fixture|
      %w[lib/rails_formal/read_only_inventory.rb lib/rails_formal/gap_212_distribution.rb].each do |relative|
        copy_fixture(fixture, relative)
      end
      report = G.distribution_report(root: fixture, package_dir: File.join(fixture, "out"))
      assert_equal "failed", report["status"]
      assert_includes report["blockers"].map { |row| row["kind"] }, "distribution_build_or_verify_failed"
    end
  end

  def test_project_license_check_positive_and_negative
    Dir.mktmpdir("g4-license") do |root|
      write(root, "LICENSE", File.read(File.join(ROOT, "LICENSE"), encoding: "utf-8"))
      passed = G.project_license_report(root: root)
      assert_equal "passed", passed["status"]
      assert_equal "MIT", passed["detected_license"]

      write(root, "LICENSE", "Apache License 2.0\n")
      wrong = G.project_license_report(root: root)
      assert_equal "failed", wrong["status"]
      assert_includes wrong["blockers"].map { |row| row["kind"] }, "license_not_mit"

      File.delete(File.join(root, "LICENSE"))
      missing = G.project_license_report(root: root)
      assert_equal "failed", missing["status"]
      assert_includes missing["blockers"].map { |row| row["kind"] }, "license_missing"
    end
  end

  def test_secret_scanner_is_fail_closed_positive_negative_and_does_not_echo_secret
    Dir.mktmpdir("g4-secret") do |root|
      write(root, "clean.md", "Neutral documentation without credentials.\n")
      clean = G.scan_secrets_for(root: root, paths: ["clean.md"])
      assert_equal "passed", clean["status"]
      assert_equal 0, clean["finding_count"]

      fake_secret = "ghp_" + ("A" * 36)
      write(root, "leak.md", "token=#{fake_secret}\n")
      leaked = G.scan_secrets_for(root: root, paths: ["leak.md"])
      assert_equal "failed", leaked["status"]
      assert_operator leaked["finding_count"], :>, 0
      assert_includes leaked["blockers"].map { |row| row["kind"] }, "secret_leak"
      refute_includes JSON.generate(leaked), fake_secret

      missing = G.scan_secrets_for(root: root, paths: ["missing.md"])
      assert_equal "failed", missing["status"]

      empty = G.scan_secrets_for(root: root, paths: [])
      assert_equal "failed", empty["status"]
    end
  end

  def test_dependency_license_policy_positive_negative_and_current_repo_scan
    policy = {
      "format" => "spdx-json", "require_license" => true, "require_versions" => true,
      "allow" => ["MIT"], "deny" => ["GPL-3.0-only"]
    }
    clean_sbom = lambda do |component|
      {
        "kind" => RailsFormal::ML50CI::SBOM_KIND,
        "schema_version" => RailsFormal::ML50CI::SCHEMA_VERSION,
        "format" => "spdx-json",
        "components" => [component]
      }
    end

    passed = G.scan_sbom_policy(
      sbom: clean_sbom.call({ "name" => "neutral-pkg", "version" => "1.0.0", "license" => ["MIT"] }),
      policy: policy
    )
    assert_equal "passed", passed["status"], passed["blockers"].inspect
    assert_equal 1, passed["component_count"]

    denied = G.scan_sbom_policy(
      sbom: clean_sbom.call({ "name" => "denied-pkg", "version" => "1.0.0", "license" => ["GPL-3.0-only"] }),
      policy: policy
    )
    assert_equal "failed", denied["status"]
    assert_includes denied["blockers"].map { |row| row["kind"] }, "license_denied"

    unapproved = G.scan_sbom_policy(
      sbom: clean_sbom.call({ "name" => "unknown-pkg", "version" => "1.0.0", "license" => ["BlueOak-1.0.0"] }),
      policy: policy
    )
    assert_equal "failed", unapproved["status"]
    assert_includes unapproved["blockers"].map { |row| row["kind"] }, "license_unapproved"

    missing_license = G.scan_sbom_policy(
      sbom: clean_sbom.call({ "name" => "no-license", "version" => "1.0.0" }),
      policy: policy
    )
    assert_equal "failed", missing_license["status"]

    invalid_policy = G.scan_sbom_policy(
      sbom: clean_sbom.call({ "name" => "neutral-pkg", "version" => "1.0.0", "license" => ["MIT"] }),
      policy: policy.merge("allow" => [])
    )
    assert_equal "failed", invalid_policy["status"]
    assert_includes invalid_policy["blockers"].map { |row| row["kind"] }, "license_policy_invalid"

    actual = G.dependency_license_report(root: ROOT)
    assert_equal 192, actual["component_count"]
    assert_equal "failed", actual["status"]
    assert_operator actual["blockers"].count { |row| row["kind"] == "license_unapproved" }, :>, 0
  end

  def test_sbom_lock_bindings_and_dependency_inventory_positive_negative
    Dir.mktmpdir("g4-sbom") do |root|
      content = "GEM\n"
      path = write(root, "a.lock", content.gsub("\n", "\r\n"))
      digest = Digest::SHA256.hexdigest(File.binread(path).gsub("\r\n", "\n"))
      sbom = {
        "spdxVersion" => "SPDX-2.3",
        "packages" => [{ "SPDXID" => "SPDXRef-Package-a" }],
        "documentDescribes" => ["SPDXRef-Package-a"],
        "comment" => JSON.generate("a.lock" => digest)
      }
      passed = G.verify_sbom_lock_bindings(sbom: sbom, root: root, required_paths: ["a.lock"])
      assert_equal "passed", passed["status"], passed["blockers"].inspect
      assert_equal ["a.lock"], passed["bound_paths"]

      write(root, "a.lock", "changed\n")
      changed = G.verify_sbom_lock_bindings(sbom: sbom, root: root)
      assert_equal "failed", changed["status"]
      assert_includes changed["blockers"].map { |row| row["kind"] }, "sbom_lock_digest_mismatch"

      File.delete(path)
      missing = G.verify_sbom_lock_bindings(sbom: sbom, root: root)
      assert_equal "failed", missing["status"]
      assert_includes missing["blockers"].map { |row| row["kind"] }, "sbom_lock_missing"

      bad_comment = sbom.merge("comment" => "not-json")
      assert_equal "failed", G.verify_sbom_lock_bindings(sbom: bad_comment, root: root)["status"]

      unsafe = sbom.merge("comment" => JSON.generate("../outside.lock" => "a" * 64))
      unsafe_report = G.verify_sbom_lock_bindings(sbom: unsafe, root: root)
      assert_equal "failed", unsafe_report["status"]
      assert_includes unsafe_report["blockers"].map { |row| row["kind"] }, "sbom_unsafe_lock_path"
    end

    inventory = G.dependency_inventory_report(root: ROOT)
    assert_equal "passed", inventory["status"], inventory["blockers"].inspect
    assert_equal true, inventory["plan_valid"]
    assert_equal true, inventory["lock_digests_verified"]
    assert_equal 192, inventory["package_count"]
    assert_equal G::REQUIRED_LOCK_PATHS.sort, inventory["bound_paths"].sort

    Dir.mktmpdir("g4-inventory-missing") do |root|
      missing = G.dependency_inventory_report(root: root)
      assert_equal "failed", missing["status"]
      refute_empty missing["blockers"]
    end
  end

  def test_ci_static_inspection_positive_negative
    Dir.mktmpdir("g4-ci") do |root|
      path = write(root, ".github/workflows/lean_action_ci.yml", valid_workflow)
      passed = G.inspect_ci_workflow(root: root)
      assert_equal "passed", passed["status"], passed["blockers"].inspect
      assert_equal false, passed["ci_executed"]
      assert_equal "static_text_only", passed["inspection_mode"]

      write(root, ".github/workflows/lean_action_ci.yml", valid_workflow.sub("contents: read", "contents: write"))
      write_perm = G.inspect_ci_workflow(root: root)
      assert_equal "failed", write_perm["status"]
      assert_includes write_perm["blockers"].map { |row| row["kind"] }, "ci_permissions_not_read_only"
      assert_includes write_perm["blockers"].map { |row| row["kind"] }, "ci_write_permission_forbidden"

      write(root, ".github/workflows/lean_action_ci.yml", valid_workflow + "\n  pull_request_target:\n")
      pr_target = G.inspect_ci_workflow(root: root)
      assert_equal "failed", pr_target["status"]
      assert_includes pr_target["blockers"].map { |row| row["kind"] }, "ci_pull_request_target_forbidden"

      write(root, ".github/workflows/lean_action_ci.yml", valid_workflow.sub("test/work8_real_ai_eval_test.rb", "test/other.rb"))
      missing_test = G.inspect_ci_workflow(root: root)
      assert_equal "failed", missing_test["status"]
      assert_includes missing_test["blockers"].map { |row| row["kind"] }, "ci_required_test_missing"

      write(root, ".github/workflows/lean_action_ci.yml", valid_workflow.sub("ruby -w test/gap_50", "ruby -w test/gap_50\n                echo ${{ secrets.TOKEN }}"))
      secret_ref = G.inspect_ci_workflow(root: root)
      assert_equal "failed", secret_ref["status"]
      assert_includes secret_ref["blockers"].map { |row| row["kind"] }, "ci_secret_reference_forbidden"

      File.delete(path)
      missing = G.inspect_ci_workflow(root: root)
      assert_equal "failed", missing["status"]
      assert_includes missing["blockers"].map { |row| row["kind"] }, "ci_workflow_missing"
    end

    actual = G.inspect_ci_workflow(root: ROOT)
    assert_equal "passed", actual["status"], actual["blockers"].inspect
    assert_equal false, actual["ci_executed"]
  end

  def test_disclosure_check_positive_and_negative
    actual = G.disclosure_report(root: ROOT)
    assert_equal "passed", actual["status"], actual["blockers"].inspect
    assert_equal "passed", actual.dig("readmes", "README.md", "status")
    assert_equal "passed", actual.dig("readmes", "README.ja.md", "status")
    assert_equal true, actual.dig("demo_transcript", "api_key_free_environment_observed")

    Dir.mktmpdir("g4-disclosure") do |root|
      copy_disclosure_fixture(root)
      assert_equal "passed", G.disclosure_report(root: root)["status"]

      readme_path = File.join(root, "README.md")
      File.write(readme_path, File.read(readme_path, encoding: "utf-8").gsub(/saved candidate replay/i, "cached answer"), encoding: "utf-8")
      missing_marker = G.disclosure_report(root: root)
      assert_equal "failed", missing_marker["status"]
      assert_includes missing_marker["blockers"].map { |row| row["kind"] }, "readme_top_marker_missing"

      copy_disclosure_fixture(root)
      transcript_path = File.join(root, "rails_formal/evidence/g4_offline_demo_transcript.json")
      transcript = JSON.parse(File.read(transcript_path, encoding: "utf-8"))
      transcript["scope_labels"]["real_ai_inference"] = true
      File.write(transcript_path, JSON.pretty_generate(transcript), encoding: "utf-8")
      wrong_label = G.disclosure_report(root: root)
      assert_equal "failed", wrong_label["status"]
      assert_includes wrong_label["blockers"].map { |row| row["kind"] }, "demo_transcript_scope_label_mismatch"

      copy_disclosure_fixture(root)
      report_path = File.join(root, "rails_formal/evidence/work8_understanding_50q_report.json")
      report = JSON.parse(File.read(report_path, encoding: "utf-8"))
      report["impl_line_reference_comparison_deterministic_model"]["measured"] = true
      File.write(report_path, JSON.pretty_generate(report), encoding: "utf-8")
      overclaim = G.disclosure_report(root: root)
      assert_equal "failed", overclaim["status"]
      assert_includes overclaim["blockers"].map { |row| row["kind"] }, "line_reduction_overclaim"

      copy_disclosure_fixture(root)
      real_ai_path = File.join(root, "rails_formal/evidence/work8_real_ai_understanding_eval.json")
      real_ai = JSON.parse(File.read(real_ai_path, encoding: "utf-8"))
      real_ai["run_valid"] = true
      real_ai["accuracy_claim_allowed"] = true
      File.write(real_ai_path, JSON.pretty_generate(real_ai), encoding: "utf-8")
      blocked_as_success = G.disclosure_report(root: root)
      assert_equal "failed", blocked_as_success["status"]
      assert_includes blocked_as_success["blockers"].map { |row| row["kind"] }, "real_ai_blocked_as_success"
    end
  end

  def test_release_draft_check_positive_and_negative
    actual = G.release_draft_report(root: ROOT)
    assert_equal "passed", actual["status"], actual["blockers"].inspect
    assert_equal "docs/reports/RELEASE_DRAFT.md", actual["path"]

    Dir.mktmpdir("g4-draft") do |root|
      write(root, "docs/reports/RELEASE_DRAFT.md", File.read(File.join(ROOT, "docs/reports/RELEASE_DRAFT.md"), encoding: "utf-8"))
      assert_equal "passed", G.release_draft_report(root: root)["status"]

      path = File.join(root, "docs/reports/RELEASE_DRAFT.md")
      File.write(path, File.read(path, encoding: "utf-8").sub(/human evaluation: not_run/i, "human evaluation done"), encoding: "utf-8")
      missing_marker = G.release_draft_report(root: root)
      assert_equal "failed", missing_marker["status"]
      assert_includes missing_marker["blockers"].map { |row| row["kind"] }, "release_draft_marker_missing"

      File.delete(path)
      missing = G.release_draft_report(root: root)
      assert_equal "failed", missing["status"]
      assert_includes missing["blockers"].map { |row| row["kind"] }, "release_draft_missing"
    end
  end

  def test_full_readiness_report_is_fail_closed_and_evidence_matches_checked_in_artifact
    report = G.evaluate(root: ROOT)
    assert_equal G::REPORT_KIND, report["kind"]
    assert_equal true, report["local_checks_executed"]
    assert_equal "blocked", report["status"]
    assert_equal "passed", report.dig("sections", "distribution", "status")
    assert_equal "passed", report.dig("sections", "project_license", "status")
    assert_equal "passed", report.dig("sections", "dependency_inventory", "status")
    assert_equal "failed", report.dig("sections", "dependency_licenses", "status")
    assert_equal "passed", report.dig("sections", "secret_scan", "status")
    assert_equal "passed", report.dig("sections", "ci_inspection", "status")
    assert_equal "passed", report.dig("sections", "disclosure", "status")
    assert_equal "passed", report.dig("sections", "release_draft", "status")
    assert report["blockers"].any? { |row| row["section"] == "dependency_licenses" && row["kind"] == "license_unapproved" }
    assert_equal false, report.dig("non_claims", "ci_executed")
    assert_equal false, report.dig("non_claims", "measured")
    assert_equal false, report.dig("non_claims", "measured_line_reduction")
    assert_equal "not_run", report.dig("non_claims", "human_evaluation")

    checked_in = JSON.parse(File.read(File.join(ROOT, "rails_formal/evidence/g4_release_readiness.json"), encoding: "utf-8"))
    assert_equal report["status"], checked_in["status"]
    %w[distribution project_license dependency_inventory dependency_licenses secret_scan ci_inspection disclosure release_draft].each do |section|
      assert_equal report.dig("sections", section, "status"), checked_in.dig("sections", section, "status"),
                   "checked-in evidence section #{section} must match the current local check"
    end

    Dir.mktmpdir("g4-cli") do |work|
      output = File.join(work, "readiness.json")
      _out, err, status = Open3.capture3(
        RbConfig.ruby, "tools/gap_50_release_gate.rb", "release-readiness", "--output", output,
        chdir: ROOT
      )
      expected_exit = report["status"] == "passed" ? 0 : 1
      assert_equal expected_exit, status.exitstatus, "unexpected CLI exit: #{err}"
      cli_report = JSON.parse(File.read(output, encoding: "utf-8"))
      assert_equal report["status"], cli_report["status"]
      assert_equal G::REPORT_KIND, cli_report["kind"]
    end
  end
end
