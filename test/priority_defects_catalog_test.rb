# frozen_string_literal: true

require "digest"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "time"
require "timeout"
require "tmpdir"
require_relative "../lib/rails_formal/priority_defects"

# W-RF02.2 catalog verifier, normative approval, and CLI tests.
class PriorityDefectsCatalogTest < Minitest::Test
  P = RailsFormal::PriorityDefects
  ROOT = File.expand_path("..", __dir__)
  CATALOG = File.join(ROOT, P::DEFAULT_CATALOG)
  KEYS = File.join(ROOT, P::DEFAULT_REVIEWER_KEYS)
  TOOL = File.join(ROOT, "tools/priority_defects.rb")
  NOW = Time.utc(2026, 12, 15, 12, 0, 0)
  FakeStatus = Struct.new(:exitstatus) do
    def success?
      exitstatus.zero?
    end
  end

  def catalog_document
    JSON.parse(File.read(CATALOG, encoding: "utf-8"))
  end

  def duplicate_catalog
    JSON.parse(JSON.generate(catalog_document))
  end

  def reviewer_keys
    JSON.parse(File.read(KEYS, encoding: "utf-8"))
  end

  def key_material
    reviewer_keys.fetch("requirements-owner (neutral fixture)").fetch("key")
  end

  def verify_document(document, **options)
    P.verify_document(root: ROOT, document: document, reviewer_keys: reviewer_keys, now: NOW, **options)
  end

  def resign_approval!(feature)
    approval = feature.dig("normative_spec", "approval")
    signed = RailsFormal::TrustedApproval.sign(
      approval.reject { |key, _value| key == "signature" }, key: key_material
    )
    feature.fetch("normative_spec")["approval"] = signed
  end

  def test_catalog_validates_all_ten_classes_signed_specs_independent_tests_and_registry_separation
    report = P.verify(root: ROOT, now: NOW)
    assert_equal "validated", report.fetch("status")
    assert_equal 199, report.fetch("source_issue")
    assert_equal "W-RF02.2", report.fetch("task_id")
    assert_equal "neutral_test_fixture_only", report.fetch("reviewer_key_provenance")
    assert_equal({
                   "features" => 10,
                   "defect_classes" => 10,
                   "critical_defect_classes" => 6,
                   "noncritical_defect_classes" => 4,
                   "neutral_examples" => 10,
                   "required_neutral_examples" => 4
                 }, report.fetch("counts"))
    assert_equal P::REQUIRED_CLASSES.sort, report.fetch("features").flat_map { |row| row.fetch("defect_classes") }.sort
    assert_equal %w[authorization_omission double_approval partial_commit_rollback
                    retry_duplication tenant_boundary toctou_race]
                   .sort, report.fetch("critical_defect_classes").sort

    report.fetch("features").each do |feature|
      assert_equal "approved", feature.dig("normative_spec", "approval_status")
      assert_equal true, feature.dig("normative_spec", "approval_signature_verified")
      assert_equal "human_requirement", feature.dig("normative_spec", "provenance_kind")
      assert_equal "neutral_artificial", feature.dig("defect_evidence", "basis")
      assert_equal false, feature.dig("defect_evidence", "real_defect_counted")
      assert_equal "not_run", feature.dig("defect_evidence", "buggy_fixed_pair_status")
      assert_equal ["test/fixtures/priority_defects/neutral_feature_app/app.rb"],
                   feature.dig("independent_test", "fixture_files_verified")
      assert_equal "test/priority_defect_features_test.rb", feature.dig("independent_test", "path")
    end

    required_examples = P::REQUIRED_NEUTRAL_EXAMPLES.keys
    assert_equal required_examples.sort,
                 (report.fetch("neutral_examples").map { |row| row.fetch("id") } & required_examples).sort
    P::REQUIRED_NEUTRAL_EXAMPLES.each do |example_id, required_class|
      row = report.fetch("neutral_examples").find { |entry| entry.fetch("id") == example_id }
      assert_includes row.fetch("defect_classes"), required_class
    end

    registry = report.fetch("related_defect_registry")
    assert_equal "validated", registry.fetch("status")
    assert_equal ["RF-DEF-0001", "RF-DEF-0002"], registry.fetch("referenced_ids").sort
    assert_equal ["RF-DEF-0002"], registry.fetch("referenced_real_defect_ids")
    assert_equal ["RF-DEF-0001"], registry.fetch("referenced_synthetic_mutation_ids")
    assert_empty registry.fetch("referenced_unverified_ids")
    assert_equal "not_run", report.dig("independent_test_execution", "status")
  end

  def test_missing_or_duplicated_required_defect_classes_and_ids_are_rejected
    document = duplicate_catalog
    tenant = document.fetch("features").find { |feature| feature["name"] == "tenant_record_update" }
    tenant["defect_classes"] = ["scope_null"]
    error = assert_raises(P::InvalidCatalog) { verify_document(document) }
    assert_includes error.message, "missing required defect classes: tenant_boundary"

    document = duplicate_catalog
    duplicate = document.fetch("features").last.dup
    document.fetch("features") << duplicate
    error = assert_raises(P::InvalidCatalog) { verify_document(document) }
    assert_includes error.message, "duplicate feature id"

    document = duplicate_catalog
    first = document.fetch("features").first
    second = document.fetch("features")[1]
    second["defect_classes"] = first["defect_classes"]
    error = assert_raises(P::InvalidCatalog) { verify_document(document) }
    assert_includes error.message, "missing required defect classes"
  end

  def test_priority_and_critical_class_count_are_validated
    document = duplicate_catalog
    document.fetch("features").first["critical"] = false
    error = assert_raises(P::InvalidCatalog) { verify_document(document) }
    assert_includes error.message, "critical flag false disagrees with priority \"P0\""

    document = duplicate_catalog
    document.fetch("features").each do |feature|
      feature["priority"] = "P1"
      feature["critical"] = false
    end
    error = assert_raises(P::InvalidCatalog) { verify_document(document) }
    assert_includes error.message, "at least 6 critical defect classes are required"

    document = duplicate_catalog
    document.fetch("features").first["priority"] = "P5"
    assert_raises(P::InvalidCatalog) { verify_document(document) }
  end

  def test_normative_spec_tampering_missing_approval_and_implementation_derived_provenance_are_rejected
    document = duplicate_catalog
    document.dig("features", 0, "normative_spec")["natural_language"] += " changed after approval"
    error = assert_raises(P::InvalidCatalog) { verify_document(document) }
    assert_match(/normative approval verification failed|stale|does not match/, error.message)

    document = duplicate_catalog
    document.dig("features", 0, "normative_spec")["provenance"]["derived_from_implementation"] = true
    error = assert_raises(P::InvalidCatalog) { verify_document(document) }
    assert_includes error.message, "JSON Schema"

    document = duplicate_catalog
    feature = document.fetch("features").first
    feature.dig("normative_spec", "provenance")["kind"] = "implementation_derivation"
    assert_raises(P::InvalidCatalog) { verify_document(document) }

    document = duplicate_catalog
    feature = document.fetch("features").first
    feature.dig("normative_spec", "approval")["reason"] = "auto-weaken to match implementation code"
    resign_approval!(feature)
    error = assert_raises(P::InvalidCatalog) { verify_document(document) }
    assert_includes error.message, "rationale cites implementation behavior"

    document = duplicate_catalog
    feature = document.fetch("features").first
    feature.dig("normative_spec", "approval")["reason"] = "changed without re-signing"
    error = assert_raises(P::InvalidCatalog) { verify_document(document) }
    assert_includes error.message, "normative approval verification failed"

    document = duplicate_catalog
    feature = document.fetch("features").first
    old = feature.dig("normative_spec", "approval")
    wrong_key = "neutral-wrong-reviewer-key-00000001"
    feature.fetch("normative_spec")["approval"] = RailsFormal::TrustedApproval.sign(
      old.reject { |key, _value| key == "signature" }, key: wrong_key
    )
    error = assert_raises(P::InvalidCatalog) { verify_document(document) }
    assert_includes error.message, "signature is invalid"

    document = duplicate_catalog
    feature = document.fetch("features").first
    feature.dig("normative_spec", "approval")["revoked"] = true
    resign_approval!(feature)
    error = assert_raises(P::InvalidCatalog) { verify_document(document) }
    assert_includes error.message, "approval was revoked"

    error = assert_raises(P::InvalidCatalog) do
      P.verify_document(root: ROOT, document: catalog_document, reviewer_keys: reviewer_keys,
                        now: Time.utc(2036, 1, 1, 0, 0, 0))
    end
    assert_includes error.message, "expired"
  end

  def test_independent_test_binding_and_fixture_hashes_are_checked
    document = duplicate_catalog
    document.dig("features", 0, "independent_test")["file_sha256"] = "0" * 64
    error = assert_raises(P::InvalidCatalog) { verify_document(document) }
    assert_includes error.message, "independent test file digest changed"

    document = duplicate_catalog
    document.dig("features", 0, "independent_test", "fixture_files", 0)["sha256"] = "1" * 64
    error = assert_raises(P::InvalidCatalog) { verify_document(document) }
    assert_includes error.message, "fixture file digest changed"

    document = duplicate_catalog
    document.dig("features", 0, "independent_test")["test_name"] = "test_not_defined_in_file"
    error = assert_raises(P::InvalidCatalog) { verify_document(document) }
    assert_includes error.message, "is not defined in"

    document = duplicate_catalog
    document.dig("features", 0, "independent_test", "fixture_files", 0)["path"] =
      document.dig("features", 0, "independent_test", "path")
    document.dig("features", 0, "independent_test", "fixture_files", 0)["sha256"] =
      document.dig("features", 0, "independent_test", "file_sha256")
    error = assert_raises(P::InvalidCatalog) { verify_document(document) }
    assert_includes error.message, "fixture file cannot be the independent test file itself"

    document = duplicate_catalog
    document.dig("features", 0, "independent_test", "fixture_files", 0)["path"] = "../outside.rb"
    assert_raises(P::InvalidCatalog) { verify_document(document) }
  end

  def test_neutral_examples_are_cross_bound_and_required_examples_present
    document = duplicate_catalog
    document["neutral_examples"].reject! { |row| row["id"] == "commit_failure_no_job" }
    error = assert_raises(P::InvalidCatalog) { verify_document(document) }
    assert_includes error.message, "missing required neutral example commit_failure_no_job"

    document = duplicate_catalog
    example = document.fetch("neutral_examples").first
    example["test_name"] = "test_other_name"
    error = assert_raises(P::InvalidCatalog) { verify_document(document) }
    assert_includes error.message, "neutral example test_name does not match"

    document = duplicate_catalog
    example = document.fetch("neutral_examples").first
    example["defect_classes"] = ["cache_invalidation"]
    error = assert_raises(P::InvalidCatalog) { verify_document(document) }
    assert_includes error.message, "are not registered by"

    document = duplicate_catalog
    document.dig("features", 0)["neutral_example_id"] = "another_feature_example"
    error = assert_raises(P::InvalidCatalog) { verify_document(document) }
    assert_includes error.message, "does not reference its own neutral example"
  end

  def test_related_defect_ids_must_exist_and_unknown_rejected
    document = duplicate_catalog
    document.dig("features", 0)["related_defect_ids"] = ["RF-DEF-9999"]
    error = assert_raises(P::InvalidCatalog) { verify_document(document) }
    assert_includes error.message, "unknown related defect ids: RF-DEF-9999"
  end

  def test_execute_mode_requires_exactly_one_passing_test_run_and_rejects_failures_or_timeouts
    passing = lambda do |command, _root, _timeout|
      assert_includes command.join(" "), "test/priority_defect_features_test.rb"
      assert_includes command.join(" "), "--name"
      ["Run options: --seed 1\n1 runs, 5 assertions, 0 failures, 0 errors, 0 skips\n", "", FakeStatus.new(0)]
    end
    report = verify_document(catalog_document, execute: true, command_runner: passing)
    execution = report.fetch("independent_test_execution")
    assert_equal "executed", execution.fetch("status")
    assert_equal 10, execution.fetch("passed")
    assert_equal 0, execution.fetch("failed")
    assert_equal 10, execution.fetch("tests").length
    assert execution.fetch("tests").all? { |row| row["status"] == "passed" && row["runs"] == 1 }
    assert_match(/\A[0-9a-f]{64}\z/, execution.dig("tests", 0, "stdout_sha256"))

    failing = lambda do |_command, _root, _timeout|
      ["1 runs, 1 assertions, 1 failures, 0 errors, 0 skips\n", "", FakeStatus.new(1)]
    end
    error = assert_raises(P::InvalidCatalog) do
      verify_document(catalog_document, execute: true, command_runner: failing)
    end
    assert_includes error.message, "failed with exit 1"

    wrong_count = lambda do |_command, _root, _timeout|
      ["0 runs, 0 assertions, 0 failures, 0 errors, 0 skips\n", "", FakeStatus.new(0)]
    end
    error = assert_raises(P::InvalidCatalog) do
      verify_document(catalog_document, execute: true, command_runner: wrong_count)
    end
    assert_includes error.message, "did not report exactly 1 passing test run"

    timed_out = lambda do |_command, _root, _timeout|
      raise Timeout::Error, "simulated timeout"
    end
    error = assert_raises(P::InvalidCatalog) do
      verify_document(catalog_document, execute: true, command_runner: timed_out)
    end
    assert_includes error.message, "timed out"
  end

  def test_cli_help_verify_invalid_unknown_and_invalid_option_exit_codes
    help_out, help_err, help_status = Open3.capture3(RbConfig.ruby, TOOL, "--help", chdir: ROOT)
    assert_equal 0, help_status.exitstatus
    assert_includes help_out, "ruby tools/priority_defects.rb verify"
    assert_includes help_out, "--execute"
    assert_empty help_err

    out, err, status = Open3.capture3(
      RbConfig.ruby, TOOL, "verify", "--root", ROOT, "--now", "2026-12-15T12:00:00Z", chdir: ROOT
    )
    assert_equal 0, status.exitstatus, err
    report = JSON.parse(out)
    assert_equal "validated", report.fetch("status")
    assert_equal 10, report.dig("counts", "features")
    assert_equal 10, report.dig("counts", "defect_classes")
    assert_equal 6, report.dig("counts", "critical_defect_classes")

    _out, _err, unknown_status = Open3.capture3(RbConfig.ruby, TOOL, "bogus", chdir: ROOT)
    assert_equal 2, unknown_status.exitstatus

    _out, _err, now_status = Open3.capture3(
      RbConfig.ruby, TOOL, "verify", "--root", ROOT, "--now", "not-a-timestamp", chdir: ROOT
    )
    assert_equal 2, now_status.exitstatus

    Dir.mktmpdir("priority-defects-cli-") do |directory|
      invalid = File.join(directory, "catalog.json")
      File.write(invalid, JSON.generate("schema_version" => 2, "kind" => "rails_formal_priority_defect_catalog",
                                        "catalog_version" => "1.0.0", "features" => [], "neutral_examples" => []))
      invalid_out, invalid_err, invalid_status = Open3.capture3(
        RbConfig.ruby, TOOL, "verify", "--root", ROOT, "--catalog", invalid,
        "--now", "2026-12-15T12:00:00Z", chdir: ROOT
      )
      assert_equal 1, invalid_status.exitstatus
      assert_equal "invalid", JSON.parse(invalid_out).fetch("status")
      refute_empty invalid_err

      missing_keys_out, missing_keys_err, missing_keys_status = Open3.capture3(
        RbConfig.ruby, TOOL, "verify", "--root", ROOT,
        "--reviewer-keys", File.join(directory, "missing-keys.json"),
        "--now", "2026-12-15T12:00:00Z", chdir: ROOT
      )
      assert_equal 1, missing_keys_status.exitstatus
      assert_equal "invalid", JSON.parse(missing_keys_out).fetch("status")
      assert_includes missing_keys_err, "reviewer keys file not found"
    end
  end
end
