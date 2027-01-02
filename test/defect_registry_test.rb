# frozen_string_literal: true

require "minitest/autorun"
require "digest"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/defect_registry"

class DefectRegistryTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  REGISTRY_PATH = File.join(ROOT, "rails_formal/defects/registry.json")
  D = RailsFormal::DefectRegistry
  FakeStatus = Struct.new(:exitstatus) do
    def success?
      exitstatus.zero?
    end
  end

  def registry_document
    JSON.parse(File.read(REGISTRY_PATH, encoding: "utf-8"))
  end

  def duplicate_registry
    JSON.parse(JSON.generate(registry_document))
  end

  def test_committed_registry_validates_existing_replays_and_separates_synthetic_from_real
    report = D.verify(root: ROOT)
    assert_equal "validated", report.fetch("status")
    assert_equal "not_run", report.fetch("replay_execution")
    assert_equal({ "real_defect" => 1, "synthetic_mutation" => 1, "unverified" => 0, "total" => 2, "verified" => 2 },
                 report.fetch("counts"))
    assert_equal ["RF-DEF-0002"], report.fetch("real_defect_ids")
    assert_equal ["RF-DEF-0001"], report.fetch("synthetic_mutation_ids")
    assert_empty report.fetch("unverified_ids")
    assert report.fetch("defects").all? { |entry| entry.fetch("artifact_verified") == true }

    leave = report.fetch("defects").find { |entry| entry.fetch("id") == "RF-DEF-0001" }
    osem = report.fetch("defects").find { |entry| entry.fetch("id") == "RF-DEF-0002" }
    assert_equal "synthetic_mutation", leave.fetch("classification")
    assert_equal "neutral_artificial", leave.fetch("provenance_kind")
    assert_equal "real_defect", osem.fetch("classification")
    assert_equal "public_oss_source_revision", osem.fetch("provenance_kind")
    refute_includes report.fetch("real_defect_ids"), leave.fetch("id")
  end

  def test_classification_is_derived_independently_from_provenance
    document = duplicate_registry
    document.fetch("defects").first["classification"] = "real_defect"
    error = assert_raises(D::InvalidRegistry) { D.verify_document(root: ROOT, document: document) }
    assert_includes error.message, "disagrees with provenance-derived \"synthetic_mutation\""

    document = duplicate_registry
    document.fetch("defects").first["provenance"]["kind"] = "public_oss_source_revision"
    assert_raises(D::InvalidRegistry) { D.verify_document(root: ROOT, document: document) }

    document = duplicate_registry
    osem = document.fetch("defects").last
    osem["classification"] = "synthetic_mutation"
    error = assert_raises(D::InvalidRegistry) { D.verify_document(root: ROOT, document: document) }
    assert_includes error.message, "provenance-derived \"real_defect\""
  end

  def test_unverified_entries_are_never_counted_as_verified_or_real
    document = {
      "schema_version" => 1,
      "kind" => "rails_formal_defect_registry",
      "registry_version" => "1.0.0",
      "defects" => [{
        "id" => "RF-DEF-0009",
        "title" => "Unconfirmed report awaiting provenance",
        "classification" => "unverified",
        "provenance" => { "kind" => "unverified", "notes" => "No reproducible artifact yet." }
      }]
    }
    report = D.verify_document(root: ROOT, document: document)
    assert_equal "validated", report.fetch("status")
    assert_equal 1, report.dig("counts", "unverified")
    assert_equal 0, report.dig("counts", "verified")
    assert_empty report.fetch("real_defect_ids")
    assert_equal ["RF-DEF-0009"], report.fetch("unverified_ids")
    assert_equal false, report.fetch("defects").first.fetch("artifact_verified")
    assert_equal "unverified", report.fetch("defects").first.fetch("verification_status")
    assert_equal "not_run", report.dig("defects", 0, "replay", "status")
    requested = D.verify_document(root: ROOT, document: document, execute: true,
                                  command_runner: ->(*) { flunk "unexpected replay" })
    assert_equal "not_run", requested.fetch("replay_execution")
  end

  def test_incomplete_public_provenance_cannot_be_promoted_to_real_defect
    document = duplicate_registry
    document.fetch("defects").last.fetch("provenance").delete("file")
    error = assert_raises(D::InvalidRegistry) { D.verify_document(root: ROOT, document: document) }
    assert_includes error.message, "disagrees with provenance-derived \"unverified\""
  end

  def test_verified_defect_requires_all_bound_fields
    %w[counterexample_id artifact buggy_revision fixed_revision target_property expected_result
       input environment execution root_cause fix regression].each do |field|
      document = duplicate_registry
      document.fetch("defects").first.delete(field)
      error = assert_raises(D::InvalidRegistry) { D.verify_document(root: ROOT, document: document) }
      assert_includes error.message, "missing required fields"
    end
  end

  def test_artifact_trace_oracle_digests_are_recomputed
    document = duplicate_registry
    document.fetch("defects").first["artifact"]["sha256"] = "0" * 64
    assert_raises(D::InvalidRegistry) { D.verify_document(root: ROOT, document: document) }

    document = duplicate_registry
    document.fetch("defects").first.fetch("input")["trace_sha256"] = "1" * 64
    error = assert_raises(D::InvalidRegistry) { D.verify_document(root: ROOT, document: document) }
    assert_includes error.message, "input trace digest"

    document = duplicate_registry
    document.fetch("defects").first.fetch("buggy_revision")["oracle_sha256"] = "2" * 64
    error = assert_raises(D::InvalidRegistry) { D.verify_document(root: ROOT, document: document) }
    assert_includes error.message, "oracle digest does not match current script"

    document = duplicate_registry
    document.fetch("defects").first.fetch("regression")["reviewer"] = "someone-else"
    error = assert_raises(D::InvalidRegistry) { D.verify_document(root: ROOT, document: document) }
    assert_includes error.message, "regression reviewer does not match artifact"
  end

  def test_buggy_and_fixed_revisions_must_be_distinct_and_allowlisted
    document = duplicate_registry
    defect = document.fetch("defects").first
    defect.fetch("fixed_revision")["oracle_command"] = defect.fetch("buggy_revision").fetch("oracle_command").dup
    error = assert_raises(D::InvalidRegistry) { D.verify_document(root: ROOT, document: document) }
    assert_includes error.message, "mode mismatch"

    document = duplicate_registry
    defect = document.fetch("defects").first
    defect.fetch("buggy_revision")["oracle_command"] = ["python", "tools/rails_bug_replay_oracle.rb", "--mode", "buggy",
                                                        "--bug", "bug:leave_approval_stale_read_toctou"]
    error = assert_raises(D::InvalidRegistry) { D.verify_document(root: ROOT, document: document) }
    assert_includes error.message, "interpreter must be ruby"

    document = duplicate_registry
    defect = document.fetch("defects").first
    defect.fetch("buggy_revision")["oracle_command"] = ["ruby", "../outside.rb", "--mode", "buggy",
                                                        "--bug", "bug:leave_approval_stale_read_toctou"]
    error = assert_raises(D::InvalidRegistry) { D.verify_document(root: ROOT, document: document) }
    assert_includes error.message, "escapes repository root"
  end

  def test_public_fix_provenance_requires_an_upstream_commit
    document = duplicate_registry
    osem = document.fetch("defects").last
    osem["provenance"]["kind"] = "public_fix_commit"
    osem["provenance"]["fix_commit"] = nil
    assert_raises(D::InvalidRegistry) { D.verify_document(root: ROOT, document: document) }

    document = duplicate_registry
    osem = document.fetch("defects").last
    osem["provenance"]["kind"] = "public_fix_commit"
    osem["provenance"]["fix_commit"] = "a" * 40
    error = assert_raises(D::InvalidRegistry) { D.verify_document(root: ROOT, document: document) }
    assert_includes error.message, "requires a public fixed revision"
  end

  def test_duplicate_ids_and_counterexample_ids_are_rejected
    document = duplicate_registry
    document.fetch("defects").last["id"] = document.dig("defects", 0, "id")
    error = assert_raises(D::InvalidRegistry) { D.verify_document(root: ROOT, document: document) }
    assert_includes error.message, "duplicate defect id"

    document = duplicate_registry
    document.fetch("defects").last["counterexample_id"] = document.dig("defects", 0, "counterexample_id")
    error = assert_raises(D::InvalidRegistry) { D.verify_document(root: ROOT, document: document) }
    assert_includes error.message, "duplicate counterexample id"
  end

  def test_schema_rejects_unsupported_version_and_invalid_execution_status
    document = duplicate_registry
    document["schema_version"] = 2
    assert_raises(D::InvalidRegistry) { D.verify_document(root: ROOT, document: document) }

    document = duplicate_registry
    document.fetch("defects").first.fetch("execution")["recorded_fixed_status"] = "reproduced"
    assert_raises(D::InvalidRegistry) { D.verify_document(root: ROOT, document: document) }
  end

  def test_execute_mode_runs_both_oracles_and_checks_observations
    runner = lambda do |command, _root, _timeout|
      mode = command[command.index("--mode") + 1]
      property = command[command.index("--bug") + 1]
      artifact = JSON.parse(File.read(command.last, encoding: "utf-8"))
      output = if mode == "buggy"
        {
          "status" => "violation",
          "failure_signature" => property,
          "replay" => { "status" => "reproduced" },
          "trace" => { "actions" => artifact.dig("trace", "actions") }
        }
      else
        { "status" => "not_reproduced" }
      end
      [JSON.generate(output), "", FakeStatus.new(0)]
    end

    report = D.verify(root: ROOT, execute: true, command_runner: runner)
    assert_equal "executed", report.fetch("replay_execution")
    mixed = registry_document
    mixed.fetch("defects") << { "id" => "RF-DEF-0009", "title" => "Pending",
                               "classification" => "unverified", "provenance" => { "kind" => "unverified" } }
    partial = D.verify_document(root: ROOT, document: mixed, execute: true, command_runner: runner)
    assert_equal "partial", partial.fetch("replay_execution")
    assert report.fetch("defects").all? { |entry| entry.dig("replay", "status") == "passed" }
    assert_equal "violation", report.dig("defects", 0, "replay", "buggy", "status")
    assert_equal "not_reproduced", report.dig("defects", 1, "replay", "fixed", "status")

    bad_runner = lambda do |command, root, timeout|
      mode = command[command.index("--mode") + 1]
      if mode == "fixed"
        [JSON.generate("status" => "violation"), "", FakeStatus.new(0)]
      else
        runner.call(command, root, timeout)
      end
    end
    error = assert_raises(D::InvalidRegistry) { D.verify(root: ROOT, execute: true, command_runner: bad_runner) }
    assert_includes error.message, "fixed oracle did not prevent"
  end

  def test_cli_help_verify_and_error_exit_codes
    script = File.join(ROOT, "tools/defect_registry.rb")
    help_out, help_err, help_status = Open3.capture3(RbConfig.ruby, script, "--help", chdir: ROOT)
    assert_equal 0, help_status.exitstatus
    assert_includes help_out, "ruby tools/defect_registry.rb verify"
    assert_empty help_err

    out, err, status = Open3.capture3(RbConfig.ruby, script, "verify", "--root", ROOT, chdir: ROOT)
    assert_equal 0, status.exitstatus, err
    report = JSON.parse(out)
    assert_equal "validated", report.fetch("status")
    assert_equal 1, report.dig("counts", "real_defect")
    assert_equal 1, report.dig("counts", "synthetic_mutation")

    _out, _err, unknown_status = Open3.capture3(RbConfig.ruby, script, "bogus", chdir: ROOT)
    assert_equal 2, unknown_status.exitstatus

    Dir.mktmpdir("defect-registry-cli-") do |directory|
      invalid = File.join(directory, "registry.json")
      File.write(invalid, JSON.generate("schema_version" => 2, "kind" => "rails_formal_defect_registry",
                                       "registry_version" => "1.0.0", "defects" => []))
      invalid_out, invalid_err, invalid_status = Open3.capture3(
        RbConfig.ruby, script, "verify", "--root", ROOT, "--registry", invalid, chdir: ROOT
      )
      assert_equal 1, invalid_status.exitstatus
      assert_equal "invalid", JSON.parse(invalid_out).fetch("status")
      refute_empty invalid_err
    end
  end
end
