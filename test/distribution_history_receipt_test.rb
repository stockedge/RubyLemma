require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "tmpdir"

require_relative "../tools/validate_distribution_history_receipt"

class DistributionHistoryReceiptTest < Minitest::Test
  TOOL = DistributionHistoryReceipt
  OLD = "a" * 40
  NEW = "b" * 40

  def setup
    @directory = Dir.mktmpdir("distribution-history-receipt-")
    @receipt_path = File.join(@directory, "receipt.json")
    @receipt = write_valid_receipt
  end

  def teardown
    FileUtils.remove_entry(@directory) if File.directory?(@directory)
  end

  def test_accepts_bound_local_receipt
    assert TOOL.validate!(@receipt_path)
  end

  def test_rejects_changed_artifact_bytes
    File.open(File.join(@directory, "negative.err"), "a") { |file| file.write("tampered\n") }
    assert_invalid("artifact digest mismatch")
  end

  def test_rejects_report_claiming_database_change_even_with_updated_digest
    report_path = File.join(@directory, "first.json")
    report = JSON.parse(File.read(report_path))
    report["target"]["database_unchanged"] = false
    File.write(report_path, JSON.generate(report))
    refresh_hash("first.json")
    assert_invalid("target mutation")
  end

  def test_rejects_revision_not_bound_to_package_manifest
    @receipt["revisions"]["old"] = "c" * 40
    @receipt["diagnoses"].each { |row| row["source_revision"] = "c" * 40 if %w[first restored].include?(row["name"]) }
    rewrite_receipt
    assert_invalid("package manifest revision mismatch")
  end

  def test_rejects_approval_or_arbitrary_execution_claim
    @receipt["policy"]["arbitrary_command_execution"] = true
    rewrite_receipt
    assert_invalid("policy fields must remain false")
  end

  def test_rejects_missing_expected_rejection_marker
    File.write(File.join(@directory, "negative.err"), "some other error\n")
    refresh_hash("negative.err")
    assert_invalid("expected package rejection missing")
  end

  def test_rejects_unlisted_artifact_path
    @receipt["artifacts"]["../../command"] = "0" * 64
    rewrite_receipt
    assert_invalid("artifact set mismatch")
  end

  private

  def write_valid_receipt
    TOOL::ARTIFACTS.each do |name|
      path = File.join(@directory, name)
      FileUtils.mkdir_p(File.dirname(path))
      File.write(path, "evidence: #{name}\n")
    end
    File.write(File.join(@directory, "interfaces.log"), "Inter-| Receive | Transmit\n face |bytes packets errs drop fifo frame compressed multicast|bytes packets errs drop fifo colls carrier compressed\nlo: 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0\n")
    File.write(File.join(@directory, "commands.log"), "0 ruby manager install --offline\n")
    File.write(File.join(@directory, "negative.err"), "checkout_only.rb LoadError\n")
    File.write(File.join(@directory, "before"), "same target snapshot\n")
    %w[first second restored].each { |name| File.write(File.join(@directory, "#{name}-files"), "same target snapshot\n") }
    File.write(File.join(@directory, "negative-files"), "same target snapshot\n")
    File.write(File.join(@directory, "install.json"), JSON.generate("kind" => "rails_formal_gap_212_install_report", "status" => "installed", "action" => "install", "package_version" => "1.0.0", "offline" => true, "network_used" => false))
    File.write(File.join(@directory, "upgrade.json"), JSON.generate("kind" => "rails_formal_gap_212_upgrade_report", "status" => "upgraded", "upgraded" => true, "from_version" => "1.0.0", "package_version" => "2.0.0", "offline" => true))
    File.write(File.join(@directory, "rollback.json"), JSON.generate("kind" => "rails_formal_gap_212_rollback_report", "status" => "rolled_back", "from_version" => "2.0.0", "to_version" => "1.0.0"))
    %w[1.0.0 2.0.0].each_with_index do |version, index|
      source = index.zero? ? OLD : NEW
      File.write(File.join(@directory, "install/versions/#{version}/manifest.json"), JSON.generate("package" => { "source_commit" => source }))
    end
    %w[first second restored].each do |name|
      version = name == "second" ? "2.0.0" : "1.0.0"
      report = {
        "status" => "passed", "package_version" => version,
        "target" => { "unchanged" => true, "git_state_unchanged" => true, "database_unchanged" => true,
          "git_state_before" => { "git_repository" => true }, "database_files_before" => [{ "path" => "db/test.sqlite3" }] },
        "network" => { "guard_installed" => true, "connections_attempted" => 0 }
      }
      File.write(File.join(@directory, "#{name}.json"), JSON.generate(report))
      File.write(File.join(@directory, "#{name}-state.json"), JSON.generate("current_version" => version))
    end
    revisions = { "old" => OLD, "new" => NEW }
    expected = { "first" => ["1.0.0", OLD], "second" => ["2.0.0", NEW], "restored" => ["1.0.0", OLD] }
    receipt = {
      "schema" => TOOL::SCHEMA, "issues" => [84, 212], "work_ids" => %w[OPS4.C2 OPS4.C3],
      "revisions" => revisions,
      "operations" => { "install" => "install.json", "upgrade" => "upgrade.json", "rollback" => "rollback.json" },
      "diagnoses" => expected.map { |name, (version, revision)| { "name" => name, "version" => version, "source_revision" => revision,
        "report" => "#{name}.json", "state" => "#{name}-state.json", "target_snapshot" => "#{name}-files" } },
      "target" => { "unchanged" => true, "git_unchanged" => true, "database_unchanged" => true, "before_snapshot" => "before" },
      "offline" => { "isolated_network_namespace" => true, "interfaces_artifact" => "interfaces.log", "command_log" => "commands.log", "guard_reported_connection_attempts" => 0 },
      "expected_rejection" => { "package" => "broken", "stderr_artifact" => "negative.err", "required_markers" => %w[checkout_only.rb LoadError], "target_snapshot" => "negative-files" },
      "policy" => { "approval" => false, "close_allowed" => false, "arbitrary_command_execution" => false },
      "artifacts" => {}
    }
    receipt["artifacts"] = TOOL::ARTIFACTS.to_h { |name| [name, Digest::SHA256.file(File.join(@directory, name)).hexdigest] }
    File.write(@receipt_path, JSON.pretty_generate(receipt))
    receipt
  end

  def refresh_hash(name)
    @receipt["artifacts"][name] = Digest::SHA256.file(File.join(@directory, name)).hexdigest
    rewrite_receipt
  end

  def rewrite_receipt
    File.write(@receipt_path, JSON.pretty_generate(@receipt))
  end

  def assert_invalid(fragment)
    error = assert_raises(ArgumentError) { TOOL.validate!(@receipt_path) }
    assert_includes error.message, fragment
  end
end
