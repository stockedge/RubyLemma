#!/usr/bin/env ruby
# Validates a local distribution-history receipt and its fixed evidence files.
# This program parses JSON and hashes files only; it never invokes subprocesses.
require "digest"
require "json"
require "pathname"

module DistributionHistoryReceipt
  SCHEMA = "rails-formal.distribution-history-receipt/v1"
  REVISION = /\A[0-9a-f]{40}\z/
  SHA256 = /\A[0-9a-f]{64}\z/
  DIAGNOSES = {
    "first" => ["1.0.0", :old],
    "second" => ["2.0.0", :new],
    "restored" => ["1.0.0", :old]
  }.freeze
  OPERATIONS = %w[install upgrade rollback].freeze
  ARTIFACTS = %w[
    install.json upgrade.json rollback.json
    first.json first-state.json first-files second.json second-state.json second-files
    restored.json restored-state.json restored-files before negative-files negative.err negative.out
    interfaces.log commands.log runtime.log revisions
    install/versions/1.0.0/manifest.json install/versions/2.0.0/manifest.json
  ].freeze

  module_function

  def fail!(message)
    raise ArgumentError, message
  end

  def artifact_path(root, name)
    fail!("unknown artifact #{name.inspect}") unless ARTIFACTS.include?(name)
    path = Pathname.new(root).join(name)
    fail!("artifact missing: #{name}") unless path.file?
    fail!("symbolic link artifact rejected: #{name}") if path.symlink?
    path
  end

  def json_file(root, name)
    JSON.parse(artifact_path(root, name).read)
  rescue JSON::ParserError => error
    fail!("invalid JSON #{name}: #{error.message}")
  end

  def validate!(receipt_path)
    receipt_file = Pathname.new(receipt_path).expand_path
    fail!("receipt missing") unless receipt_file.file?
    receipt = JSON.parse(receipt_file.read)
    fail!("unsupported receipt schema") unless receipt["schema"] == SCHEMA
    fail!("issue linkage mismatch") unless receipt["issues"] == [84, 212] && receipt["work_ids"] == %w[OPS4.C2 OPS4.C3]
    revisions = receipt.fetch("revisions")
    old_revision = revisions.fetch("old")
    new_revision = revisions.fetch("new")
    fail!("invalid revision binding") unless REVISION.match?(old_revision) && REVISION.match?(new_revision) && old_revision != new_revision

    operations = receipt.fetch("operations")
    fail!("operation evidence mismatch") unless OPERATIONS.all? { |name| operations[name] == "#{name}.json" }
    operation_reports = OPERATIONS.to_h { |name| [name, json_file(receipt_file.dirname, operations.fetch(name))] }
    install_report = operation_reports.fetch("install")
    fail!("install report mismatch") unless install_report["kind"] == "rails_formal_gap_212_install_report" && install_report["status"] == "installed" && install_report["action"] == "install" && install_report["package_version"] == "1.0.0" && install_report["offline"] == true && install_report["network_used"] == false
    upgrade_report = operation_reports.fetch("upgrade")
    fail!("upgrade report mismatch") unless upgrade_report["kind"] == "rails_formal_gap_212_upgrade_report" && upgrade_report["status"] == "upgraded" && upgrade_report["upgraded"] == true && upgrade_report["from_version"] == "1.0.0" && upgrade_report["package_version"] == "2.0.0" && upgrade_report["offline"] == true
    rollback_report = operation_reports.fetch("rollback")
    fail!("rollback report mismatch") unless rollback_report["kind"] == "rails_formal_gap_212_rollback_report" && rollback_report["status"] == "rolled_back" && rollback_report["from_version"] == "2.0.0" && rollback_report["to_version"] == "1.0.0"
    diagnoses = receipt.fetch("diagnoses")
    fail!("diagnosis count mismatch") unless diagnoses.map { |row| row.fetch("name") } == DIAGNOSES.keys
    diagnoses.each do |row|
      name = row.fetch("name")
      version, revision_key = DIAGNOSES.fetch(name)
      expected_revision = revisions.fetch(revision_key.to_s)
      fail!("diagnosis binding mismatch: #{name}") unless row.fetch("version") == version && row.fetch("source_revision") == expected_revision
      fail!("diagnosis artifact mismatch: #{name}") unless row.fetch("report") == "#{name}.json" && row.fetch("state") == "#{name}-state.json" && row.fetch("target_snapshot") == "#{name}-files"
      fail!("target snapshot mismatch: #{name}") unless Digest::SHA256.file(artifact_path(receipt_file.dirname, row.fetch("target_snapshot"))) == Digest::SHA256.file(artifact_path(receipt_file.dirname, "before"))

      report = json_file(receipt_file.dirname, row.fetch("report"))
      state = json_file(receipt_file.dirname, row.fetch("state"))
      fail!("diagnosis did not pass: #{name}") unless report.fetch("status") == "passed" && report.fetch("package_version") == version
      fail!("installed version mismatch: #{name}") unless state.fetch("current_version") == version
      fail!("target mutation: #{name}") unless %w[unchanged git_state_unchanged database_unchanged].all? { |key| report.dig("target", key) == true }
      fail!("Git evidence missing: #{name}") unless report.dig("target", "git_state_before", "git_repository") == true
      fail!("database evidence missing: #{name}") unless report.dig("target", "database_files_before").any? { |item| item["path"] == "db/test.sqlite3" }
      fail!("offline guard evidence missing: #{name}") unless report.dig("network", "guard_installed") == true && report.dig("network", "connections_attempted") == 0
    end

    ["old", "new"].each do |revision_key|
      version = revision_key == "old" ? "1.0.0" : "2.0.0"
      manifest = json_file(receipt_file.dirname, "install/versions/#{version}/manifest.json")
      fail!("package manifest revision mismatch: #{revision_key}") unless manifest.dig("package", "source_commit") == revisions.fetch(revision_key)
    end

    target = receipt.fetch("target")
    fail!("target invariants not established") unless target.values_at("unchanged", "git_unchanged", "database_unchanged").all?(true) && target["before_snapshot"] == "before"
    fail!("target changed in negative case") unless Digest::SHA256.file(artifact_path(receipt_file.dirname, "before")) == Digest::SHA256.file(artifact_path(receipt_file.dirname, "negative-files"))

    offline = receipt.fetch("offline")
    recorded_attempts = diagnoses.sum do |row|
      json_file(receipt_file.dirname, row.fetch("report")).dig("network", "connections_attempted")
    end
    fail!("offline evidence mismatch") unless offline["isolated_network_namespace"] == true && offline["guard_reported_connection_attempts"] == recorded_attempts && recorded_attempts == 0 && offline["interfaces_artifact"] == "interfaces.log" && offline["command_log"] == "commands.log"
    interfaces = artifact_path(receipt_file.dirname, "interfaces.log").read
    fail!("unexpected network interface evidence") unless interfaces.lines.drop(2).filter_map { |line| line.split.first }.sort == ["lo:"]
    fail!("offline CLI evidence missing") unless artifact_path(receipt_file.dirname, "commands.log").read.include?("--offline")

    rejection = receipt.fetch("expected_rejection")
    fail!("rejection evidence mismatch") unless rejection["package"] == "broken" && rejection["stderr_artifact"] == "negative.err" && rejection["target_snapshot"] == "negative-files" && rejection["required_markers"] == %w[checkout_only.rb LoadError]
    stderr = artifact_path(receipt_file.dirname, rejection.fetch("stderr_artifact")).read
    fail!("expected package rejection missing") unless rejection.fetch("required_markers").all? { |marker| stderr.include?(marker) }

    policy = receipt.fetch("policy")
    fail!("policy fields must remain false") unless policy == { "approval" => false, "close_allowed" => false, "arbitrary_command_execution" => false }
    hashes = receipt.fetch("artifacts")
    fail!("artifact set mismatch") unless hashes.keys.sort == ARTIFACTS.sort
    hashes.each do |name, expected|
      fail!("invalid artifact digest: #{name}") unless SHA256.match?(expected)
      actual = Digest::SHA256.file(artifact_path(receipt_file.dirname, name)).hexdigest
      fail!("artifact digest mismatch: #{name}") unless actual == expected
    end
    true
  rescue JSON::ParserError => error
    fail!("invalid receipt JSON: #{error.message}")
  rescue KeyError, TypeError, NoMethodError => error
    fail!("malformed receipt: #{error.message}")
  end
end

if $PROGRAM_NAME == __FILE__
  if ARGV.length != 1
    warn "usage: ruby tools/validate_distribution_history_receipt.rb RECEIPT.json"
    exit 2
  end
  begin
    DistributionHistoryReceipt.validate!(ARGV.fetch(0))
    puts "distribution history receipt valid"
  rescue ArgumentError, SystemCallError => error
    warn "invalid distribution history receipt: #{error.message}"
    exit 1
  end
end
