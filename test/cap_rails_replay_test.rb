# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/cap_rails_replay"

class CapRailsReplayTest < Minitest::Test
  REPO_ROOT = File.expand_path("..", __dir__)
  CLI = File.join(REPO_ROOT, "tools", "cap_rails_replay.rb")

  UNKNOWN_KEYS = {
    "arbitrary_raw_sql_and_triggers" => "unknown",
    "external_db_engine_internals" => "unknown",
    "arbitrary_rails_plugins" => "unknown"
  }.freeze

  def with_scenario(doc)
    Dir.mktmpdir("cap-rails-replay-test-w178") do |dir|
      scenario = File.join(dir, "scenario.json")
      out = File.join(dir, "out")
      File.write(scenario, JSON.generate(doc), encoding: "UTF-8")
      yield scenario, out, dir
    end
  end

  def assert_unknown_boundaries(report)
    UNKNOWN_KEYS.each do |key, value|
      assert_equal value, report[key], "missing top-level explicit unknown #{key}"
      assert_equal value, report.dig("explicit_unknown", key), "missing nested explicit unknown #{key}"
    end
  end

  def assert_live_replay_common(report, expected_scenario)
    assert_equal "checked_proved", report["status"], report["reasons"].inspect
    assert_equal "W178", report["work_id"]
    assert_equal expected_scenario, report["scenario"]
    assert_equal "8.0.5.2", report["active_record_version"]
    assert_match(/\A8\.0\./, report["rails_version"])
    assert_equal "matched", report.dig("lean_comparison", "status")
    assert report.dig("lean_comparison", "checks").all? { |check| check["passed"] == true }
    assert_equal "proved", report.dig("certificate", "status")
    assert_equal true, report.dig("runtime", "database_disposable")
    assert_equal "wal", report.dig("runtime", "journal_mode")
    assert_equal "SQLite", report.dig("runtime", "adapter")
    assert_equal "2.6.0", report.dig("runtime", "sqlite3_gem_version")

    notifications = report.dig("runtime", "notifications")
    refute_nil notifications
    assert_equal "ActiveSupport::Notifications", notifications["subscriber"]
    assert_operator notifications["total_event_count"], :>, 0
    assert_operator notifications["sql_event_count"], :>, 0
    assert_unknown_boundaries(report)
  end

  def assert_certificate_verifies(report, out)
    path = File.join(out, "certificate.lean")
    assert File.file?(path), "certificate.lean was not generated"
    verified = RailsFormal::CapRailsReplay.verify_certificate(
      path,
      expected_sha256: report.dig("certificate", "sha256")
    )
    assert_equal "proved", verified["status"], verified["diagnostic"].to_s
    assert File.file?(File.join(out, "report.json"))
  end

  def test_callback_commit_order_live_replay_and_certificate
    with_scenario({ "scenario" => "callback_commit_order" }) do |scenario, out, _dir|
      report = RailsFormal::CapRailsReplay.analyze(scenario, out)
      assert_live_replay_common(report, "callback_commit_order")

      runtime = report.fetch("runtime")
      assert_equal "committed", runtime["outcome"]
      assert_equal %w[before_validation before_save after_commit], runtime["callbacks"]
      assert_equal true, runtime["saved"]
      assert_equal "alice@example.com", runtime["normalized_email"]
      assert_equal 0, runtime["rows_before"]
      assert_equal 1, runtime["rows_after"]
      assert_equal "alice@example.com", runtime.dig("row", "email")
      assert_equal "alpha", runtime.dig("row", "label")
      assert_equal 0, runtime.dig("row", "lock_version")
      assert_equal 1, runtime.dig("row", "save_stamp")
      assert_certificate_verifies(report, out)
    end
  end

  def test_validation_abort_live_replay_and_certificate
    with_scenario({ "scenario" => "validation_abort" }) do |scenario, out, _dir|
      report = RailsFormal::CapRailsReplay.analyze(scenario, out)
      assert_live_replay_common(report, "validation_abort")

      runtime = report.fetch("runtime")
      assert_equal "invalid", runtime["outcome"]
      assert_equal false, runtime["saved"]
      assert_equal %w[before_validation], runtime["callbacks"]
      refute_includes runtime["callbacks"], "before_save"
      refute_includes runtime["callbacks"], "after_commit"
      assert_equal 0, runtime["rows_before"]
      assert_equal 0, runtime["rows_after"]
      assert_equal "", runtime["normalized_email"]
      refute_empty runtime["validation_errors"]
      assert_nil runtime["row"]
      assert_certificate_verifies(report, out)
    end
  end

  def test_optimistic_lock_conflict_live_replay_and_certificate
    with_scenario({ "scenario" => "optimistic_lock_conflict" }) do |scenario, out, _dir|
      report = RailsFormal::CapRailsReplay.analyze(scenario, out)
      assert_live_replay_common(report, "optimistic_lock_conflict")

      runtime = report.fetch("runtime")
      assert_equal "staleObjectError", runtime["outcome"]
      assert_equal "committed", runtime["first_outcome"]
      assert_equal %w[before_validation before_save after_commit], runtime["first_callbacks"]
      assert_equal %w[before_validation before_save], runtime["second_callbacks"]
      assert_equal "ActiveRecord::StaleObjectError", runtime["second_exception_class"]
      assert_equal 0, runtime["initial_lock_version"]
      assert_equal 1, runtime["first_lock_version_after"]
      assert_equal 1, runtime["rows_before"]
      assert_equal 1, runtime["rows_after"]
      assert_equal "writer-one", runtime.dig("row", "label")
      assert_equal 1, runtime.dig("row", "lock_version")
      assert_equal 2, runtime.dig("row", "save_stamp")
      assert_certificate_verifies(report, out)
    end
  end

  def test_db_unique_violation_live_replay_and_certificate
    with_scenario({ "scenario" => "db_unique_violation" }) do |scenario, out, _dir|
      report = RailsFormal::CapRailsReplay.analyze(scenario, out)
      assert_live_replay_common(report, "db_unique_violation")

      runtime = report.fetch("runtime")
      assert_equal "recordNotUnique", runtime["outcome"]
      assert_equal "ActiveRecord::RecordNotUnique", runtime["exception_class"]
      assert_equal %w[before_validation before_save], runtime["callbacks"]
      refute_includes runtime["callbacks"], "after_commit"
      assert_equal "unique@example.com", runtime["normalized_duplicate_key"]
      assert_equal 1, runtime["rows_before"]
      assert_equal 1, runtime["rows_after"]
      assert_equal "seed", runtime.dig("row", "label")
      assert_equal "unique@example.com", runtime.dig("row", "email")
      assert_certificate_verifies(report, out)
    end
  end

  def test_transaction_rollback_isolation_live_replay_and_certificate
    with_scenario({ "scenario" => "transaction_rollback_isolation" }) do |scenario, out, _dir|
      report = RailsFormal::CapRailsReplay.analyze(scenario, out)
      assert_live_replay_common(report, "transaction_rollback_isolation")

      runtime = report.fetch("runtime")
      assert_equal "rolledBack", runtime["outcome"]
      assert_equal %w[before_validation before_save after_rollback], runtime["callbacks"]
      refute_includes runtime["callbacks"], "after_commit"
      assert_equal true, runtime["raised_active_record_rollback"]
      assert_equal 0, runtime["rows_before"]
      assert_equal 0, runtime["rows_after"]
      assert_equal 0, runtime["persisted_matching_rows"]
      assert_nil runtime["row"]
      transaction_events = runtime.dig("notifications", "transaction_events")
      assert transaction_events.any? { |event| event["outcome"] == "rollback" }
      assert_certificate_verifies(report, out)
    end
  end

  def test_raw_sql_trigger_fails_closed_as_unknown
    with_scenario({ "scenario" => "raw_sql_trigger" }) do |scenario, out, _dir|
      report = RailsFormal::CapRailsReplay.analyze(scenario, out)
      assert_equal "unknown", report["status"]
      assert_includes report["reasons"], "unmodeled_raw_sql_or_trigger"
      assert_equal "unknown", report.dig("certificate", "status")
      assert_nil report["runtime"]
      assert_unknown_boundaries(report)
      assert File.file?(File.join(out, "report.json"))
    end
  end

  def test_tampered_lean_certificate_is_rejected
    with_scenario({ "scenario" => "callback_commit_order" }) do |scenario, out, _dir|
      report = RailsFormal::CapRailsReplay.analyze(scenario, out)
      assert_equal "checked_proved", report["status"]

      certificate_path = File.join(out, "certificate.lean")
      original = File.read(certificate_path, encoding: "UTF-8")
      assert_includes original, "Outcome.committed"
      assert_equal "proved", RailsFormal::CapRailsReplay.verify_certificate(certificate_path)["status"]

      tampered = original.sub("Outcome.committed", "Outcome.invalid")
      refute_equal original, tampered
      File.write(certificate_path, tampered, encoding: "UTF-8")

      rejected = RailsFormal::CapRailsReplay.verify_certificate(certificate_path)
      assert_equal "unknown", rejected["status"]
      refute_nil rejected["diagnostic"]

      digest_rejected = RailsFormal::CapRailsReplay.verify_certificate(
        certificate_path,
        expected_sha256: report.dig("certificate", "sha256")
      )
      assert_equal "unknown", digest_rejected["status"]
      assert_equal "certificate_sha256_mismatch", digest_rejected["reason"]
    end
  end

  def test_cli_exit_codes_for_checked_proved_unknown_and_bad_args
    with_scenario({ "scenario" => "callback_commit_order" }) do |scenario, out, _dir|
      stdout, stderr, status = Open3.capture3(RbConfig.ruby, CLI, scenario, out)
      assert_equal 0, status.exitstatus, stderr
      report = JSON.parse(stdout)
      assert_equal "checked_proved", report["status"]
      assert_equal "proved", report.dig("certificate", "status")
      assert_unknown_boundaries(report)
      assert File.file?(File.join(out, "report.json"))
    end

    with_scenario({ "scenario" => "raw_sql_trigger" }) do |scenario, out, _dir|
      stdout, stderr, status = Open3.capture3(RbConfig.ruby, CLI, scenario, out)
      assert_equal 1, status.exitstatus, stderr
      report = JSON.parse(stdout)
      assert_equal "unknown", report["status"]
      assert_includes report["reasons"], "unmodeled_raw_sql_or_trigger"
      assert_unknown_boundaries(report)
    end

    _out, err, status = Open3.capture3(RbConfig.ruby, CLI)
    assert_equal 2, status.exitstatus
    refute_empty err

    _out2, _err2, status2 = Open3.capture3(RbConfig.ruby, CLI, "missing_scenario.json", "out")
    assert_equal 2, status2.exitstatus

    _out3, _err3, status3 = Open3.capture3(RbConfig.ruby, CLI, "a", "b", "c")
    assert_equal 2, status3.exitstatus

    with_scenario({}) do |scenario, out, _dir|
      _out4, _err4, status4 = Open3.capture3(RbConfig.ruby, CLI, scenario, out)
      assert_equal 2, status4.exitstatus
    end
  end
end
