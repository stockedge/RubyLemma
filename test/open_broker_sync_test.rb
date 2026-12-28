# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require "fileutils"
require "sqlite3"
require_relative "../lib/rails_formal/open_broker_sync"

class OpenBrokerSyncTest < Minitest::Test
  UNKNOWN_FIELDS = %w[
    third_party_broker_internals
    unbounded_network_partitions
    os_scheduler_fairness
  ].freeze

  def assert_unknowns(report)
    UNKNOWN_FIELDS.each do |key|
      assert_equal "unknown", report[key], "missing unknown boundary #{key}"
      assert_equal "unknown", report.dig("unknowns", key), "missing unknowns map #{key}"
    end
  end

  def assert_proved_and_unknowns(report, dir)
    assert_equal "proved", report.dig("certificate", "status"), report.inspect
    assert_equal "proved", RailsFormal::GenAudit.verify(
      dir,
      "recheck_#{report['scenario']}.lean",
      File.read(File.join(dir, "open_broker_sync.lean"))
    )["status"]
    assert_unknowns(report)
  end

  def test_effectively_once_redelivery_over_real_tcp_sqlite_wal_and_os_processes
    Dir.mktmpdir do |dir|
      spec = { "scenario" => "broker_crash_redelivery_effectively_once",
               "message_id" => 11, "max_retries" => 2, "lease_ms" => 80 }
      runner = RailsFormal::OpenBrokerSync.new(spec)
      report = runner.run(dir)

      assert_equal "checked", report["status"], report.inspect
      assert_equal true, report["checked"]
      assert_equal "checked", report["model_status"] if report.key?("model_status")
      assert_proved_and_unknowns(report, dir)

      assert_equal "127.0.0.1", report["tcp_host"]
      assert_kind_of Integer, report["tcp_port"]
      assert_operator report["tcp_port"], :>, 0
      assert_equal report["tcp_port"], report["broker_port"]
      assert_kind_of Integer, report["broker_pid"]
      assert_operator report["broker_pid"], :>, 0
      refute_equal Process.pid, report["broker_pid"]

      assert_kind_of Integer, report["publisher_pid"]
      assert_operator report["publisher_pid"], :>, 0
      assert_equal 0, report["publisher_exit_code"]
      assert_equal 2, report["consumer_pids"].length
      assert report["consumer_pids"].all? { |pid| pid.is_a?(Integer) && pid.positive? }
      assert_equal [85, 0], report["consumer_exit_codes"]
      assert_equal 85, report["consumer1_exit_code"]
      assert_equal 0, report["consumer2_exit_code"]
      assert_equal 4, [report["broker_pid"], report["publisher_pid"], *report["consumer_pids"]].uniq.length
      assert_equal true, report["child_pids_distinct"]
      assert_equal true, report["first_consumer_crashed_before_ack"]

      assert_equal true, report.dig("consumer1", "crashed_before_ack")
      assert_equal true, report.dig("consumer1", "applied")
      assert_equal false, report.dig("consumer1", "duplicate_skipped")
      assert_nil report.dig("consumer1", "ack")
      assert_equal false, report.dig("consumer2", "applied")
      assert_equal true, report.dig("consumer2", "duplicate_skipped")
      assert_equal true, report.dig("consumer2", "ack", "ok")

      assert_equal 1, report["first_attempt"]
      assert_equal 2, report["second_attempt"]
      assert_equal true, report["redelivered"]
      assert_operator report["lease_expired_count"], :>=, 1
      assert_equal 1, report["consumer1"]["attempts"]
      assert_equal 2, report["consumer2"]["attempts"]
      assert_equal 1, report.dig("stats_after_consumer_crash", "in_flight")

      assert_equal 1, report["effects_applied"]
      assert_equal 1, report["orders_count"]
      assert_equal 1, report["inbox_count"]
      assert_equal 0, report["lost_count"]
      assert_equal true, report["duplicate_skipped"]
      assert_equal true, report["conservation"]

      stats = report["stats"]
      assert_equal 0, stats["ready"]
      assert_equal 0, stats["in_flight"]
      assert_equal 1, stats["acked"]
      assert_equal 0, stats["dlq"]
      assert_equal 1, stats["total_published"]
      assert_equal "wal", stats["journal_mode"]
      assert_equal true, report["broker_sqlite_wal"]
      assert_equal true, report["consumer_sqlite_wal"]

      broker_db = File.join(dir, "broker_queue.sqlite3")
      consumer_db = File.join(dir, "consumer_inbox.sqlite3")
      assert File.file?(broker_db)
      assert File.file?(consumer_db)
      assert File.file?(File.join(dir, "open_broker_sync.lean"))

      db = SQLite3::Database.new(broker_db)
      assert_equal "wal", db.get_first_value("PRAGMA journal_mode").to_s.downcase
      assert_equal [11, 2, "acked"], db.get_first_row("SELECT id, attempts, state FROM messages")
      db.close

      cdb = SQLite3::Database.new(consumer_db)
      assert_equal "wal", cdb.get_first_value("PRAGMA journal_mode").to_s.downcase
      assert_equal 1, cdb.get_first_value("SELECT COUNT(*) FROM inbox")
      assert_equal 1, cdb.get_first_value("SELECT COUNT(*) FROM orders")
      cdb.close

      consumer_script = File.read(File.join(dir, "consumer_child.rb"))
      assert_includes consumer_script, "exit! 85"
      assert_includes consumer_script, "INSERT OR IGNORE INTO inbox"
      durable_script = File.read(File.join(dir, "broker_durable_server.rb"))
      assert_includes durable_script, 'TCPServer.new("127.0.0.1", 0)'
      assert_includes durable_script, "PRAGMA journal_mode=WAL"
      assert_includes File.read(File.join(dir, "publisher_child.rb")), "TCPSocket.new"
      certificate = File.read(File.join(dir, "open_broker_sync.lean"))
      assert_includes certificate, "broker_plus_inbox_effectively_once"
      assert_includes certificate, "obEffectivelyOnceReport"
    end
  end

  def test_dlq_poison_routing_preserves_conservation_and_tampered_cert_rejected
    Dir.mktmpdir do |dir|
      spec = { "scenario" => "broker_dlq_poison_routing",
               "message_id" => 42, "max_retries" => 3, "lease_ms" => 80 }
      runner = RailsFormal::OpenBrokerSync.new(spec)
      report = runner.run(dir)

      assert_equal "checked", report["status"], report.inspect
      assert_equal true, report["checked"]
      assert_proved_and_unknowns(report, dir)

      assert_equal 42, report["message_id"]
      assert_equal 3, report["max_retries"]
      assert_equal [1, 2, 3], report["attempts_seen"]
      assert_equal %w[ready ready dlq], report["states_seen"]
      assert_equal %w[ready ready dlq], report["expected_states"]
      assert_equal [0, 0, 0], report["consumer_exit_codes"]
      assert_equal 3, report["consumer_pids"].uniq.length
      assert report["consumer_pids"].all? { |pid| pid.is_a?(Integer) && pid.positive? }
      assert_equal 0, report["publisher_exit_code"]
      assert_equal 0, report["broker_exit_code"]
      assert_equal true, report["post_fetch_empty"]

      assert_equal 0, report["ready"]
      assert_equal 0, report["in_flight"]
      assert_equal 0, report["acked"]
      assert_equal 1, report["dlq"]
      assert_equal 1, report["dlq_count"]
      assert_equal [42], report["dlq_ids"]
      assert_equal 1, report["total_published"]
      assert_equal 1, report["conservation_sum"]
      assert_equal true, report["conservation"]
      assert_equal "wal", report["stats"]["journal_mode"]

      db = SQLite3::Database.new(File.join(dir, "broker_queue.sqlite3"))
      assert_equal "wal", db.get_first_value("PRAGMA journal_mode").to_s.downcase
      assert_equal [42, 3, "dlq"], db.get_first_row("SELECT id, attempts, state FROM messages")
      db.close

      certificate = File.read(File.join(dir, "open_broker_sync.lean"))
      assert_includes certificate, "broker_max_retries_routes_to_dlq"
      assert_includes certificate, "broker_message_conservation"
      assert_includes certificate, "obDlqConcrete"

      tampered = JSON.parse(JSON.generate(report))
      tampered["stats"]["counts"]["dlq"] = 2
      tampered["total_published"] = 2
      cert = RailsFormal::GenAudit.verify(dir, "tampered_open_broker_sync.lean", runner.lean(tampered))
      refute_equal "proved", cert["status"], cert.inspect
      assert_equal "unknown", cert["status"], cert.inspect
    end
  end

  def test_durable_restart_recovery_from_sqlite_wal
    Dir.mktmpdir do |dir|
      spec = { "scenario" => "broker_durable_restart_recovery",
               "message_id" => 77, "max_retries" => 2, "lease_ms" => 80 }
      runner = RailsFormal::OpenBrokerSync.new(spec)
      report = runner.run(dir)

      assert_equal "checked", report["status"], report.inspect
      assert_equal true, report["checked"]
      assert_proved_and_unknowns(report, dir)

      assert_equal 2, report["broker_pids"].length
      assert_equal 2, report["broker_pids"].uniq.length
      refute_equal report["broker_pid"], report["restart_broker_pid"]
      assert_equal [0, 0], report["broker_exit_codes"]
      assert report["broker_ports"].all? { |port| port.is_a?(Integer) && port.positive? }

      assert_equal 1, report["queued_before_restart"]
      assert_equal 1, report["queued_after_restart"]
      assert_equal true, report["preserved"]
      assert_equal true, report["consumed_after_restart"]
      assert_equal 0, report["publisher_exit_code"]
      assert_equal 0, report["consumer_exit_code"]
      assert_equal true, report.dig("consumer_result", "applied")
      assert_equal 1, report.dig("consumer_result", "attempts")

      assert_equal true, report["sqlite_wal"]
      assert_equal true, report["wal_file_present"]
      assert_equal "wal", report["direct_db_after_shutdown"]["journal_mode"]
      assert_equal 1, report["direct_db_after_shutdown"]["ready_rows"]
      assert_equal "wal", report["pre_restart_stats"]["journal_mode"]
      assert_equal "wal", report["post_restart_stats"]["journal_mode"]
      assert_equal 1, report["pre_restart_stats"]["ready"]
      assert_equal 1, report["post_restart_stats"]["ready"]
      assert_equal 1, report["final_stats"]["acked"]
      assert_equal 0, report["final_stats"]["ready"]
      assert_equal 1, report["total_published"]
      assert_equal true, report["conservation"]
      assert_equal 1, report["consumer_orders_count"]
      assert_equal 1, report["consumer_inbox_count"]
      assert_equal true, report["consumer_sqlite_wal"]

      assert File.file?(File.join(dir, "broker_queue.sqlite3"))
      db = SQLite3::Database.new(File.join(dir, "broker_queue.sqlite3"))
      assert_equal "wal", db.get_first_value("PRAGMA journal_mode").to_s.downcase
      assert_equal [77, 1, "acked"], db.get_first_row("SELECT id, attempts, state FROM messages")
      db.close

      certificate = File.read(File.join(dir, "open_broker_sync.lean"))
      assert_includes certificate, "durable_crash_preserves"
      assert_includes certificate, "obRecoveryReport"
    end
  end

  def test_volatile_broker_crash_loses_message_counterexample
    Dir.mktmpdir do |dir|
      spec = { "scenario" => "volatile_broker_crash_loss",
               "message_id" => 5, "max_retries" => 2, "lease_ms" => 80 }
      runner = RailsFormal::OpenBrokerSync.new(spec)
      report = runner.run(dir)

      assert_equal "refuted", report["status"], report.inspect
      assert_equal true, report["refuted"]
      assert_equal true, report["counterexample"]
      assert_equal false, report["checked"]
      assert_proved_and_unknowns(report, dir)

      assert_equal 86, report["volatile_broker_exit_code"]
      assert_equal [86, 0], report["broker_exit_codes"]
      assert_equal 2, report["broker_ports"].length
      refute_equal report["volatile_broker_pid"], report["new_broker_pid"]
      assert_equal 0, report["publisher_exit_code"]
      assert_equal false, report["volatile_broker_durable"]
      assert_equal true, report["broker_db_absent"]
      assert_equal false, report["sqlite_wal"]
      refute File.exist?(File.join(dir, "broker_queue.sqlite3"))

      assert_equal 1, report["ready_before_crash"]
      assert_equal 0, report["ready_after_crash"]
      assert_equal 1, report["total_before_crash"]
      assert_equal 0, report["total_after_crash"]
      assert_equal 1, report["lost_count"]
      assert_equal true, report["message_lost"]
      assert_equal true, report["post_fetch_empty"]
      assert_equal false, report["pre_crash_stats"]["durable"]
      assert_equal "none", report["pre_crash_stats"]["journal_mode"]

      volatile_script = File.read(File.join(dir, "broker_volatile_server.rb"))
      assert_includes volatile_script, "exit! 86"
      assert_includes volatile_script, 'TCPServer.new("127.0.0.1", 0)'
      certificate = File.read(File.join(dir, "open_broker_sync.lean"))
      assert_includes certificate, "broker_crash_without_wal_loses_any"
      assert_includes certificate, "volatileBroker"
      assert_includes certificate, "obVolatileReport"
    end
  end

  def test_cli_exit_codes_for_bad_args_checked_and_refuted
    tool = File.expand_path("../tools/open_broker_sync.rb", __dir__)
    Dir.mktmpdir do |dir|
      out, err, status = Open3.capture3(RbConfig.ruby, tool)
      assert_equal 2, status.exitstatus, out + err
      assert_match(/usage/, err)

      bad_json = File.join(dir, "bad.json")
      File.binwrite(bad_json, "{not json")
      bad_out = File.join(dir, "bad_out")
      out, err, status = Open3.capture3(RbConfig.ruby, tool, bad_json, bad_out)
      assert_equal 2, status.exitstatus, out + err
      refute Dir.exist?(bad_out)

      unsupported = File.join(dir, "unsupported.json")
      File.binwrite(unsupported, JSON.generate("scenario" => "does_not_exist"))
      out, err, status = Open3.capture3(RbConfig.ruby, tool, unsupported, File.join(dir, "unsupported_out"))
      assert_equal 2, status.exitstatus, out + err

      missing = File.join(dir, "missing.json")
      out, err, status = Open3.capture3(RbConfig.ruby, tool, missing, File.join(dir, "missing_out"))
      assert_equal 2, status.exitstatus, out + err

      checked_spec = File.join(dir, "checked.json")
      File.binwrite(checked_spec, JSON.generate(
        "scenario" => "broker_durable_restart_recovery",
        "message_id" => 21, "max_retries" => 2, "lease_ms" => 80
      ))
      checked_out = File.join(dir, "checked_out")
      out, err, status = Open3.capture3(RbConfig.ruby, tool, checked_spec, checked_out)
      assert_equal 0, status.exitstatus, out + err
      assert File.file?(File.join(checked_out, "report.json"))
      assert File.file?(File.join(checked_out, "open_broker_sync.lean"))
      saved = JSON.parse(File.binread(File.join(checked_out, "report.json")))
      assert_equal "checked", saved["status"]
      assert_equal true, saved["checked"]
      assert_equal "proved", saved.dig("certificate", "status")
      assert_unknowns(saved)

      refuted_spec = File.join(dir, "refuted.json")
      File.binwrite(refuted_spec, JSON.generate(
        "scenario" => "volatile_broker_crash_loss",
        "message_id" => 22, "max_retries" => 2, "lease_ms" => 80
      ))
      refuted_out = File.join(dir, "refuted_out")
      out, err, status = Open3.capture3(RbConfig.ruby, tool, refuted_spec, refuted_out)
      assert_equal 1, status.exitstatus, out + err
      saved = JSON.parse(File.binread(File.join(refuted_out, "report.json")))
      assert_equal "refuted", saved["status"]
      assert_equal true, saved["counterexample"]
      assert_equal "proved", saved.dig("certificate", "status")
      assert_unknowns(saved)
    end
  end

  def test_unknown_boundary_constants_are_fixed
    UNKNOWN_FIELDS.each do |key|
      assert_equal "unknown", RailsFormal::OpenBrokerSync::UNKNOWNS.fetch(key)
    end
    assert_equal %w[
      broker_crash_redelivery_effectively_once
      broker_dlq_poison_routing
      broker_durable_restart_recovery
      volatile_broker_crash_loss
    ], RailsFormal::OpenBrokerSync::SCENARIOS
  end
end
