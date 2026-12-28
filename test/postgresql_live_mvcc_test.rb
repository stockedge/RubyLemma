# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/postgresql_live_mvcc"

class PostgresqlLiveMvccTest < Minitest::Test
  M = RailsFormal::PostgresqlLiveMvcc
  TOOL = File.expand_path("../tools/postgresql_live_mvcc.rb", __dir__)

  def assert_live_pg18_boundaries(report)
    assert_equal "executed_live_postgresql_18", report.fetch("live_postgresql_server_execution"),
                 report.inspect
    assert_equal "blocked_not_installed", report.fetch("live_mysql_server_execution"),
                 report.inspect
    assert_equal "blocked_not_installed", report.fetch("live_redis_kafka_server_execution"),
                 report.inspect
    assert_equal "executed_live_postgresql_18", report.dig("unknowns", "live_postgresql_server_execution")
    assert_equal "blocked_not_installed", report.dig("unknowns", "live_mysql_server_execution")
    assert_equal "blocked_not_installed", report.dig("unknowns", "live_redis_kafka_server_execution")
    assert_match(/\APostgreSQL 18\./, report.fetch("pg_version").to_s)
    assert_match(/\A18\./, report.fetch("server_version").to_s)
    json = JSON.generate(report)
    refute_match(%r{C:[\\/]Users[\\/]}i, json, "report must not leak user home paths")
  end

  def assert_proved_certificate(report, dir)
    certificate = report.fetch("certificate")
    assert_equal "proved", certificate.fetch("status"), report.inspect
    filename = certificate.fetch("file")
    assert_equal "postgresql_live_mvcc.lean", filename
    path = File.join(dir, filename)
    assert File.file?(path), "missing certificate file #{path}"
    source = File.read(path, encoding: "UTF-8")
    assert_includes source, "namespace PostgresqlLiveMvcc"
    assert_includes source, "open PostgresqlLiveMvcc"
    refute_match(/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/, source)
  end

  def run_cli(spec = nil, raw: nil, args: nil)
    Dir.mktmpdir("w207_cli_") do |dir|
      spec_path = File.join(dir, "scenario.json")
      out_dir = File.join(dir, "out")
      if !raw.nil? || !spec.nil?
        File.binwrite(spec_path, raw.nil? ? JSON.generate(spec) : raw)
      end
      command_args = args || [spec_path, out_dir]
      out, err, status = Open3.capture3(RbConfig.ruby, TOOL, *command_args)
      report_path = File.join(out_dir, "report.json")
      report = File.file?(report_path) ? JSON.parse(File.read(report_path, encoding: "UTF-8")) : nil
      yield status.exitstatus, report, out, err, out_dir
    end
  end

  def test_all_five_scenarios_on_real_live_postgresql_18_7_and_zero_leaks
    M.with_ephemeral_pg do |cluster|
      assert_match(/\APostgreSQL 18\./, cluster.pg_version)
      assert_match(/\A18\./, cluster.server_version)

      # 1. REPEATABLE READ write skew witness
      Dir.mktmpdir("w207_rr_") do |dir|
        report = M.run({ "scenario" => "pg_repeatable_read_write_skew_witness" }, dir, cluster: cluster)
        assert_equal "refuted", report.fetch("status"), report.inspect
        assert_equal false, report.fetch("checked")
        assert_equal true, report.fetch("refuted")
        assert_equal true, report.fetch("counterexample")
        assert_nil report["reason"]
        assert_live_pg18_boundaries(report)
        assert_proved_certificate(report, dir)

        assert_equal "repeatable read", report.fetch("isolation_level_t1")
        assert_equal "repeatable read", report.fetch("isolation_level_t2")
        assert_equal 2, report.fetch("initial_on_call_count")
        assert_equal 2, report.fetch("t1_read_on_call_count")
        assert_equal 2, report.fetch("t2_read_on_call_count")
        assert_equal true, report.fetch("t1_committed")
        assert_equal true, report.fetch("t2_committed")
        assert_equal 0, report.fetch("final_on_call_count")
        assert_equal [["alice", false], ["bob", false]], report.fetch("final_doctors")
        assert_equal true, report.fetch("invariant_holds_initial")
        assert_equal false, report.fetch("invariant_holds_final")
        assert_equal true, report.fetch("invariant_violated")
        assert_equal true, report.fetch("write_skew_witness")

        cert_src = File.read(File.join(dir, report.dig("certificate", "file")), encoding: "UTF-8")
        assert_includes cert_src, "pg_repeatable_read_write_skew_counterexample"
      end

      # 2. SERIALIZABLE SSI blocks write skew with real SQLSTATE 40001
      Dir.mktmpdir("w207_ssi_") do |dir|
        report = M.run({ "scenario" => "pg_serializable_ssi_prevents_write_skew" }, dir, cluster: cluster)
        assert_equal "checked", report.fetch("status"), report.inspect
        assert_equal true, report.fetch("checked")
        assert_nil report["refuted"]
        assert_nil report["reason"]
        assert_live_pg18_boundaries(report)
        assert_proved_certificate(report, dir)

        assert_equal "serializable", report.fetch("isolation_level_t1")
        assert_equal "serializable", report.fetch("isolation_level_t2")
        assert_equal 2, report.fetch("initial_on_call_count")
        assert_equal true, report.fetch("t1_committed")
        assert_equal false, report.fetch("t2_committed")
        assert_equal true, report.fetch("t2_aborted_ssi")
        assert_equal "PG::TRSerializationFailure", report.fetch("ssi_error_class")
        assert_equal "40001", report.fetch("ssi_sqlstate")
        assert_equal 1, report.fetch("final_on_call_count")
        assert_equal [["alice", false], ["bob", true]], report.fetch("final_doctors")
        assert_equal true, report.fetch("invariant_preserved")

        cert_src = File.read(File.join(dir, report.dig("certificate", "file")), encoding: "UTF-8")
        assert_includes cert_src, "pg_serializable_ssi_blocks_write_skew"
      end

      # 3. Rails 8 ActiveRecord FOR UPDATE + SAVEPOINT / ROLLBACK TO SAVEPOINT
      Dir.mktmpdir("w207_ar_") do |dir|
        report = M.run({ "scenario" => "pg_for_update_and_ar_savepoint" }, dir, cluster: cluster)
        assert_equal "checked", report.fetch("status"), report.inspect
        assert_equal true, report.fetch("checked")
        assert_nil report["refuted"]
        assert_nil report["reason"]
        assert_live_pg18_boundaries(report)
        assert_proved_certificate(report, dir)

        assert_match(/\A8\./, report.fetch("active_record_version"))
        assert_equal "PostgreSQL", report.fetch("active_record_adapter")
        assert_match(/\APostgreSQL 18\./, report.fetch("ar_pg_version"))
        assert_equal 70, report.fetch("t2_observed_src_after_t1_lock")
        assert_equal 45, report.fetch("final_src")
        assert_equal 75, report.fetch("final_dst")
        assert_equal 120, report.fetch("final_total_balance")
        assert_equal true, report.fetch("for_update_sql_observed")
        assert_equal true, report.fetch("for_update_serialized")
        assert_equal true, report.fetch("savepoint_sql_observed")
        assert_equal true, report.fetch("rollback_to_savepoint_sql_observed")
        assert_equal [["outer_before", 100], ["outer_after", 200]], report.fetch("outer_audit_rows")
        assert_equal [100, 200], report.fetch("outer_audit_amounts")
        assert_equal true, report.fetch("inner_rollback_discarded")
        assert_equal true, report.fetch("savepoint_preserved_outer")

        cert_src = File.read(File.join(dir, report.dig("certificate", "file")), encoding: "UTF-8")
        assert_includes cert_src, "pg_select_for_update_row_lock_prevents_lost_update"
        assert_includes cert_src, "pg_savepoint_rollback_preserves_outer_tx"
      end

      # 4. CHECK (amount >= 0) constraint + BEFORE INSERT PL/pgSQL trigger
      Dir.mktmpdir("w207_chk_") do |dir|
        report = M.run({ "scenario" => "pg_check_constraint_and_trigger_guard" }, dir, cluster: cluster)
        assert_equal "checked", report.fetch("status"), report.inspect
        assert_equal true, report.fetch("checked")
        assert_nil report["refuted"]
        assert_nil report["reason"]
        assert_live_pg18_boundaries(report)
        assert_proved_certificate(report, dir)

        assert_equal true, report.fetch("check_rejected")
        assert_equal "PG::CheckViolation", report.fetch("check_error_class")
        assert_equal "23514", report.fetch("check_sqlstate")
        assert_equal true, report.fetch("trigger_rejected")
        assert_equal "PG::RaiseException", report.fetch("trigger_error_class")
        assert_equal "P0001", report.fetch("trigger_sqlstate")
        assert_equal [50], report.fetch("check_table_amounts")
        assert_equal [50], report.fetch("trigger_table_amounts")
        assert_equal true, report.fetch("all_amounts_nonneg")

        cert_src = File.read(File.join(dir, report.dig("certificate", "file")), encoding: "UTF-8")
        assert_includes cert_src, "pg_check_constraint_and_trigger_enforces_nonneg"
      end

      # 5. Honest uninstalled MySQL / Redis / Kafka status alongside live PG 18
      Dir.mktmpdir("w207_ext_") do |dir|
        report = M.run({ "scenario" => "external_mysql_redis_not_installed" }, dir, cluster: cluster)
        assert_equal "unknown", report.fetch("status"), report.inspect
        assert_equal false, report.fetch("checked")
        assert_nil report["refuted"]
        assert_equal "blocked_not_installed", report.fetch("reason")
        assert_equal "blocked_not_installed", report.fetch("blocked")
        assert_equal true, report.fetch("postgresql_18_live")
        assert_equal false, report.fetch("mysql_installed")
        assert_equal false, report.fetch("redis_installed")
        assert_equal false, report.fetch("kafka_installed")
        assert_equal %w[mysql redis kafka], report.fetch("blocked_backends")
        assert_live_pg18_boundaries(report)
        assert_proved_certificate(report, dir)

        cert_src = File.read(File.join(dir, report.dig("certificate", "file")), encoding: "UTF-8")
        assert_includes cert_src, "uninstalled_mysql_redis_kafka_remains_blocked_or_unknown"
      end
    end

    assert_empty M.running_w207_pg_processes, "ephemeral PostgreSQL 18 cluster leaked a process"
  end

  def test_missing_pg18_binary_reports_blocked_not_installed_honestly
    Dir.mktmpdir("w207_missing_") do |dir|
      report = M.run(
        { "scenario" => "pg_serializable_ssi_prevents_write_skew" },
        dir,
        pg_bin_dir: "/nonexistent/postgresql/18/bin"
      )
      assert_equal "unknown", report.fetch("status"), report.inspect
      assert_equal false, report.fetch("checked")
      assert_equal "blocked_not_installed", report.fetch("reason")
      assert_equal "blocked_not_installed", report.fetch("live_postgresql_server_execution")
      assert_equal "blocked_not_installed", report.fetch("live_mysql_server_execution")
      assert_equal "blocked_not_installed", report.fetch("live_redis_kafka_server_execution")
      assert_nil report["pg_version"]
    end
  end

  def test_tampered_lean_certificate_is_rejected
    M.with_ephemeral_pg do |cluster|
      Dir.mktmpdir("w207_tamper_") do |dir|
        report = M.run({ "scenario" => "pg_serializable_ssi_prevents_write_skew" }, dir, cluster: cluster)
        assert_equal "proved", report.dig("certificate", "status")

        source = File.read(File.join(dir, report.dig("certificate", "file")), encoding: "UTF-8")
        assert_includes source, 'concreteSsiSqlstate : String := "40001"'
        tampered = source.sub('concreteSsiSqlstate : String := "40001"', 'concreteSsiSqlstate : String := "00000"')
        refute_equal source, tampered
        certificate = RailsFormal::GenAudit.verify(dir, "tampered_pg.lean", tampered)
        refute_equal "proved", certificate.fetch("status")
        assert_equal "unknown", certificate.fetch("status"), certificate.inspect

        model = M.new("scenario" => "pg_serializable_ssi_prevents_write_skew")
        fallback = model.lean({})
        assert_includes fallback, "theorem tamperedCertificateRejected : False"
        fallback_certificate = RailsFormal::GenAudit.verify(dir, "tampered_pg_fallback.lean", fallback)
        refute_equal "proved", fallback_certificate.fetch("status")
        assert_equal "unknown", fallback_certificate.fetch("status"), fallback_certificate.inspect
      end
    end

    assert_empty M.running_w207_pg_processes, "ephemeral PostgreSQL 18 cluster leaked a process"
  end

  def test_cli_exit_codes_and_zero_leftover_processes
    # Exit 0 for checked + proved
    run_cli({ "scenario" => "pg_serializable_ssi_prevents_write_skew" }) do |code, report, out, err, _out_dir|
      assert_equal 0, code, out + err
      assert report, "report.json missing"
      assert_equal "checked", report.fetch("status"), report.inspect
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_equal "40001", report.fetch("ssi_sqlstate")
      assert_live_pg18_boundaries(report)
      assert_equal report, JSON.parse(out)
    end

    # Exit 1 for refuted and unknown
    {
      "pg_repeatable_read_write_skew_witness" => "refuted",
      "external_mysql_redis_not_installed" => "unknown"
    }.each do |scenario, expected_status|
      run_cli({ "scenario" => scenario }) do |code, report, out, err, _out_dir|
        assert_equal 1, code, out + err
        assert report, "report.json missing"
        assert_equal expected_status, report.fetch("status"), report.inspect
        assert_equal "proved", report.dig("certificate", "status"), report.inspect
        assert_live_pg18_boundaries(report)
      end
    end

    # Exit 2 for bad arguments and invalid specs
    run_cli(args: []) do |code, report, _out, err, _out_dir|
      assert_equal 2, code, err
      assert_nil report
      assert_match(/usage:/, err)
    end

    run_cli(raw: "{bad json") do |code, report, _out, err, _out_dir|
      assert_equal 2, code, err
      assert_nil report
      assert_match(/invalid/, err)
    end

    run_cli({ "scenario" => "unsupported_pg_scenario" }) do |code, report, _out, err, _out_dir|
      assert_equal 2, code, err
      assert_nil report
      assert_match(/unsupported scenario/, err)
    end

    assert_empty M.running_w207_pg_processes, "CLI runs leaked a PostgreSQL 18 process"
  end
end
