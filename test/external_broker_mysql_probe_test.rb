# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "open3"
require "rbconfig"
require "socket"
require "stringio"
require "tmpdir"
require_relative "../lib/rails_formal/external_broker_mysql_probe"

class ExternalBrokerMysqlProbeTest < Minitest::Test
  M = RailsFormal::ExternalBrokerMysqlProbe
  TOOL = File.expand_path("../tools/external_broker_mysql_probe.rb", __dir__)

  def assert_honest_blocked_boundaries(report)
    assert_equal "blocked_not_installed", report.fetch("live_mysql_server_execution"), report.inspect
    assert_equal "blocked_not_installed", report.fetch("live_redis_server_execution"), report.inspect
    assert_equal "blocked_not_installed", report.fetch("live_kafka_server_execution"), report.inspect
    assert_equal "blocked_not_installed", report.dig("unknowns", "live_mysql_server_execution")
    assert_equal "blocked_not_installed", report.dig("unknowns", "live_redis_server_execution")
    assert_equal "blocked_not_installed", report.dig("unknowns", "live_kafka_server_execution")
    assert_equal false, report.fetch("mysql_installed")
    assert_equal false, report.fetch("redis_installed")
    assert_equal false, report.fetch("kafka_installed")
    assert_equal false, report.fetch("docker_daemon_running")

    json = JSON.generate(report)
    refute_match(%r{C:[\\/]Users[\\/]}i, json, "report must not leak Windows user home paths")
    refute_match(%r{/(?:Users|home)/[^/\s"]+}, json, "report must not leak POSIX user home paths")
  end

  def assert_proved_certificate(report, dir)
    cert = report.fetch("certificate")
    assert_equal "proved", cert.fetch("status"), report.inspect
    filename = cert.fetch("file")
    assert_equal "external_broker_mysql_probe.lean", filename
    path = File.join(dir, filename)
    assert File.file?(path), "missing certificate file #{path}"
    source = File.read(path, encoding: "UTF-8")
    assert_includes source, "namespace ExternalBrokerMysqlSemantics"
    assert_includes source, "open ExternalBrokerMysqlSemantics"
    refute_match(/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/, source)
    source
  end

  def run_cli(spec = nil, raw: nil, args: nil)
    Dir.mktmpdir("w212_cli_") do |dir|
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

  def test_resp2_wire_codec_and_loopback_tcp_framing
    encoded_incrby = M.encode_resp2(%w[INCRBY counter 5])
    assert_equal "*3\r\n$6\r\nINCRBY\r\n$7\r\ncounter\r\n$1\r\n5\r\n".b, encoded_incrby

    encoded_set_nx = M.encode_resp2(%w[SET lock owner NX EX 5])
    assert_equal "*6\r\n$3\r\nSET\r\n$4\r\nlock\r\n$5\r\nowner\r\n$2\r\nNX\r\n$2\r\nEX\r\n$1\r\n5\r\n".b,
                 encoded_set_nx

    assert_equal "OK", M.read_resp2(StringIO.new("+OK\r\n"))
    assert_equal 42, M.read_resp2(StringIO.new(":42\r\n"))
    assert_equal "hello", M.read_resp2(StringIO.new("$5\r\nhello\r\n"))
    assert_nil M.read_resp2(StringIO.new("$-1\r\n"))
    assert_equal %w[GET counter], M.read_resp2(StringIO.new("*2\r\n$3\r\nGET\r\n$7\r\ncounter\r\n"))
    assert_nil M.read_resp2(StringIO.new("*-1\r\n"))

    err_reply = M.read_resp2(StringIO.new("-ERR unknown command\r\n"))
    assert_instance_of M::Resp2Error, err_reply
    assert_equal "ERR unknown command", err_reply.message

    M.with_loopback_resp2_server do |srv|
      assert_equal "loopback_resp2_protocol_probe", srv.protocol_engine
      sock = TCPSocket.new(srv.host, srv.port)
      begin
        frame, pong = M.send_resp2_command(sock, ["PING"])
        assert_equal "*1\r\n$4\r\nPING\r\n".b, frame
        assert_equal "PONG", pong

        _f, missing = M.send_resp2_command(sock, %w[GET absent_key])
        assert_nil missing

        _f, ok = M.send_resp2_command(sock, %w[SET lock owner_a NX EX 5])
        assert_equal "OK", ok

        _f, blocked = M.send_resp2_command(sock, %w[SET lock owner_b NX EX 5])
        assert_nil blocked

        _f, bad = M.send_resp2_command(sock, ["BOGUSCMD"])
        assert_instance_of M::Resp2Error, bad
      ensure
        sock.close unless sock.closed?
      end
    end
  end

  def test_all_five_scenarios_with_lean_certificates_and_honest_boundaries
    # 1. RESP2 atomic INCRBY conservation + SET NX EX mutual exclusion
    Dir.mktmpdir("w212_s1_") do |dir|
      report = M.run({ "scenario" => "resp2_atomic_incrby_and_set_nx_protocol_probe" }, dir)
      assert_equal "checked", report.fetch("status"), report.inspect
      assert_equal true, report.fetch("checked")
      assert_nil report["refuted"]
      assert_nil report["reason"]
      assert_equal "loopback_resp2_protocol_probe", report.fetch("protocol_engine")
      assert_equal true, report.fetch("resp2_wire_framing_verified")
      assert_equal "PONG", report.fetch("resp2_ping_reply")
      assert_equal 22, report.fetch("final_counter")
      assert_equal true, report.fetch("incrby_conserved")
      assert_equal true, report.fetch("lock_owner_1_granted")
      assert_equal false, report.fetch("lock_owner_2_granted")
      assert_equal "owner_1", report.fetch("lock_holder_before_ttl")
      assert_equal true, report.fetch("set_nx_mutual_exclusion_holds")
      assert_honest_blocked_boundaries(report)
      src = assert_proved_certificate(report, dir)
      assert_includes src, "redis_atomic_incrby_conserves_vs_get_set_lost_update"
      assert_includes src, "redis_set_nx_ex_mutual_exclusion_until_ttl"
      assert_includes src, "uninstalled_mysql_redis_kafka_remains_blocked_not_installed"
    end

    # 2. MySQL READ COMMITTED + Redis GET/SET lost-update & stale-owner counterexamples
    Dir.mktmpdir("w212_s2_") do |dir|
      report = M.run({ "scenario" => "mysql_read_committed_and_redis_get_set_counterexamples" }, dir)
      assert_equal "refuted", report.fetch("status"), report.inspect
      assert_equal false, report.fetch("checked")
      assert_equal true, report.fetch("refuted")
      assert_equal true, report.fetch("counterexample")
      assert_nil report["reason"]
      assert_equal "loopback_resp2_protocol_probe", report.fetch("protocol_engine")
      assert_equal 100, report.fetch("mysql_first_read")
      assert_equal 250, report.fetch("mysql_second_read")
      assert_equal true, report.fetch("mysql_nonrepeatable_read_observed")
      assert_equal 1, report.fetch("innodb_gap_initial_count")
      assert_equal 1, report.fetch("innodb_gap_locked_count")
      assert_equal 2, report.fetch("innodb_gap_unprotected_count")
      assert_equal true, report.fetch("innodb_gap_lock_blocked_phantom")
      assert_equal 17, report.fetch("redis_get_set_final_value")
      assert_equal 5, report.fetch("redis_get_set_lost_delta")
      assert_equal true, report.fetch("redis_get_set_lost_update_observed")
      assert_equal "owner_2", report.fetch("redis_post_ttl_active_lease_owner")
      assert_equal 100, report.fetch("redis_post_ttl_resource_value")
      assert_equal true, report.fetch("redis_stale_owner_overwrite_observed")
      assert_honest_blocked_boundaries(report)
      src = assert_proved_certificate(report, dir)
      assert_includes src, "mysql_read_committed_nonrepeatable_read_counterexample"
      assert_includes src, "mysql_innodb_gap_lock_prevents_phantom"
      assert_includes src, "redis_atomic_incrby_conserves_vs_get_set_lost_update"
      assert_includes src, "redis_set_nx_ex_mutual_exclusion_until_ttl"
    end

    # 3. Kafka single-partition monotonic offset + rebalance idempotent sink
    Dir.mktmpdir("w212_s3_") do |dir|
      report = M.run({ "scenario" => "kafka_partition_rebalance_idempotent_sink" }, dir)
      assert_equal "checked", report.fetch("status"), report.inspect
      assert_equal true, report.fetch("checked")
      assert_nil report["refuted"]
      assert_nil report["reason"]
      assert_equal [0, 1, 2], report.fetch("offsets")
      assert_equal true, report.fetch("offsets_strictly_monotonic")
      assert_equal 1, report.fetch("duplicate_deliveries_skipped")
      assert_equal 120, report.fetch("expected_unique_total")
      assert_equal 120, report.fetch("idempotent_sink_total")
      assert_equal true, report.fetch("at_most_once_enforced")
      assert_honest_blocked_boundaries(report)
      src = assert_proved_certificate(report, dir)
      assert_includes src, "kafka_partition_offset_monotonic_and_rebalance_requires_idempotency"
      assert_includes src, "uninstalled_mysql_redis_kafka_remains_blocked_not_installed"
    end

    # 4. Honest live MySQL / Redis / Kafka server check
    Dir.mktmpdir("w212_s4_") do |dir|
      report = M.run({ "scenario" => "external_mysql_redis_kafka_live_server_check" }, dir)
      assert_equal "unknown", report.fetch("status"), report.inspect
      assert_equal false, report.fetch("checked")
      assert_nil report["refuted"]
      assert_equal "external_servers_blocked_not_installed", report.fetch("reason")
      assert_equal "blocked_not_installed", report.fetch("blocked")
      assert_equal %w[mysql redis kafka], report.fetch("blocked_backends")
      assert_equal false, report.fetch("all_external_servers_live")
      assert_honest_blocked_boundaries(report)
      src = assert_proved_certificate(report, dir)
      assert_includes src, "uninstalled_mysql_redis_kafka_remains_blocked_not_installed"
    end

    # 5. Kafka rebalance unprotected duplicate counterexample
    Dir.mktmpdir("w212_s5_") do |dir|
      report = M.run({ "scenario" => "kafka_rebalance_unprotected_duplicate_counterexample" }, dir)
      assert_equal "refuted", report.fetch("status"), report.inspect
      assert_equal false, report.fetch("checked")
      assert_equal true, report.fetch("refuted")
      assert_equal true, report.fetch("counterexample")
      assert_nil report["reason"]
      assert_equal 1, report.fetch("duplicated_offset")
      assert_equal 120, report.fetch("expected_unique_total")
      assert_equal 160, report.fetch("raw_sink_total")
      assert_equal 40, report.fetch("overapplied_delta")
      assert_equal true, report.fetch("exact_once_violated")
      assert_honest_blocked_boundaries(report)
      src = assert_proved_certificate(report, dir)
      assert_includes src, "kafka_partition_offset_monotonic_and_rebalance_requires_idempotency"
    end
  end

  def test_path_redaction_strips_user_home_paths
    fake_win_home = ["C:", "Users", "alice", "secret", "config.yml"].join("\\")
    sample_win = "failed to open #{fake_win_home} and D:/work/file.txt"
    redacted_win = M.redact_local_paths(sample_win)
    refute_match(%r{C:[\\/]Users[\\/]}i, redacted_win)
    refute_match(%r{D:/work/file\.txt}, redacted_win)
    assert_includes redacted_win, "<redacted_path>"

    fake_posix_home = ["", "Users", "bob", ".config", "redis.conf"].join("/")
    fake_linux_home = ["", "home", "carol", "app"].join("/")
    sample_posix = "missing #{fake_posix_home} and #{fake_linux_home}"
    redacted_posix = M.redact_local_paths(sample_posix)
    refute_includes redacted_posix, fake_posix_home
    refute_includes redacted_posix, fake_linux_home
    assert_includes redacted_posix, "<redacted_path>"
  end

  def test_tampered_lean_certificate_is_rejected
    Dir.mktmpdir("w212_tamper_") do |dir|
      report = M.run({ "scenario" => "resp2_atomic_incrby_and_set_nx_protocol_probe" }, dir)
      assert_equal "proved", report.dig("certificate", "status")

      source = File.read(File.join(dir, report.dig("certificate", "file")), encoding: "UTF-8")
      assert_includes source, "def concreteFinalCounter : Int := (22 : Int)"
      tampered = source.sub("def concreteFinalCounter : Int := (22 : Int)", "def concreteFinalCounter : Int := (99 : Int)")
      refute_equal source, tampered
      cert = RailsFormal::GenAudit.verify(dir, "tampered_extdb.lean", tampered)
      assert_equal "unknown", cert.fetch("status"), cert.inspect

      model = M.new("scenario" => "resp2_atomic_incrby_and_set_nx_protocol_probe")
      fallback = model.lean({})
      assert_includes fallback, "theorem tamperedCertificateRejected : False"
      fallback_cert = RailsFormal::GenAudit.verify(dir, "tampered_fallback.lean", fallback)
      assert_equal "unknown", fallback_cert.fetch("status"), fallback_cert.inspect
    end
  end

  def test_cli_exit_codes_zero_one_and_two
    # Exit 0 on checked + proved
    run_cli({ "scenario" => "resp2_atomic_incrby_and_set_nx_protocol_probe" }) do |code, report, out, err, _dir|
      assert_equal 0, code, out + err
      assert report
      assert_equal "checked", report.fetch("status")
      assert_equal "proved", report.dig("certificate", "status")
      assert_equal "loopback_resp2_protocol_probe", report.fetch("protocol_engine")
      assert_honest_blocked_boundaries(report)
      assert_equal report, JSON.parse(out)
    end

    run_cli({ "scenario" => "kafka_partition_rebalance_idempotent_sink" }) do |code, report, out, err, _dir|
      assert_equal 0, code, out + err
      assert report
      assert_equal "checked", report.fetch("status")
      assert_equal "proved", report.dig("certificate", "status")
      assert_honest_blocked_boundaries(report)
    end

    # Exit 1 on refuted + proved
    run_cli({ "scenario" => "mysql_read_committed_and_redis_get_set_counterexamples" }) do |code, report, out, err, _dir|
      assert_equal 1, code, out + err
      assert report
      assert_equal "refuted", report.fetch("status")
      assert_equal "proved", report.dig("certificate", "status")
      assert_honest_blocked_boundaries(report)
    end

    run_cli({ "scenario" => "kafka_rebalance_unprotected_duplicate_counterexample" }) do |code, report, out, err, _dir|
      assert_equal 1, code, out + err
      assert report
      assert_equal "refuted", report.fetch("status")
      assert_equal "proved", report.dig("certificate", "status")
      assert_honest_blocked_boundaries(report)
    end

    # Exit 1 on unknown + proved
    run_cli({ "scenario" => "external_mysql_redis_kafka_live_server_check" }) do |code, report, out, err, _dir|
      assert_equal 1, code, out + err
      assert report
      assert_equal "unknown", report.fetch("status")
      assert_equal "external_servers_blocked_not_installed", report.fetch("reason")
      assert_equal "proved", report.dig("certificate", "status")
      assert_honest_blocked_boundaries(report)
    end

    # Exit 2 on bad args / invalid JSON / unsupported scenario
    run_cli(args: []) do |code, report, _out, err, _dir|
      assert_equal 2, code
      assert_nil report
      assert_includes err, "usage:"
    end

    run_cli(raw: "{not valid json") do |code, report, _out, err, _dir|
      assert_equal 2, code
      assert_nil report
      assert_equal "invalid", JSON.parse(err).fetch("status")
    end

    run_cli({ "scenario" => "nonexistent_scenario" }) do |code, report, _out, err, _dir|
      assert_equal 2, code
      assert_nil report
      assert_equal "invalid", JSON.parse(err).fetch("status")
    end
  end
end
