# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "open3"
require "rbconfig"
require "sqlite3"
require "tmpdir"
require_relative "../lib/rails_formal/frontier_consensus_mvcc"

class FrontierConsensusMvccTest < Minitest::Test
  M = RailsFormal::FrontierConsensusMvcc
  TOOL = File.expand_path("../tools/frontier_consensus_mvcc.rb", __dir__)

  BOUNDARY_FIELDS = {
    "live_postgresql_server_execution" => "blocked_not_installed",
    "live_mysql_server_execution" => "blocked_not_installed",
    "live_redis_kafka_server_execution" => "blocked_not_installed",
    "asynchronous_liveness_flp" => "unknown",
    "byzantine_fault_tolerance" => "unknown"
  }.freeze

  def assert_boundaries(report)
    BOUNDARY_FIELDS.each do |key, expected|
      assert_equal expected, report[key],
                   "top-level boundary #{key} wrong: #{report.inspect}"
      assert_equal expected, report.dig("unknowns", key),
                   "nested boundary #{key} wrong: #{report.inspect}"
    end
  end

  def assert_proved_certificate(report, dir)
    certificate = report.fetch("certificate")
    assert_equal "proved", certificate.fetch("status"), report.inspect
    filename = certificate.fetch("file")
    assert_equal "frontier_consensus_mvcc.lean", filename
    path = File.join(dir, filename)
    assert File.file?(path), "missing certificate file #{path}"
    source = File.read(path, encoding: "UTF-8")
    assert_includes source, "namespace FrontierConsensusMvcc"
    assert_includes source, "open FrontierConsensusMvcc"
    refute_match(/\b(sorry|admit|axiom)\b/, source)
  end

  def sqlite_journal_mode(path)
    db = SQLite3::Database.new(path, readonly: true)
    db.get_first_value("PRAGMA journal_mode").to_s.downcase
  ensure
    db&.close
  end

  def run_cli(spec = nil, raw: nil, args: nil)
    Dir.mktmpdir("w196_cli_") do |dir|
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

  def test_multipaxos_multi_slot_under_tcp_delay
    Dir.mktmpdir("w196_paxos_") do |dir|
      report = M.run(
        { "scenario" => "multipaxos_multi_slot_under_tcp_delay", "delay_ms" => 2 },
        dir
      )
      assert_equal "checked", report.fetch("status"), report.inspect
      assert_equal true, report.fetch("checked")
      assert_nil report["refuted"]
      assert_nil report["reason"]
      assert_proved_certificate(report, dir)
      assert_boundaries(report)

      assert_equal "cruby", report.fetch("runtime")
      assert_equal "127.0.0.1", report.fetch("tcp_host")
      assert_equal 2, report.fetch("proxy_delay_ms")
      assert_equal 5, report.fetch("node_ports").size
      assert_equal 5, report.fetch("proxy_ports").size
      refute_equal report.fetch("node_ports"), report.fetch("proxy_ports")
      assert_equal [101, 202, 303], report.fetch("slot_values")
      assert_equal [11, 12, 13], report.fetch("slot_ballots")
      assert_equal true, report.fetch("all_slots_committed")
      assert_equal true, report.fetch("slot_values_distinct")
      assert_equal true, report.fetch("multi_slot_independent")

      results = report.fetch("slot_results")
      assert_equal [1, 2, 3], results.map { |row| row.fetch("slot") }
      results.each do |row|
        assert_equal row.fetch("proposed"), row.fetch("value")
        assert_operator row.fetch("prepare_quorum"), :>=, 3
        assert_operator row.fetch("accept_quorum"), :>=, 3
        assert_operator row.fetch("stored_quorum"), :>=, 3
      end
      assert_operator report.fetch("packets_forwarded"), :>=, 1
      assert_equal 0, report.fetch("packets_dropped")
      assert_operator report.fetch("elapsed_ms"), :>=, 0

      certificate = File.read(File.join(dir, report.dig("certificate", "file")), encoding: "UTF-8")
      assert_includes certificate, "theorem concreteMultiPaxosTcpDelay"
    end
  end

  def test_raft_snapshot_compaction_equivalence_in_sqlite_wal
    Dir.mktmpdir("w196_raft_") do |dir|
      report = M.run({ "scenario" => "raft_snapshot_compaction_equivalence" }, dir)
      assert_equal "checked", report.fetch("status"), report.inspect
      assert_equal true, report.fetch("checked")
      assert_nil report["refuted"]
      assert_nil report["reason"]
      assert_proved_certificate(report, dir)
      assert_boundaries(report)

      assert_equal "wal", report.fetch("wal_mode")
      assert_equal true, report.fetch("sqlite_wal_enabled")
      assert_equal [10, 20, 30], report.fetch("prefix")
      assert_equal [40, 50], report.fetch("suffix")
      assert_equal 3, report.fetch("last_included_index")
      assert_equal 1, report.fetch("last_included_term")
      assert_equal 60, report.fetch("snapshot_state_sum")
      assert_equal 150, report.fetch("full_replay")
      assert_equal 150, report.fetch("compacted_replay")
      assert_equal true, report.fetch("full_equals_compacted")
      assert_equal 2, report.fetch("remaining_log_rows")
      assert_equal 2, report.fetch("suffix_rows")
      assert_equal 150, report.fetch("stored_full")
      assert_equal 150, report.fetch("stored_compacted")

      path = File.join(dir, report.fetch("database_file"))
      assert File.file?(path)
      assert_equal "wal", sqlite_journal_mode(path)
      db = SQLite3::Database.new(path, readonly: true)
      begin
        assert_equal [[4, 1, 40], [5, 1, 50]],
                     db.execute("SELECT idx, term, op FROM raft_log ORDER BY idx")
        assert_equal [3, 1, 60],
                     db.get_first_row(
                       "SELECT last_included_index, last_included_term, state_sum " \
                       "FROM raft_snapshot WHERE id = 1"
                     )
      ensure
        db.close
      end

      certificate = File.read(File.join(dir, report.dig("certificate", "file")), encoding: "UTF-8")
      assert_includes certificate, "theorem concreteRaftSnapshotCompaction"
    end
  end

  def test_joint_consensus_reconfig_partition_safe_over_tcp_proxy
    Dir.mktmpdir("w196_joint_") do |dir|
      report = M.run({ "scenario" => "joint_consensus_reconfig_partition_safe" }, dir)
      assert_equal "checked", report.fetch("status"), report.inspect
      assert_equal true, report.fetch("checked")
      assert_nil report["refuted"]
      assert_nil report["reason"]
      assert_proved_certificate(report, dir)
      assert_boundaries(report)

      assert_equal "127.0.0.1", report.fetch("tcp_host")
      assert_equal [0, 1, 2], report.fetch("old_config_nodes")
      assert_equal [0, 1, 2, 3, 4], report.fetch("new_config_nodes")
      assert_equal 3, report.fetch("old_config_size")
      assert_equal 5, report.fetch("new_config_size")
      assert_equal 2, report.fetch("old_threshold")
      assert_equal 3, report.fetch("new_threshold")
      assert_equal [0, 3, 4], report.fetch("partition_a_nodes")
      assert_equal [1, 2], report.fetch("partition_b_nodes")

      partition_a = report.fetch("partition_a")
      assert_equal [0, 3, 4], partition_a.fetch("reached_nodes")
      assert_equal 1, partition_a.fetch("old_count")
      assert_equal 3, partition_a.fetch("new_count")
      assert_equal false, partition_a.fetch("old_majority")
      assert_equal true, partition_a.fetch("new_majority")
      assert_equal false, partition_a.fetch("joint_quorum")

      partition_b = report.fetch("partition_b")
      assert_equal [1, 2], partition_b.fetch("reached_nodes")
      assert_equal 2, partition_b.fetch("old_count")
      assert_equal 2, partition_b.fetch("new_count")
      assert_equal true, partition_b.fetch("old_majority")
      assert_equal false, partition_b.fetch("new_majority")
      assert_equal false, partition_b.fetch("joint_quorum")

      all_nodes = report.fetch("all_nodes")
      assert_equal [0, 1, 2, 3, 4], all_nodes.fetch("reached_nodes")
      assert_equal 3, all_nodes.fetch("old_count")
      assert_equal 5, all_nodes.fetch("new_count")
      assert_equal true, all_nodes.fetch("old_majority")
      assert_equal true, all_nodes.fetch("new_majority")
      assert_equal true, all_nodes.fetch("joint_quorum")

      assert_equal false, report.fetch("partition_a_joint_quorum")
      assert_equal false, report.fetch("partition_b_joint_quorum")
      assert_equal true, report.fetch("all_nodes_joint_quorum")
      assert_equal true, report.fetch("single_config_minority_blocked")
      assert_equal true, report.fetch("joint_quorum_available")
      assert_equal true, report.fetch("split_brain_prevented")
      assert_operator report.fetch("packets_forwarded"), :>=, 1
      assert_operator report.fetch("packets_dropped"), :>=, 1

      certificate = File.read(File.join(dir, report.dig("certificate", "file")), encoding: "UTF-8")
      assert_includes certificate, "theorem concreteJointConsensusReconfig"
    end
  end

  def test_mvcc_snapshot_write_skew_witness_refuted_with_proved_lean_counterexample
    Dir.mktmpdir("w196_mvcc_") do |dir|
      report = M.run({ "scenario" => "mvcc_snapshot_write_skew_witness" }, dir)
      assert_equal "refuted", report.fetch("status"), report.inspect
      assert_equal false, report.fetch("checked")
      assert_equal true, report.fetch("refuted")
      assert_equal true, report.fetch("counterexample")
      assert_nil report["reason"]
      assert_proved_certificate(report, dir)
      assert_boundaries(report)

      assert_equal "wal", report.fetch("wal_mode")
      assert_equal true, report.fetch("sqlite_wal_enabled")
      assert_equal 0, report.fetch("read_ts")
      assert_equal 1, report.fetch("commit_ts_t1")
      assert_equal 2, report.fetch("commit_ts_t2")
      assert_equal(
        { "t1_a" => 60, "t1_b" => 60, "t2_a" => 60, "t2_b" => 60 },
        report.fetch("snapshot_reads")
      )
      assert_equal true, report.fetch("both_read_same_snapshot")
      assert_equal [["a"], ["b"]], report.fetch("write_sets")
      assert_equal true, report.fetch("disjoint_write_sets")
      assert_equal true, report.fetch("mvcc_si_commits_both")
      assert_equal "a + b >= 100", report.fetch("invariant")
      assert_equal 120, report.fetch("initial_sum")
      assert_equal true, report.fetch("invariant_holds_initial")
      assert_equal 40, report.fetch("final_a")
      assert_equal 40, report.fetch("final_b")
      assert_equal 80, report.fetch("final_sum")
      assert_equal false, report.fetch("invariant_holds_final")
      assert_equal true, report.fetch("invariant_violated")
      assert_equal true, report.fetch("write_skew_witness")

      attempts = report.fetch("sqlite_two_connection_write_attempts")
      assert_equal "committed", attempts.fetch("t1")
      assert_match(/\A(?:committed|blocked:)/, attempts.fetch("t2").to_s)

      path = File.join(dir, report.fetch("database_file"))
      assert File.file?(path)
      assert_equal "wal", sqlite_journal_mode(path)
      db = SQLite3::Database.new(path, readonly: true)
      begin
        assert_equal [["a", 40], ["b", 40]],
                     db.execute("SELECT id, balance FROM accounts ORDER BY id")
      ensure
        db.close
      end

      certificate = File.read(File.join(dir, report.dig("certificate", "file")), encoding: "UTF-8")
      assert_includes certificate, "theorem concreteMvccWriteSkewWitness"
      assert_includes certificate, "theorem concreteMvccCounterexample"
    end
  end

  def test_bounded_recursive_cte_sqlite_wal
    Dir.mktmpdir("w196_cte_") do |dir|
      report = M.run({ "scenario" => "bounded_recursive_cte_sqlite_wal" }, dir)
      assert_equal "checked", report.fetch("status"), report.inspect
      assert_equal true, report.fetch("checked")
      assert_nil report["refuted"]
      assert_nil report["reason"]
      assert_proved_certificate(report, dir)
      assert_boundaries(report)

      assert_equal "wal", report.fetch("wal_mode")
      assert_equal true, report.fetch("sqlite_wal_enabled")
      assert_equal 1, report.fetch("start")
      assert_equal 2, report.fetch("max_depth")
      assert_equal [[1, 2], [1, 3], [2, 4], [2, 5], [3, 6], [4, 7]],
                   report.fetch("edges")
      assert_equal [1, 2, 3, 4, 5, 6], report.fetch("sql_reachable_nodes")
      assert_equal(
        [[1, 0], [2, 1], [3, 1], [4, 2], [5, 2], [6, 2]],
        report.fetch("sql_depths")
      )
      assert_equal [1, 2, 3, 2, 3, 4, 5, 6], report.fetch("ruby_eval_exact")
      assert_equal report.fetch("ruby_eval_exact"), report.fetch("lean_eval_exact")
      assert_equal [1, 2, 3, 4, 5, 6], report.fetch("ruby_eval_nodes")
      assert_equal report.fetch("ruby_eval_nodes"), report.fetch("lean_eval_nodes")
      assert_equal [1, 2, 3, 4, 5, 6, 7], report.fetch("graph_vertices")
      assert_equal true, report.fetch("matches_lean_eval")
      assert_equal true, report.fetch("bounded_by_vertex_set")
      assert_equal true, report.fetch("recursive_cte_terminated")
      assert_equal true, report.fetch("sqlite_query_used_with_recursive")

      path = File.join(dir, report.fetch("database_file"))
      assert File.file?(path)
      assert_equal "wal", sqlite_journal_mode(path)
      db = SQLite3::Database.new(path, readonly: true)
      begin
        rows = db.execute(<<~SQL, [1, 2])
          WITH RECURSIVE reach(id, depth) AS (
            SELECT ?, 0
            UNION ALL
            SELECT org.id, reach.depth + 1
            FROM org JOIN reach ON org.parent_id = reach.id
            WHERE reach.depth < ?
          )
          SELECT id, MIN(depth) AS depth
          FROM reach GROUP BY id ORDER BY id
        SQL
        assert_equal [[1, 0], [2, 1], [3, 1], [4, 2], [5, 2], [6, 2]], rows
      ensure
        db.close
      end

      certificate = File.read(File.join(dir, report.dig("certificate", "file")), encoding: "UTF-8")
      assert_includes certificate, "theorem concreteBoundedRecursiveCteSqlite"
    end
  end

  def test_external_postgres_not_installed_is_unknown_and_blocked
    Dir.mktmpdir("w196_pg_") do |dir|
      report = M.run({ "scenario" => "external_postgres_not_installed" }, dir)
      assert_equal "unknown", report.fetch("status"), report.inspect
      assert_equal false, report.fetch("checked")
      assert_nil report["refuted"]
      assert_equal "blocked_not_installed", report.fetch("reason")
      assert_equal "blocked_not_installed", report.fetch("blocked")
      assert_equal "postgresql", report.fetch("external_target")
      assert_equal false, report.fetch("external_server_installed")
      assert_equal false, report.fetch("attempted_live_execution")
      assert_equal true, report.fetch("blocked_not_installed")
      assert_proved_certificate(report, dir)
      assert_boundaries(report)

      certificate = File.read(File.join(dir, report.dig("certificate", "file")), encoding: "UTF-8")
      assert_includes certificate, "theorem concreteExternalBlocked"
      assert_includes certificate, "VerificationTarget.postgresServer"
    end
  end

  def test_remaining_external_boundary_scenarios_stay_unknown
    {
      "external_mysql_not_installed" => "mysql",
      "external_redis_not_installed" => "redis",
      "flp_async_liveness_unknown" => "flp_async_liveness"
    }.each do |scenario, target|
      Dir.mktmpdir("w196_external_") do |dir|
        report = M.run({ "scenario" => scenario }, dir)
        assert_equal "unknown", report.fetch("status"), report.inspect
        assert_equal false, report.fetch("checked")
        assert_equal "blocked_not_installed", report.fetch("reason")
        assert_equal "blocked_not_installed", report.fetch("blocked")
        assert_equal target, report.fetch("external_target")
        assert_equal false, report.fetch("external_server_installed")
        assert_equal false, report.fetch("attempted_live_execution")
        assert_equal true, report.fetch("blocked_not_installed")
        assert_proved_certificate(report, dir)
        assert_boundaries(report)
      end
    end
  end

  def test_tampered_lean_certificate_is_rejected
    Dir.mktmpdir("w196_tamper_") do |dir|
      report = M.run({ "scenario" => "raft_snapshot_compaction_equivalence" }, dir)
      assert_equal "proved", report.dig("certificate", "status")

      source = File.read(File.join(dir, report.dig("certificate", "file")), encoding: "UTF-8")
      assert_includes source, "concreteWalEnabled = true"
      tampered = source.sub("concreteWalEnabled = true", "concreteWalEnabled = false")
      refute_equal source, tampered
      certificate = RailsFormal::GenAudit.verify(dir, "tampered_frontier.lean", tampered)
      refute_equal "proved", certificate.fetch("status")
      assert_equal "unknown", certificate.fetch("status"), certificate.inspect

      model = M.new("scenario" => "raft_snapshot_compaction_equivalence")
      fallback = model.lean({})
      assert_includes fallback, "theorem tamperedCertificateRejected : False"
      fallback_certificate = RailsFormal::GenAudit.verify(dir, "tampered_fallback.lean", fallback)
      refute_equal "proved", fallback_certificate.fetch("status")
      assert_equal "unknown", fallback_certificate.fetch("status"), fallback_certificate.inspect
    end
  end

  def test_cli_exit_code_zero_for_checked_and_proved
    run_cli({ "scenario" => "raft_snapshot_compaction_equivalence" }) do |code, report, out, err, _out_dir|
      assert_equal 0, code, out + err
      assert report, "report.json missing"
      assert_equal "checked", report.fetch("status"), report.inspect
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_boundaries(report)
      stdout_report = JSON.parse(out)
      assert_equal report, stdout_report
    end
  end

  def test_cli_exit_code_one_for_refuted_and_unknown
    {
      "mvcc_snapshot_write_skew_witness" => "refuted",
      "external_postgres_not_installed" => "unknown"
    }.each do |scenario, expected_status|
      run_cli({ "scenario" => scenario }) do |code, report, out, err, _out_dir|
        assert_equal 1, code, out + err
        assert report, "report.json missing"
        assert_equal expected_status, report.fetch("status"), report.inspect
        assert_equal "proved", report.dig("certificate", "status"), report.inspect
        assert_boundaries(report)
      end
    end
  end

  def test_cli_exit_code_two_for_bad_arguments_and_invalid_specs
    run_cli(args: []) do |code, report, _out, err, _out_dir|
      assert_equal 2, code, err
      assert_nil report
      assert_match(/usage:/, err)
    end

    run_cli({ "scenario" => "raft_snapshot_compaction_equivalence" }, args: ["only_one"]) do |code, report, _out, err, _out_dir|
      assert_equal 2, code, err
      assert_nil report
      assert_match(/usage:/, err)
    end

    run_cli(raw: "{not json") do |code, report, _out, err, _out_dir|
      assert_equal 2, code, err
      assert_nil report
      assert_match(/invalid/, err)
    end

    run_cli({ "scenario" => "unsupported_frontier_scenario" }) do |code, report, _out, err, _out_dir|
      assert_equal 2, code, err
      assert_nil report
      assert_match(/unsupported scenario/, err)
    end
  end
end
