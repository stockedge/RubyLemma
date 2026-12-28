# frozen_string_literal: true
require "minitest/autorun"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require "sqlite3"
require_relative "../lib/rails_formal/gen_multi_db_quorum"

class GenMultiDbQuorumTest < Minitest::Test
  UNKNOWN_FIELDS = %w[
    external_db_engine_correctness
    power_loss_durability
    partition_tolerant_strong_consistency
    arbitrary_sql_equivalence
  ].freeze

  TOOL = File.expand_path("../tools/gen_multi_db_quorum.rb", __dir__)

  def assert_unknowns(report)
    UNKNOWN_FIELDS.each do |key|
      assert_equal "unknown", report[key], "missing unknown boundary #{key}: #{report.inspect}"
      assert_equal "unknown", report.dig("unknowns", key)
    end
  end

  def run_cli(spec)
    Dir.mktmpdir do |dir|
      model_path = File.join(dir, "model.json")
      out_dir = File.join(dir, "out")
      File.binwrite(model_path, JSON.generate(spec))
      out, err, status = Open3.capture3(RbConfig.ruby, TOOL, model_path, out_dir)
      report_path = File.join(out_dir, "report.json")
      report = File.file?(report_path) ? JSON.parse(File.binread(report_path)) : nil
      yield status.exitstatus, report, File.join(out_dir, "multi_db_quorum.lean"),
            out, err, out_dir
    end
  end

  def sqlite_version(path)
    db = SQLite3::Database.new(path, readonly: true)
    value = db.get_first_value("SELECT version FROM replicas WHERE id = 1")
    db.close
    value
  end

  def test_quorum_commit_and_read_real_activerecord_notifications
    spec = {
      "scenario" => "quorum_commit_and_read",
      "initial_version" => 1,
      "write_version" => 2
    }
    run_cli(spec) do |code, report, lean_path, out, err, out_dir|
      assert_equal 0, code, out + err
      assert report, "report.json missing"
      assert_equal "checked", report["status"], report.inspect
      assert_equal true, report["checked"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_equal "activerecord", report["runtime"]
      assert_match(/\A8\./, report["active_record_version"])
      assert_equal ["shard_1.sqlite3", "shard_2.sqlite3", "shard_3.sqlite3"],
                   report["database_files"]
      assert_equal({"1" => "wal", "2" => "wal", "3" => "wal"}, report["journal_modes"])
      assert_equal true, report["wal_enabled"]
      assert_equal [1, 2], report["write_shards"]
      assert_equal [2, 3], report["read_shards"]
      assert_equal [1, 2], report["write_shards_written"]
      assert_equal [2, 2, 1], report["observed_versions"]
      assert_equal 2, report["read_version"]
      assert_equal true, report["sees_latest"]
      assert_equal true, report["linearizable_read"]
      assert_equal true, report["events_match_db"]
      assert_equal true, report["db_matches_model"]
      assert_equal ["commit", "commit"], report["outcomes"]
      assert_equal [
        { "shard" => 1, "outcome" => "commit" },
        { "shard" => 2, "outcome" => "commit" }
      ], report["transaction_outcomes"]
      counts = report["notification_counts"]
      assert_operator counts["sql"], :>, 0
      assert_equal 2, counts["transaction"]
      assert_equal 2, counts["update"]
      assert_operator counts["select"], :>=, 2
      events = report["events"]
      assert_includes events, "update 1 2"
      assert_includes events, "update 2 2"
      assert_includes events, "commitTx 1"
      assert_includes events, "commitTx 2"
      assert_includes events, "select 2"
      assert_includes events, "select 3"
      assert_equal false, report["sql_text_stored"]
      raw = JSON.generate(report)
      refute_includes raw, "UPDATE \"replicas\""
      refute_includes raw, "SELECT \"replicas\""
      assert File.file?(lean_path)
      lean = File.read(lean_path)
      assert_includes lean, "majority_quorum_read_sees_latest_write"
      assert_includes lean, "concreteQuorumReadState"
      assert_unknowns(report)
      assert_equal 2, sqlite_version(File.join(out_dir, "shard_1.sqlite3"))
      assert_equal 2, sqlite_version(File.join(out_dir, "shard_2.sqlite3"))
      assert_equal 1, sqlite_version(File.join(out_dir, "shard_3.sqlite3"))
    end
  end

  def test_quorum_single_shard_crash_tolerated
    spec = {
      "scenario" => "quorum_single_shard_crash",
      "initial_version" => 1,
      "write_version" => 2
    }
    run_cli(spec) do |code, report, lean_path, out, err, out_dir|
      assert_equal 0, code, out + err
      assert_equal "checked", report["status"], report.inspect
      assert_equal true, report["checked"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_equal true, report["wal_enabled"]
      assert_equal 3, report["crashed_shard"]
      assert_equal [3], report["offline_shards"]
      assert_equal 1, report["stale_version"]
      assert_equal [1, 2], report["healthy_shards"]
      assert_equal 2, report["healthy_quorum_size"]
      assert_equal [2, 2, 1], report["observed_versions"]
      assert_equal 2, report["read_version"]
      assert_equal true, report["latest_preserved"]
      assert_equal true, report["sees_latest"]
      assert_equal true, report["events_match_db"]
      refute report["ar_events"].any? { |event| event["shard"] == 3 }
      assert_equal ["commit", "commit"], report["outcomes"]
      counts = report["notification_counts"]
      assert_equal 2, counts["transaction"]
      assert_equal 2, counts["update"]
      assert_operator counts["sql"], :>, 0
      lean = File.read(lean_path)
      assert_includes lean, "single_shard_crash_tolerated"
      assert_includes lean, "concreteCrashState"
      assert_includes lean, "concreteCrashToleranceGeneral"
      assert_unknowns(report)
      assert_equal 2, sqlite_version(File.join(out_dir, "shard_1.sqlite3"))
      assert_equal 2, sqlite_version(File.join(out_dir, "shard_2.sqlite3"))
      assert_equal 1, sqlite_version(File.join(out_dir, "shard_3.sqlite3"))
    end
  end

  def test_minority_partition_refused_no_split_brain
    spec = {
      "scenario" => "minority_partition_refused",
      "initial_version" => 1,
      "write_version" => 9
    }
    run_cli(spec) do |code, report, lean_path, out, err, out_dir|
      assert_equal 0, code, out + err
      assert_equal "checked", report["status"], report.inspect
      assert_equal true, report["checked"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_equal true, report["wal_enabled"]
      assert_equal [3], report["write_shards"]
      assert_equal 3, report["minority_shard"]
      assert_equal 1, report["minority_size"]
      assert_equal true, report["write_refused"]
      assert_equal true, report["refused"]
      assert_equal false, report["write_applied"]
      assert_equal [], report["write_shards_written"]
      assert_equal [1, 1, 1], report["observed_versions"]
      assert_equal 1, report["read_version"]
      assert_equal true, report["unchanged"]
      assert_equal false, report["split_brain"]
      assert_equal false, report["divergent_version_seen"]
      assert_equal true, report["events_match_db"]
      assert_equal [], report["transaction_outcomes"]
      counts = report["notification_counts"]
      assert_equal 0, counts["update"]
      assert_equal 0, counts["transaction"]
      assert_operator counts["select"], :>=, 2
      assert_operator counts["sql"], :>, 0
      assert report["events"].all? { |event| event.start_with?("select ") }
      lean = File.read(lean_path)
      assert_includes lean, "minority_partition_unavailable_no_split_brain"
      assert_includes lean, "concreteMinorityState"
      assert_includes lean, "concreteMinorityNoSplitBrainGeneral"
      assert_unknowns(report)
      assert_equal 1, sqlite_version(File.join(out_dir, "shard_1.sqlite3"))
      assert_equal 1, sqlite_version(File.join(out_dir, "shard_2.sqlite3"))
      assert_equal 1, sqlite_version(File.join(out_dir, "shard_3.sqlite3"))
    end
  end

  def test_non_quorum_write_stale_read_counterexample_exits_one
    spec = {
      "scenario" => "non_quorum_stale_read",
      "initial_version" => 1,
      "write_version" => 2
    }
    run_cli(spec) do |code, report, lean_path, out, err, out_dir|
      assert_equal 1, code, out + err
      assert_equal "violated", report["status"], report.inspect
      assert_equal false, report["checked"]
      assert_equal true, report["violated"]
      assert_equal true, report["stale_read"]
      assert_equal true, report["stale"]
      assert_equal true, report["non_quorum_write"]
      assert_equal false, report["linearizable"]
      assert_equal true, report["lost_update"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_equal true, report["wal_enabled"]
      assert_equal [1], report["write_shards"]
      assert_equal [2, 3], report["read_shards"]
      assert_equal [1], report["write_shards_written"]
      assert_equal [2, 1, 1], report["observed_versions"]
      assert_equal [2, 1, 1], report["simulated_versions"]
      assert_equal 2, report["latest_version"]
      assert_equal 1, report["returned_version"]
      assert_equal 1, report["read_version"]
      assert_equal 1, report["difference"]
      assert_equal true, report["events_match_db"]
      assert_equal ["commit"], report["outcomes"]
      counts = report["notification_counts"]
      assert_operator counts["sql"], :>, 0
      assert_equal 1, counts["transaction"]
      assert_equal 1, counts["update"]
      assert_operator counts["select"], :>=, 2
      events = report["events"]
      assert_includes events, "update 1 2"
      assert_includes events, "commitTx 1"
      assert_includes events, "select 2"
      assert_includes events, "select 3"
      lean = File.read(lean_path)
      assert_includes lean, "non_quorum_write_loses_linearizability"
      assert_includes lean, "concreteNonQuorumStaleState"
      assert_includes lean, "concreteNonQuorumCounterexample"
      assert_unknowns(report)
      assert_equal 2, sqlite_version(File.join(out_dir, "shard_1.sqlite3"))
      assert_equal 1, sqlite_version(File.join(out_dir, "shard_2.sqlite3"))
      assert_equal 1, sqlite_version(File.join(out_dir, "shard_3.sqlite3"))
    end
  end

  def test_custom_majority_versions_and_shards
    spec = {
      "scenario" => "quorum_commit_and_read",
      "initial_version" => 5,
      "write_version" => 9,
      "write_shards" => [2, 3],
      "read_shards" => [1, 2]
    }
    run_cli(spec) do |code, report, _lean_path, out, err, _out_dir|
      assert_equal 0, code, out + err
      assert_equal "checked", report["status"], report.inspect
      assert_equal [5, 9, 9], report["observed_versions"]
      assert_equal 9, report["read_version"]
      assert_equal true, report["sees_latest"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_unknowns(report)
    end
  end

  def test_invalid_inputs_usage_tampered_lean_and_unknown_boundaries
    _out, _err, usage_status = Open3.capture3(RbConfig.ruby, TOOL)
    assert_equal 2, usage_status.exitstatus

    Dir.mktmpdir do |dir|
      malformed = File.join(dir, "malformed.json")
      File.binwrite(malformed, "{not json")
      invalid_out = File.join(dir, "malformed_out")
      _out, _err, status = Open3.capture3(RbConfig.ruby, TOOL, malformed, invalid_out)
      assert_equal 2, status.exitstatus
      refute Dir.exist?(invalid_out)

      bad_specs = [
        { "scenario" => "unsupported_scenario" },
        { "scenario" => "quorum_commit_and_read", "initial_version" => 5, "write_version" => 5 },
        { "scenario" => "quorum_commit_and_read", "write_shards" => [1] },
        { "scenario" => "quorum_commit_and_read", "read_shards" => [3] },
        { "scenario" => "quorum_single_shard_crash", "crashed_shard" => 3, "read_shards" => [1, 3] },
        { "scenario" => "minority_partition_refused", "write_shards" => [1, 2] },
        { "scenario" => "non_quorum_stale_read", "write_shards" => [1, 2], "read_shards" => [2, 3] },
        { "scenario" => "non_quorum_stale_read", "write_shards" => [1], "read_shards" => [1, 2] },
        { "scenario" => "quorum_commit_and_read", "write_shards" => [4] }
      ]
      bad_specs.each_with_index do |spec, index|
        path = File.join(dir, "bad_#{index}.json")
        File.binwrite(path, JSON.generate(spec))
        out_dir = File.join(dir, "bad_out_#{index}")
        _o, _e, st = Open3.capture3(RbConfig.ruby, TOOL, path, out_dir)
        assert_equal 2, st.exitstatus, spec.inspect
        refute Dir.exist?(out_dir), spec.inspect
        assert_raises(ArgumentError) { RailsFormal::GenMultiDbQuorum.new(spec) }
      end
    end

    spec = {
      "scenario" => "quorum_commit_and_read",
      "initial_version" => 1,
      "write_version" => 2
    }
    Dir.mktmpdir do |dir|
      model = RailsFormal::GenMultiDbQuorum.new(spec)
      report = model.run(dir)
      assert_equal "checked", report["status"]
      tampered = JSON.parse(JSON.generate(report))
      tampered["read_version"] = report["read_version"] + 1
      cert = RailsFormal::GenAudit.verify(dir, "tampered_quorum.lean", model.lean(tampered))
      assert_equal "unknown", cert["status"], cert.inspect
    end

    spec2 = {
      "scenario" => "non_quorum_stale_read",
      "initial_version" => 1,
      "write_version" => 2
    }
    Dir.mktmpdir do |dir|
      model = RailsFormal::GenMultiDbQuorum.new(spec2)
      report = model.run(dir)
      assert_equal "violated", report["status"]
      tampered = JSON.parse(JSON.generate(report))
      tampered["observed_versions"] = [2, 2, 2]
      cert = RailsFormal::GenAudit.verify(dir, "tampered_stale.lean", model.lean(tampered))
      assert_equal "unknown", cert["status"], cert.inspect
    end

    UNKNOWN_FIELDS.each do |key|
      assert_equal "unknown", RailsFormal::GenMultiDbQuorum::UNKNOWNS.fetch(key)
    end
  end
end
