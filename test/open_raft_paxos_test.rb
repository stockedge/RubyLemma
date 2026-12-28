# frozen_string_literal: true
require "minitest/autorun"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require "sqlite3"
require_relative "../lib/rails_formal/open_raft_paxos"

class OpenRaftPaxosTest < Minitest::Test
  UNKNOWN_FIELDS = %w[
    asynchronous_liveness_flp
    byzantine_fault_tolerance
    external_db_engine_internals
    power_loss_durability
  ].freeze

  SCENARIOS = %w[
    raft_five_shard_election_and_commit
    raft_two_shard_crash_survival
    raft_minority_split_brain_refused
    paxos_higher_ballot_preserves_chosen
    unsafe_two_of_five_split_brain
  ].freeze

  TOOL = File.expand_path("../tools/open_raft_paxos.rb", __dir__)

  def assert_unknowns(report)
    UNKNOWN_FIELDS.each do |key|
      assert_equal "unknown", report[key],
                   "missing top-level unknown boundary #{key}: #{report.inspect}"
      assert_equal "unknown", report.dig("unknowns", key),
                   "missing nested unknown boundary #{key}: #{report.inspect}"
    end
  end

  def run_cli(spec)
    Dir.mktmpdir do |dir|
      model_path = File.join(dir, "scenario.json")
      out_dir = File.join(dir, "out")
      File.binwrite(model_path, JSON.generate(spec))
      out, err, status = Open3.capture3(RbConfig.ruby, TOOL, model_path, out_dir)
      report_path = File.join(out_dir, "report.json")
      report = File.file?(report_path) ? JSON.parse(File.binread(report_path)) : nil
      yield status.exitstatus, report,
            File.join(out_dir, "open_raft_paxos.lean"), out, err, out_dir
    end
  end

  def sqlite_journal_mode(path)
    db = SQLite3::Database.new(path, readonly: true)
    db.get_first_value("PRAGMA journal_mode").to_s.downcase
  ensure
    db&.close
  end

  def sqlite_column(path, column)
    db = SQLite3::Database.new(path, readonly: true)
    db.get_first_value("SELECT #{column} FROM replicas WHERE id = 1")
  ensure
    db&.close
  end

  def assert_five_wal_shards(report, out_dir)
    assert_equal 5, report["shard_count"]
    assert_equal(
      ["shard_1.sqlite3", "shard_2.sqlite3", "shard_3.sqlite3",
       "shard_4.sqlite3", "shard_5.sqlite3"],
      report["database_files"]
    )
    assert_equal(
      { "1" => "wal", "2" => "wal", "3" => "wal", "4" => "wal", "5" => "wal" },
      report["journal_modes"]
    )
    assert_equal true, report["wal_enabled"]
    (1..5).each do |number|
      path = File.join(out_dir, "shard_#{number}.sqlite3")
      assert File.file?(path), "missing independent SQLite database #{path}"
      assert_equal "wal", sqlite_journal_mode(path),
                   "shard_#{number}.sqlite3 must persist journal_mode wal"
    end
  end

  def assert_notifications(report)
    counts = report["notification_counts"]
    assert_operator counts["sql"], :>, 0
    assert_equal counts, report["notifications"]
    assert_equal true, report["notifications_captured"]
    assert_equal false, report["sql_text_stored"]
    assert_equal false, report["raw_sql_stored"]
    raw = JSON.generate(report)
    refute_includes raw, "SELECT \"replicas\""
    refute_includes raw, "UPDATE \"replicas\""
    refute_includes raw, "BEGIN immediate TRANSACTION"
  end

  def test_raft_five_shard_election_and_commit_real_activerecord_wal
    spec = {
      "scenario" => "raft_five_shard_election_and_commit",
      "value" => 84
    }
    run_cli(spec) do |code, report, lean_path, out, err, out_dir|
      assert_equal 0, code, out + err
      assert report, "report.json missing"
      assert_equal "checked", report["status"], report.inspect
      assert_equal true, report["checked"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_equal "activerecord", report["runtime"]
      assert_match(/\A8\./, report["active_record_version"])
      assert_equal "2.6.0", report["sqlite3_version"]
      assert_five_wal_shards(report, out_dir)

      assert_equal 1, report["term"]
      assert_equal 1, report["leader_id"]
      assert_equal 3, report["votes"]
      assert_equal [1, 2, 3], report["voters"]
      assert_equal 2, report["rival_vote_count"]
      assert_equal [4, 5], report["rival_voters"]
      assert_equal [1, 2, 3], report["committed_shards"]
      assert_equal 3, report["commit_quorum_size"]
      assert_equal 84, report["value"]
      assert_equal [84, 84, 84, 0, 0], report["observed_values"]
      assert_equal true, report["leader_quorum"]
      assert_equal true, report["linearizable_read"]
      assert_equal true, report["events_match_db"]
      assert_equal false, report["split_brain"]
      assert_notifications(report)
      assert_operator report.dig("notification_counts", "transaction"), :>=, 5
      assert_includes report["events"], "beginTx 1"
      assert_includes report["events"], "update 1"
      assert_includes report["events"], "commitTx 3"
      assert_includes report["events"], "select 5"

      [1, 2, 3].each do |number|
        path = File.join(out_dir, "shard_#{number}.sqlite3")
        assert_equal 84, sqlite_column(path, "value")
        assert_equal 1, sqlite_column(path, "committed")
        assert_equal 1, sqlite_column(path, "leader_id")
      end
      [4, 5].each do |number|
        path = File.join(out_dir, "shard_#{number}.sqlite3")
        assert_nil sqlite_column(path, "value")
        assert_equal 0, sqlite_column(path, "committed")
      end

      assert File.file?(lean_path)
      lean = File.read(lean_path)
      assert_includes lean, "quorum_intersection_five"
      assert_includes lean, "raft_election_safety_one_leader_per_term"
      assert_includes lean, "raft_log_matching_property"
      assert_includes lean, "paxos_value_agreement_across_ballots"
      assert_includes lean, "five_shard_tolerates_two_crashes"
      assert_includes lean, "minority_split_brain_impossible"
      assert_includes lean, "concreteElectionState"
      assert_unknowns(report)
    end
  end

  def test_raft_two_shard_crash_survival_uses_three_of_five_quorum
    spec = {
      "scenario" => "raft_two_shard_crash_survival",
      "value" => 77
    }
    run_cli(spec) do |code, report, lean_path, out, err, out_dir|
      assert_equal 0, code, out + err
      assert_equal "checked", report["status"], report.inspect
      assert_equal true, report["checked"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_five_wal_shards(report, out_dir)

      assert_equal [1, 2, 3], report["healthy_shards"]
      assert_equal 3, report["healthy_quorum_size"]
      assert_equal [4, 5], report["offline_shards"]
      assert_equal [4, 5], report["crashed_shards"]
      assert_equal 2, report["crashed_count"]
      assert_equal 3, report["votes"]
      assert_equal [1, 2, 3], report["voters"]
      assert_equal [1, 2, 3], report["committed_shards"]
      assert_equal 77, report["value"]
      assert_equal [77, 77, 77, 0, 0], report["observed_values"]
      assert_equal [0, 0], report["offline_stale_values"]
      assert_equal 0, report["stale_value"]
      assert_equal true, report["linearizable_read"]
      assert_equal true, report["tolerates_two_crashes"]
      assert_equal true, report["events_match_db"]
      assert_notifications(report)
      refute(report["ar_events"].any? { |event| [4, 5].include?(event["shard"]) })
      refute(report["transaction_outcomes"].any? { |outcome| [4, 5].include?(outcome["shard"]) })

      [1, 2, 3].each do |number|
        path = File.join(out_dir, "shard_#{number}.sqlite3")
        assert_equal 77, sqlite_column(path, "value")
        assert_equal 1, sqlite_column(path, "committed")
      end
      [4, 5].each do |number|
        path = File.join(out_dir, "shard_#{number}.sqlite3")
        assert_nil sqlite_column(path, "value")
        assert_equal 0, sqlite_column(path, "committed")
        assert_equal 0, sqlite_column(path, "term")
      end

      lean = File.read(lean_path)
      assert_includes lean, "five_shard_tolerates_two_crashes"
      assert_includes lean, "concreteCrashToleranceState"
      assert_includes lean, "concreteCrashToleranceGeneral"
      assert_unknowns(report)
    end
  end

  def test_raft_minority_split_brain_refused
    spec = {
      "scenario" => "raft_minority_split_brain_refused",
      "value" => 99
    }
    run_cli(spec) do |code, report, lean_path, out, err, out_dir|
      assert_equal 0, code, out + err
      assert_equal "checked", report["status"], report.inspect
      assert_equal true, report["checked"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_five_wal_shards(report, out_dir)

      assert_equal [4, 5], report["minority_shards"]
      assert_equal [4, 5], report["isolated_shards"]
      assert_equal 2, report["minority_size"]
      assert_equal [1, 2, 3], report["majority_shards"]
      assert_equal 3, report["quorum_threshold"]
      assert_equal 2, report["votes"]
      assert_equal true, report["election_refused"]
      assert_equal true, report["write_refused"]
      assert_equal true, report["refused"]
      assert_nil report["leader_id"]
      assert_equal [], report["committed_shards"]
      assert_equal [0, 0, 0, 0, 0], report["observed_values"]
      assert_equal true, report["unchanged"]
      assert_equal false, report["split_brain"]
      assert_equal false, report["divergent_value_seen"]
      assert_equal false, report["can_elect"]
      assert_equal false, report["can_commit"]
      assert_notifications(report)
      assert_equal 0, report.dig("notification_counts", "update")
      assert_equal 0, report.dig("notification_counts", "transaction")
      assert_operator report.dig("notification_counts", "select"), :>=, 5
      assert report["events"].all? { |event| event.start_with?("select ") }

      (1..5).each do |number|
        path = File.join(out_dir, "shard_#{number}.sqlite3")
        assert_equal 0, sqlite_column(path, "term")
        assert_nil sqlite_column(path, "voted_for")
        assert_nil sqlite_column(path, "leader_id")
        assert_equal 0, sqlite_column(path, "committed")
        assert_nil sqlite_column(path, "value")
      end

      lean = File.read(lean_path)
      assert_includes lean, "minority_split_brain_impossible"
      assert_includes lean, "concreteMinorityDecision"
      assert_includes lean, "concreteMinorityGeneral"
      assert_unknowns(report)
    end
  end

  def test_paxos_higher_ballot_preserves_chosen_value
    spec = {
      "scenario" => "paxos_higher_ballot_preserves_chosen",
      "value" => 55
    }
    run_cli(spec) do |code, report, lean_path, out, err, out_dir|
      assert_equal 0, code, out + err
      assert_equal "checked", report["status"], report.inspect
      assert_equal true, report["checked"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_five_wal_shards(report, out_dir)

      assert_equal 1, report["ballot1"]
      assert_equal 2, report["ballot2"]
      assert_equal [1, 2, 3], report["accept_shards"]
      assert_equal 3, report["accept_quorum_size"]
      assert_equal [3, 4, 5], report["prepare_shards"]
      assert_equal 3, report["prepare_quorum_size"]
      assert_equal [3], report["intersection_shards"]
      assert_equal 3, report["observed_shard"]
      assert_equal 1, report["observed_ballot"]
      assert_equal 55, report["observed_value"]
      assert_equal 55, report["chosen_value"]
      assert_equal 55, report["v1"]
      assert_equal 55, report["proposed_value"]
      assert_equal [1, 1, 2, 2, 2], report["accepted_ballots"]
      assert_equal [55, 55, 55, 55, 55], report["accepted_values"]
      assert_equal [1, 1, 2, 2, 2], report["promised_ballots"]
      assert_equal true, report["preserved"]
      assert_equal true, report["preserves_chosen"]
      assert_equal true, report["higher_ballot_preserves_chosen"]
      assert_equal true, report["agreement"]
      assert_equal false, report["conflicting_value_seen"]
      assert_equal true, report["linearizable_read"]
      assert_equal true, report["events_match_db"]
      assert_notifications(report)

      [1, 2].each do |number|
        path = File.join(out_dir, "shard_#{number}.sqlite3")
        assert_equal 1, sqlite_column(path, "accepted_ballot")
        assert_equal 55, sqlite_column(path, "accepted_value")
        assert_equal 1, sqlite_column(path, "promised_ballot")
      end
      [3, 4, 5].each do |number|
        path = File.join(out_dir, "shard_#{number}.sqlite3")
        assert_equal 2, sqlite_column(path, "accepted_ballot")
        assert_equal 55, sqlite_column(path, "accepted_value")
        assert_equal 2, sqlite_column(path, "promised_ballot")
      end

      lean = File.read(lean_path)
      assert_includes lean, "paxos_value_agreement_across_ballots"
      assert_includes lean, "concreteAcceptQuorum"
      assert_includes lean, "concretePromiseQuorum"
      assert_includes lean, "concretePaxosAgreement"
      assert_unknowns(report)
    end
  end

  def test_unsafe_two_of_five_split_brain_counterexample_exits_one
    spec = {
      "scenario" => "unsafe_two_of_five_split_brain",
      "v1" => 11,
      "v2" => 22
    }
    run_cli(spec) do |code, report, lean_path, out, err, out_dir|
      assert_equal 1, code, out + err
      assert_equal "violated", report["status"], report.inspect
      assert_equal false, report["checked"]
      assert_equal true, report["violated"]
      assert_equal true, report["split_brain"]
      assert_equal true, report["counterexample"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_five_wal_shards(report, out_dir)

      assert_equal 2, report["quorum_threshold"]
      assert_equal 2, report["write_quorum_size"]
      assert_equal [1, 2], report["quorum1_shards"]
      assert_equal [3, 4], report["quorum2_shards"]
      assert_equal [1, 2], report["quorum1_committed"]
      assert_equal [3, 4], report["quorum2_committed"]
      assert_equal [1, 2, 3, 4], report["committed_shards"]
      assert_equal 11, report["v1"]
      assert_equal 22, report["v2"]
      assert_equal [11, 11, 22, 22, 0], report["observed_values"]
      assert_equal true, report["values_distinct"]
      assert_equal true, report["both_committed"]
      assert_equal true, report["disjoint_quorums"]
      assert_equal true, report["divergent"]
      assert_equal false, report["linearizable"]
      assert_equal true, report["events_match_db"]
      assert_notifications(report)

      [1, 2].each do |number|
        path = File.join(out_dir, "shard_#{number}.sqlite3")
        assert_equal 11, sqlite_column(path, "value")
        assert_equal 1, sqlite_column(path, "committed")
      end
      [3, 4].each do |number|
        path = File.join(out_dir, "shard_#{number}.sqlite3")
        assert_equal 22, sqlite_column(path, "value")
        assert_equal 1, sqlite_column(path, "committed")
      end
      assert_nil sqlite_column(File.join(out_dir, "shard_5.sqlite3"), "value")

      lean = File.read(lean_path)
      assert_includes lean, "unsafe_two_of_five_split_brain_exists"
      assert_includes lean, "concreteSplitBrainState"
      assert_includes lean, "concreteUnsafeWitness"
      assert_unknowns(report)
    end
  end

  def test_invalid_inputs_usage_and_tampered_lean_certificates
    _out, _err, usage = Open3.capture3(RbConfig.ruby, TOOL)
    assert_equal 2, usage.exitstatus
    _out, _err, one_arg = Open3.capture3(RbConfig.ruby, TOOL, "only.json")
    assert_equal 2, one_arg.exitstatus

    Dir.mktmpdir do |dir|
      malformed = File.join(dir, "malformed.json")
      File.binwrite(malformed, "{not json")
      invalid_out = File.join(dir, "malformed_out")
      _o, _e, status = Open3.capture3(RbConfig.ruby, TOOL, malformed, invalid_out)
      assert_equal 2, status.exitstatus
      refute Dir.exist?(invalid_out)

      bad_specs = [
        { "scenario" => "unsupported_scenario" },
        { "scenario" => "unsafe_two_of_five_split_brain", "v1" => 5, "v2" => 5 },
        { "scenario" => "raft_five_shard_election_and_commit", "value" => -1 },
        { "scenario" => "paxos_higher_ballot_preserves_chosen", "ballot1" => 2, "ballot2" => 1 }
      ]
      bad_specs.each_with_index do |spec, index|
        path = File.join(dir, "bad_#{index}.json")
        File.binwrite(path, JSON.generate(spec))
        out_dir = File.join(dir, "bad_out_#{index}")
        _o, _e, st = Open3.capture3(RbConfig.ruby, TOOL, path, out_dir)
        assert_equal 2, st.exitstatus, spec.inspect
        refute Dir.exist?(out_dir)
        assert_raises(ArgumentError) { RailsFormal::OpenRaftPaxos.new(spec) }
      end
    end

    checked_spec = {
      "scenario" => "raft_five_shard_election_and_commit",
      "value" => 84
    }
    Dir.mktmpdir do |dir|
      model = RailsFormal::OpenRaftPaxos.new(checked_spec)
      report = model.run(dir)
      assert_equal "checked", report["status"], report.inspect
      assert_equal "proved", report.dig("certificate", "status")
      tampered = JSON.parse(JSON.generate(report))
      tampered["observed_values"][0] += 1
      cert = RailsFormal::GenAudit.verify(
        dir, "tampered_election.lean", model.lean(tampered)
      )
      assert_equal "unknown", cert["status"], cert.inspect
    end

    violated_spec = {
      "scenario" => "unsafe_two_of_five_split_brain",
      "v1" => 11,
      "v2" => 22
    }
    Dir.mktmpdir do |dir|
      model = RailsFormal::OpenRaftPaxos.new(violated_spec)
      report = model.run(dir)
      assert_equal "violated", report["status"], report.inspect
      assert_equal "proved", report.dig("certificate", "status")
      tampered = JSON.parse(JSON.generate(report))
      tampered["observed_values"][2] = tampered["v1"]
      cert = RailsFormal::GenAudit.verify(
        dir, "tampered_split.lean", model.lean(tampered)
      )
      assert_equal "unknown", cert["status"], cert.inspect
    end

    UNKNOWN_FIELDS.each do |key|
      assert_equal "unknown", RailsFormal::OpenRaftPaxos::UNKNOWNS.fetch(key)
    end
    assert_equal SCENARIOS, RailsFormal::OpenRaftPaxos::SCENARIOS
  end
end
