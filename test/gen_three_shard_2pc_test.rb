# frozen_string_literal: true
require "minitest/autorun"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require "fileutils"
require_relative "../lib/rails_formal/gen_three_shard_2pc"

class GenThreeShard2pcTest < Minitest::Test
  UNKNOWN_FIELDS = %w[
    external_db_engine_correctness
    power_loss_durability
    non_blocking_2pc_under_coordinator_crash
    arbitrary_sql_equivalence
  ].freeze

  def assert_unknowns(report)
    UNKNOWN_FIELDS.each do |key|
      assert_equal "unknown", report[key], "missing unknown boundary #{key}"
    end
    assert_equal "unknown", report.dig("unknowns", "external_db_engine_correctness")
  end

  def with_report(spec)
    Dir.mktmpdir do |dir|
      model = RailsFormal::GenThreeShard2pc.new(spec)
      report = model.run(dir)
      assert File.file?(File.join(dir, "three_shard_2pc.lean"))
      assert File.file?(File.join(dir, "shard_a.sqlite3"))
      assert File.file?(File.join(dir, "shard_b.sqlite3"))
      assert File.file?(File.join(dir, "shard_c.sqlite3"))
      assert File.file?(File.join(dir, "coordinator.sqlite3"))
      yield report, model, dir
    end
  end

  def test_commit_after_coord_crash_replays_commit_idempotently
    spec = {"protocol" => "commit_after_coord_crash",
            "initial" => {"a" => 10, "b" => 10, "c" => 10},
            "deltas" => {"a" => 5, "b" => -5, "c" => 0}, "tx_id" => 11}
    with_report(spec) do |report, model, dir|
      assert_equal "committed", report["status"], report.inspect
      assert_equal true, report["checked"]
      assert_equal 81, report["child_exit_code"]
      assert_equal "COMMIT", report["coordinator_decision_at_crash"]
      assert_equal [true, true, true], report["prepared_at_crash"]
      assert_equal [1, 0], report["apply_counts"]
      assert_equal [[1, 1, 1], [0, 0, 0]], report["shard_apply_counts"]
      assert_equal true, report["idempotent_resend"]
      assert_equal [15, 5, 10], [report["final_a"], report["final_b"], report["final_c"]]
      assert_equal 30, report["final_total"]
      assert_equal 30, report["initial_total"]
      assert_equal true, report["sum_preserved"]
      assert_equal "proved", report.dig("certificate", "status")
      assert_unknowns(report)
      assert_includes model.lean(report), "two_pc_commit_preserves_three_shard_total"
      %w[shard_a shard_b shard_c coordinator].each do |name|
        db = SQLite3::Database.new(File.join(dir, "#{name}.sqlite3"))
        assert_equal "wal", db.get_first_value("PRAGMA journal_mode").downcase
        db.close
      end
      assert File.file?(File.join(dir, "child_crash_commit.rb"))
      assert_includes File.read(File.join(dir, "child_crash_commit.rb")), "exit! 81"
    end
  end

  def test_abort_before_coord_decision_persists_abort_and_restores_balances
    spec = {"protocol" => "abort_before_coord_decision",
            "initial" => {"a" => 12, "b" => 8, "c" => 4},
            "deltas" => {"a" => 3, "b" => -3, "c" => 0}, "tx_id" => 12}
    with_report(spec) do |report, model, dir|
      assert_equal "aborted", report["status"], report.inspect
      assert_equal true, report["checked"]
      assert_equal 81, report["child_exit_code"]
      assert_nil report["decision_before_recovery"]
      assert_equal "ABORT", report["recovered_decision"]
      assert_equal [true, true, true], report["prepared_at_crash"]
      assert_equal [1, 1, 1], report["aborted_shards"]
      assert_equal [0, 0, 0], report["prepared_after_abort"]
      assert_equal [12, 8, 4], [report["final_a"], report["final_b"], report["final_c"]]
      assert_equal [12, 8, 4], [report["initial_a"], report["initial_b"], report["initial_c"]]
      assert_equal true, report["balances_preserved"]
      assert_equal true, report["sum_preserved"]
      assert_equal "proved", report.dig("certificate", "status")
      assert_unknowns(report)
      assert_includes model.lean(report), "two_pc_abort_preserves_initial_state"
      assert File.file?(File.join(dir, "child_crash_abort.rb"))
    end
  end

  def test_vote_no_insufficient_funds_aborts_all_shards
    spec = {"protocol" => "vote_no_insufficient_funds",
            "initial" => {"a" => 10, "b" => 10, "c" => 10},
            "deltas" => {"a" => 5, "b" => -15, "c" => 10}, "tx_id" => 13}
    with_report(spec) do |report, model, _dir|
      assert_equal "aborted", report["status"], report.inspect
      assert_equal true, report["checked"]
      assert_equal({"a" => true, "b" => false, "c" => true}, report["votes"])
      assert_equal [true, false, true], report["vote_results"]
      assert_equal ["b"], report["vote_no_shards"]
      assert_equal true, report["insufficient_funds"]
      assert_equal "ABORT", report["coordinator_decision"]
      assert_equal [0, 0, 0], report["prepared_after_abort"]
      assert_equal [10, 10, 10], [report["final_a"], report["final_b"], report["final_c"]]
      assert_equal true, report["balances_preserved"]
      assert_equal true, report["sum_preserved"]
      assert_equal "proved", report.dig("certificate", "status")
      assert_unknowns(report)
      assert_includes model.lean(report), "two_pc_insufficient_vote_aborts"
    end
  end

  def test_blocking_uncertainty_probe_shares_identical_local_shard_state
    spec = {"protocol" => "blocking_uncertainty_probe",
            "initial" => {"a" => 10, "b" => 10, "c" => 10},
            "deltas" => {"a" => 5, "b" => -5, "c" => 0}, "tx_id" => 14}
    with_report(spec) do |report, model, _dir|
      assert_equal "blocked_uncertain", report["status"], report.inspect
      assert_equal true, report["checked"]
      assert_equal [81, 81], report["child_exit_codes"]
      assert_equal true, report["local_a_rows_identical"]
      assert_equal true, report["local_a_bitwise_identical"]
      assert_equal report["local_a_commit"], report["local_a_abort"]
      assert_equal [[14, 5]], report["local_a_commit"]["prepared_tx"]
      assert_equal [[1, 10]], report["local_a_commit"]["accounts"]
      assert_equal 10, report["local_a_balance"]
      assert_equal 5, report["local_a_prepared_delta"]
      assert_equal "COMMIT", report["coordinator_decision_commit_crash"]
      assert_nil report["coordinator_decision_abort_crash"]
      assert_equal ["COMMIT", "ABORT"], report["global_decisions"]
      assert_equal "COMMIT", report["commit_decision"]
      assert_equal "ABORT", report["abort_decision"]
      assert_equal "two_pc_prepared_uncertain_blocking", report["lean_theorem"]
      assert_equal "proved", report.dig("certificate", "status")
      assert_unknowns(report)
      assert_includes model.lean(report), "two_pc_prepared_uncertain_blocking"
    end

    Dir.mktmpdir do |dir|
      model_path = File.join(dir, "blocking.json")
      File.binwrite(model_path, JSON.generate(spec))
      out_dir = File.join(dir, "blocking_out")
      tool = File.expand_path("../tools/gen_three_shard_2pc.rb", __dir__)
      out, err, status = Open3.capture3(RbConfig.ruby, tool, model_path, out_dir)
      assert_equal 1, status.exitstatus, out + err
      assert File.file?(File.join(out_dir, "report.json"))
      assert File.file?(File.join(out_dir, "three_shard_2pc.lean"))
      saved = JSON.parse(File.binread(File.join(out_dir, "report.json")))
      assert_equal "blocked_uncertain", saved["status"]
      assert_equal "proved", saved.dig("certificate", "status")
    end
  end

  def test_invalid_inputs_tampered_lean_and_unknown_boundaries
    tool = File.expand_path("../tools/gen_three_shard_2pc.rb", __dir__)
    Dir.mktmpdir do |dir|
      bad_json = File.join(dir, "bad.json")
      File.binwrite(bad_json, "{not json")
      bad_out = File.join(dir, "bad_out")
      out, err, status = Open3.capture3(RbConfig.ruby, tool, bad_json, bad_out)
      assert_equal 2, status.exitstatus, out + err
      refute Dir.exist?(bad_out)

      nonzero = File.join(dir, "nonzero.json")
      File.binwrite(nonzero, JSON.generate("protocol" => "commit_after_coord_crash",
                                           "initial" => {"a" => 10, "b" => 10, "c" => 10},
                                           "deltas" => {"a" => 5, "b" => -4, "c" => 0}))
      out2, err2, status2 = Open3.capture3(RbConfig.ruby, tool, nonzero, File.join(dir, "nonzero_out"))
      assert_equal 2, status2.exitstatus, out2 + err2
      assert_raises(ArgumentError) do
        RailsFormal::GenThreeShard2pc.new("protocol" => "commit_after_coord_crash",
                                          "initial" => {"a" => 10, "b" => 10, "c" => 10},
                                          "deltas" => {"a" => 5, "b" => -4, "c" => 0})
      end
      assert_raises(ArgumentError) do
        RailsFormal::GenThreeShard2pc.new("protocol" => "unsupported_protocol")
      end
    end

    spec = {"protocol" => "commit_after_coord_crash",
            "initial" => {"a" => 10, "b" => 10, "c" => 10},
            "deltas" => {"a" => 5, "b" => -5, "c" => 0}}
    with_report(spec) do |report, model, dir|
      tampered = JSON.parse(JSON.generate(report))
      tampered["final_total"] = report["final_total"] + 1
      cert = RailsFormal::GenAudit.verify(dir, "tampered_three_shard_2pc.lean", model.lean(tampered))
      refute_equal "proved", cert["status"], cert.inspect
      assert_equal "unknown", cert["status"], cert.inspect
    end

    UNKNOWN_FIELDS.each do |key|
      assert_equal "unknown", RailsFormal::GenThreeShard2pc::UNKNOWNS.fetch(key)
    end
  end
end
