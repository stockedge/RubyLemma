# frozen_string_literal: true
require "minitest/autorun"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require "sqlite3"
require_relative "../lib/rails_formal/gen_multi_db_rails"

class GenMultiDbRailsTest < Minitest::Test
  UNKNOWN_FIELDS = %w[
    external_db_engine_correctness
    power_loss_durability
    partition_tolerant_strong_consistency
    arbitrary_sql_equivalence
  ].freeze

  TOOL = File.expand_path("../tools/gen_multi_db_rails.rb", __dir__)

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
      yield status.exitstatus, report, File.join(out_dir, "multi_db_rails.lean"), out, err
    end
  end

  def sqlite_balance(path)
    db = SQLite3::Database.new(path, readonly: true)
    value = db.get_first_value("SELECT balance FROM accounts WHERE id = 1")
    db.close
    value
  end

  def test_ar_balanced_transfer_real_activerecord_notifications
    spec = {
      "scenario" => "ar_balanced_transfer",
      "initial" => { "a" => 10, "b" => 20 },
      "amount" => 5
    }
    run_cli(spec) do |code, report, lean_path, out, err|
      assert_equal 0, code, out + err
      assert report, "report.json missing"
      assert_equal "checked", report["status"], report.inspect
      assert_equal true, report["checked"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_equal "activerecord", report["runtime"]
      assert_match(/\A8\./, report["active_record_version"])
      assert_equal [5, 25], [report["final_a"], report["final_b"]]
      assert_equal 30, report["final_total"]
      assert_equal 30, report["initial_total"]
      assert_equal true, report["sum_preserved"]
      assert_equal true, report["events_match_db"]
      assert_equal [
        { "kind" => "beginTx", "shard" => 0 },
        { "kind" => "update", "shard" => 0, "delta" => -5 },
        { "kind" => "commitTx", "shard" => 0 },
        { "kind" => "beginTx", "shard" => 1 },
        { "kind" => "update", "shard" => 1, "delta" => 5 },
        { "kind" => "commitTx", "shard" => 1 }
      ], report["ar_events"]
      assert_equal [
        { "shard" => 0, "outcome" => "commit" },
        { "shard" => 1, "outcome" => "commit" }
      ], report["transaction_outcomes"]
      assert_operator report.dig("notification_counts", "sql"), :>, 0
      assert_equal 2, report.dig("notification_counts", "transaction")
      assert_equal false, report["sql_text_stored"]
      raw = JSON.generate(report)
      refute_includes raw, "UPDATE \"accounts\""
      refute_includes raw, "SELECT \"accounts\""
      refute_includes raw, "BEGIN immediate TRANSACTION"
      assert File.file?(lean_path)
      assert_includes File.read(lean_path), "ar_balanced_dual_commit_preserves_total"
      assert_unknowns(report)

      out_dir = File.dirname(lean_path)
      assert_equal 5, sqlite_balance(File.join(out_dir, "ar_shard_a.sqlite3"))
      assert_equal 25, sqlite_balance(File.join(out_dir, "ar_shard_b.sqlite3"))
    end
  end

  def test_ar_rollback_isolation_real_activerecord_notifications
    spec = {
      "scenario" => "ar_rollback_isolation",
      "initial" => { "a" => 10, "b" => 20 },
      "amount" => 4
    }
    run_cli(spec) do |code, report, lean_path, out, err|
      assert_equal 0, code, out + err
      assert_equal "checked", report["status"], report.inspect
      assert_equal true, report["checked"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_equal "activerecord", report["runtime"]
      assert_match(/\A8\./, report["active_record_version"])
      assert_equal [10, 20], [report["final_a"], report["final_b"]]
      assert_equal true, report["balances_preserved"]
      assert_equal true, report["rollback_observed"]
      assert_equal true, report["events_match_db"]
      assert_equal [
        { "kind" => "beginTx", "shard" => 0 },
        { "kind" => "update", "shard" => 0, "delta" => -4 },
        { "kind" => "rollbackTx", "shard" => 0 }
      ], report["ar_events"]
      assert_equal [{ "shard" => 0, "outcome" => "rollback" }], report["transaction_outcomes"]
      assert_unknowns(report)
      assert_includes File.read(lean_path), "ar_rollback_restores_shard"

      out_dir = File.dirname(lean_path)
      assert_equal 10, sqlite_balance(File.join(out_dir, "ar_shard_a.sqlite3"))
      assert_equal 20, sqlite_balance(File.join(out_dir, "ar_shard_b.sqlite3"))
    end
  end

  def test_three_pc_no_partition_converges_and_preserves_total
    spec = {
      "scenario" => "three_pc_no_partition",
      "initial" => { "a" => 10, "b" => 10 },
      "deltas" => { "a" => 5, "b" => -5 }
    }
    run_cli(spec) do |code, report, lean_path, out, err|
      assert_equal 0, code, out + err
      assert_equal "checked", report["status"], report.inspect
      assert_equal true, report["checked"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_equal "committed", report["phase_a"]
      assert_equal "committed", report["phase_b"]
      assert_equal [15, 5], [report["final_a"], report["final_b"]]
      assert_equal 20, report["final_total"]
      assert_equal 20, report["initial_total"]
      assert_equal true, report["sum_preserved"]
      lean = File.read(lean_path)
      assert_includes lean, "three_pc_no_partition_precommit_safe"
      assert_includes lean, "three_pc_no_partition_waiting_abort_safe"
      assert_unknowns(report)
    end
  end

  def test_three_pc_partition_split_brain_counterexample_exits_one
    spec = {
      "scenario" => "three_pc_partition_split_brain",
      "initial" => { "a" => 10, "b" => 10 },
      "delta" => 5
    }
    run_cli(spec) do |code, report, lean_path, out, err|
      assert_equal 1, code, out + err
      assert_equal "violated", report["status"], report.inspect
      assert_equal true, report["violated"]
      assert_equal true, report["split_brain"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_equal "committed", report["phase_a"]
      assert_equal "aborted", report["phase_b"]
      assert_equal [15, 10], [report["final_a"], report["final_b"]]
      assert_equal 25, report["final_total"]
      assert_equal 20, report["initial_total"]
      assert_equal false, report["sum_preserved"]
      assert_equal 5, report["difference"]
      lean = File.read(lean_path)
      assert_includes lean, "three_pc_partition_split_brain_exists"
      assert_includes lean, "concreteSplitBrainState"
      assert_unknowns(report)
    end
  end

  def test_invalid_inputs_tampered_lean_and_unknown_boundaries
    Dir.mktmpdir do |dir|
      malformed = File.join(dir, "malformed.json")
      File.binwrite(malformed, "{not json")
      invalid_out = File.join(dir, "malformed_out")
      _out, _err, status = Open3.capture3(RbConfig.ruby, TOOL, malformed, invalid_out)
      assert_equal 2, status.exitstatus
      refute Dir.exist?(invalid_out)

      bad_specs = [
        { "scenario" => "unsupported_scenario" },
        { "scenario" => "ar_balanced_transfer", "amount" => 0 },
        { "scenario" => "three_pc_no_partition", "deltas" => { "a" => 5, "b" => -4 } },
        { "scenario" => "three_pc_partition_split_brain", "delta" => 0 }
      ]
      bad_specs.each_with_index do |spec, index|
        path = File.join(dir, "bad_#{index}.json")
        File.binwrite(path, JSON.generate(spec))
        out_dir = File.join(dir, "bad_out_#{index}")
        _o, _e, st = Open3.capture3(RbConfig.ruby, TOOL, path, out_dir)
        assert_equal 2, st.exitstatus, spec.inspect
        refute Dir.exist?(out_dir)
        assert_raises(ArgumentError) { RailsFormal::GenMultiDbRails.new(spec) }
      end
    end

    spec = {
      "scenario" => "ar_balanced_transfer",
      "initial" => { "a" => 10, "b" => 20 },
      "amount" => 5
    }
    Dir.mktmpdir do |dir|
      model = RailsFormal::GenMultiDbRails.new(spec)
      report = model.run(dir)
      assert_equal "checked", report["status"]
      tampered = JSON.parse(JSON.generate(report))
      tampered["final_total"] = report["final_total"] + 1
      cert = RailsFormal::GenAudit.verify(dir, "tampered_multi_db_rails.lean", model.lean(tampered))
      assert_equal "unknown", cert["status"], cert.inspect
    end

    spec2 = {
      "scenario" => "three_pc_partition_split_brain",
      "initial" => { "a" => 10, "b" => 10 },
      "delta" => 5
    }
    Dir.mktmpdir do |dir|
      model = RailsFormal::GenMultiDbRails.new(spec2)
      report = model.run(dir)
      assert_equal "violated", report["status"]
      tampered = JSON.parse(JSON.generate(report))
      tampered["final_total"] = report["final_total"] - 5
      cert = RailsFormal::GenAudit.verify(dir, "tampered_split.lean", model.lean(tampered))
      assert_equal "unknown", cert["status"], cert.inspect
    end

    UNKNOWN_FIELDS.each do |key|
      assert_equal "unknown", RailsFormal::GenMultiDbRails::UNKNOWNS.fetch(key)
    end
  end
end
