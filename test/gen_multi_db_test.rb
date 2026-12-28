# frozen_string_literal: true
require "minitest/autorun"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require "fileutils"
require_relative "../lib/rails_formal/gen_multi_db"

class GenMultiDbTest < Minitest::Test
  UNKNOWN_FIELDS = %w[
    external_db_engine_correctness
    power_loss_durability
    arbitrary_sql_equivalence
    non_blocking_atomic_commit_under_partition
  ].freeze

  def assert_unknowns(report)
    UNKNOWN_FIELDS.each do |key|
      assert_equal "unknown", report[key], "missing unknown boundary #{key}"
    end
  end

  def with_report(spec)
    Dir.mktmpdir do |dir|
      model = RailsFormal::GenMultiDb.new(spec)
      report = model.run(dir)
      assert File.file?(File.join(dir, "multi_db.lean"))
      yield report, model, dir
    end
  end

  def test_naive_dual_commit_torn_state_and_lean_counterexample
    spec = {"protocol" => "naive_dual_commit", "initial" => {"a" => 10, "b" => 0}, "amount" => 3}
    with_report(spec) do |report, model, dir|
      assert_equal "violated", report["status"], report.inspect
      assert_equal 79, report["child_exit_code"]
      assert_equal 7, report["shard_a_after"]
      assert_equal 0, report["shard_b_after"]
      assert_equal 7, report["torn_total"]
      assert_equal true, report["violated"]
      assert_equal 10, report["initial_total"]
      assert_equal "proved", report.dig("certificate", "status")
      assert File.file?(File.join(dir, "shard_a.sqlite3"))
      assert File.file?(File.join(dir, "shard_b.sqlite3"))
      assert_unknowns(report)
      assert_includes model.lean(report), "naive_dual_commit_torn_state"
    end
  end

  def test_saga_compensation_is_idempotent_and_restores_total
    spec = {"protocol" => "saga_compensation", "initial" => {"a" => 10, "b" => 0}, "amount" => 3,
            "tx_id" => 7}
    with_report(spec) do |report, model, _dir|
      assert_equal "restored", report["status"], report.inspect
      assert_equal 79, report["child_exit_code"]
      assert_equal 7, report["intermediate_a"]
      assert_equal 0, report["intermediate_b"]
      assert_equal 7, report["intermediate_sum"]
      assert_equal true, report["intermediate_visible"]
      runs = report.fetch("compensation_runs")
      assert_equal [1, 0], runs.map { |row| row["compensated"] }
      assert_equal [10, 10], runs.map { |row| row["total"] }
      assert_equal 1, report["compensation_count"]
      assert_equal 10, report["final_total"]
      assert_equal 7, report["tx_id"]
      assert_equal true, report["restored"]
      assert_equal "proved", report.dig("certificate", "status")
      assert_unknowns(report)
      assert_includes model.lean(report), "saga_compensation_idempotent"
    end
  end

  def test_cross_db_write_skew_commits_on_two_independent_sqlite_shards
    spec = {"protocol" => "cross_db_write_skew", "initial" => {"a" => 6, "b" => 6},
            "min_total" => 6, "amount" => 5}
    with_report(spec) do |report, model, _dir|
      assert_equal "violated", report["status"], report.inspect
      assert_equal [6, 6], [report["snapshot_a"], report["snapshot_b"]]
      assert_equal [true, true], report["decisions"]
      assert_nil report["t1_commit_error"]
      assert_nil report["t2_commit_error"]
      assert_equal true, report["t1_commit_succeeded"]
      assert_equal true, report["t2_commit_succeeded"]
      assert_equal true, report["both_commits_succeeded"]
      assert_equal 1, report["t1_state_a"]
      assert_equal 6, report["t1_state_b"]
      assert_equal 1, report["final_a"]
      assert_equal 1, report["final_b"]
      assert_equal 2, report["final_total"]
      assert_equal true, report["violated"]
      assert_equal "proved", report.dig("certificate", "status")
      assert_unknowns(report)
      assert_includes model.lean(report), "cross_db_write_skew_exists"
    end
  end

  def test_serialized_cross_db_rechecks_latest_state_and_preserves_invariant
    spec = {"protocol" => "serialized_cross_db", "initial" => {"a" => 6, "b" => 6},
            "min_total" => 6, "amount" => 5}
    with_report(spec) do |report, model, _dir|
      assert_equal "checked", report["status"], report.inspect
      assert_equal [true, false], report["decisions"]
      assert_equal true, report["t1_guard_passed"]
      assert_equal false, report["t2_guard_passed"]
      steps = report.fetch("steps")
      assert_equal 2, steps.size
      assert_equal [6, 6], [steps[0]["snapshot_a"], steps[0]["snapshot_b"]]
      assert_equal true, steps[0]["guard_passed"]
      assert_equal [1, 6], [steps[0]["db_a_after"], steps[0]["db_b_after"]]
      assert_equal [1, 6], [steps[1]["snapshot_a"], steps[1]["snapshot_b"]]
      assert_equal false, steps[1]["guard_passed"]
      assert_equal [1, 6], [steps[1]["db_a_after"], steps[1]["db_b_after"]]
      assert steps.all? { |step| step["invariant_preserved"] }
      assert_equal 1, report["final_a"]
      assert_equal 6, report["final_b"]
      assert_equal 7, report["final_total"]
      assert_equal true, report["invariant_preserved"]
      assert_equal false, report["violated"]
      assert_equal "proved", report.dig("certificate", "status")
      assert_unknowns(report)
      assert_includes model.lean(report), "serialized_cross_db_preserves_invariant"
    end
  end

  def test_invalid_inputs_and_tampered_lean_certificate
    Dir.mktmpdir do |dir|
      bad_json = File.join(dir, "bad.json")
      File.binwrite(bad_json, "{not json")
      out_dir = File.join(dir, "bad_out")
      tool = File.expand_path("../tools/gen_multi_db.rb", __dir__)
      out, err, status = Open3.capture3(RbConfig.ruby, tool, bad_json, out_dir)
      assert_equal 2, status.exitstatus, out + err
      refute Dir.exist?(out_dir)

      unsupported = File.join(dir, "unsupported.json")
      File.binwrite(unsupported, JSON.generate("protocol" => "unsupported_protocol"))
      out2, err2, status2 = Open3.capture3(RbConfig.ruby, tool, unsupported, File.join(dir, "unsupported_out"))
      assert_equal 2, status2.exitstatus, out2 + err2
      assert_raises(ArgumentError) { RailsFormal::GenMultiDb.new("protocol" => "unsupported_protocol") }
      assert_raises(ArgumentError) do
        RailsFormal::GenMultiDb.new("protocol" => "naive_dual_commit", "initial" => {"a" => 1, "b" => 0}, "amount" => 0)
      end
    end

    spec = {"protocol" => "serialized_cross_db", "initial" => {"a" => 6, "b" => 6},
            "min_total" => 6, "amount" => 5}
    with_report(spec) do |report, model, dir|
      tampered = JSON.parse(JSON.generate(report))
      tampered["final_total"] = report["final_total"] + 1
      cert = RailsFormal::GenAudit.verify(dir, "tampered_multi_db.lean", model.lean(tampered))
      assert_equal "unknown", cert["status"], cert.inspect
      refute cert["status"] == "proved"
    end
  end

  def test_all_declared_unknown_boundaries_are_unknown
    UNKNOWN_FIELDS.each do |key|
      assert_equal "unknown", RailsFormal::GenMultiDb::UNKNOWNS.fetch(key)
    end
  end
end
