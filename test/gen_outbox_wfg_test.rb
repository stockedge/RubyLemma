# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "json"
require "open3"
require "rbconfig"
require_relative "../lib/rails_formal/gen_outbox_wfg"
require_relative "../lib/rails_formal/gen_audit"

class GenOutboxWfgTest < Minitest::Test
  BOUNDARIES = %w[
    unbounded_threads
    os_scheduler_fairness
    external_broker_exactly_once
    unbounded_retry_without_fairness
  ].freeze
  TOOL = File.expand_path("../tools/gen_outbox_wfg.rb", __dir__)

  def assert_boundaries_unknown(report)
    BOUNDARIES.each do |key|
      assert_equal "unknown", report[key], "expected #{key} to remain unknown: #{report.inspect}"
    end
  end

  def run_model(model)
    Dir.mktmpdir do |dir|
      report = RailsFormal::GenOutboxWfg.new(model).run(dir)
      yield report, dir if block_given?
      report
    end
  end

  def test_wfg_ordered_checked_with_real_threads_and_certificate
    report = run_model({ "kind" => "wfg_ordered" }) do |rep, dir|
      assert File.exist?(File.join(dir, "outbox_wfg.lean"))
      assert_equal "proved", rep.dig("certificate", "status"), rep.inspect
    end
    assert_equal "checked", report["status"], report.inspect
    assert_equal "strict_order_acyclic", report["reason"]
    assert_equal "proved", report.dig("certificate", "status"), report.inspect
    assert_equal 2, report["trace"].length
    assert_equal 2, report["unblocked"]
    assert_equal true, report.dig("final_state", "acyclic")
    assert_equal 2, report.dig("final_state", "unblocked")
    runtime = report.fetch("runtime")
    assert_equal "completed", runtime["status"], runtime.inspect
    assert_equal "completed", runtime["outcome"]
    assert_equal false, runtime["deadlocked"]
    assert_equal RUBY_VERSION, runtime["runtime_version"]
    assert_equal 3, runtime["threads"]
    assert_equal %w[completed completed completed], runtime["thread_results"]
    assert_equal [[0, 1, 2], [0, 1, 2], [0, 1, 2]], runtime["acquired"]
    assert_boundaries_unknown(report)
  end

  def test_wfg_ordered_custom_resources_and_edges
    model = {
      "kind" => "wfg_ordered",
      "resources" => [10, 20, 30, 40],
      "edges" => [[10, 20], [20, 40], [30, 40]],
      "threads" => 2
    }
    report = run_model(model) do |rep, dir|
      assert_equal "proved", rep.dig("certificate", "status"), rep.inspect
      assert File.exist?(File.join(dir, "outbox_wfg.lean"))
    end
    assert_equal "checked", report["status"], report.inspect
    assert_equal 3, report["trace"].length
    assert_equal 40, report["unblocked"]
    assert_equal "completed", report.dig("runtime", "status"), report.inspect
    assert_equal 2, report.dig("runtime", "threads")
    assert_boundaries_unknown(report)
  end

  def test_wfg_cyclic_refuted_deadlock_counterexample_with_threads
    report = run_model({ "kind" => "wfg_cyclic" }) do |rep, dir|
      assert File.exist?(File.join(dir, "outbox_wfg.lean"))
      assert_equal "proved", rep.dig("certificate", "status"), rep.inspect
    end
    assert_equal "refuted", report["status"], report.inspect
    assert_equal "wfg_cycle_deadlock", report["reason"]
    assert_equal true, report["deadlocked"]
    assert_equal 3, report["trace"].length
    assert_equal [0, 1, 2, 0], report.dig("final_state", "cycle")
    assert_equal [], report.dig("final_state", "enabled_threads")
    runtime = report.fetch("runtime")
    assert_equal "reproduced", runtime["status"], runtime.inspect
    assert_equal "reproduced", report.dig("replay", "status"), runtime.inspect
    assert_equal "wfg_cycle_deadlock", runtime["reason"]
    assert_equal "deadlock_timeout", runtime["outcome"]
    assert_equal true, runtime["deadlocked"]
    assert_equal RUBY_VERSION, runtime["runtime_version"]
    assert_equal 3, runtime["threads"]
    assert_equal 3, runtime["alive_threads"]
    assert_equal [0, 1, 2, 0], runtime["cycle"]
    assert_boundaries_unknown(report)
  end

  def test_no_outbox_crash_loses_message_with_exit_83_sqlite_wal
    report = run_model({ "kind" => "no_outbox_crash", "message_id" => 7 }) do |rep, dir|
      assert File.exist?(File.join(dir, "outbox_wfg.lean"))
      assert_equal "proved", rep.dig("certificate", "status"), rep.inspect
    end
    assert_equal "refuted", report["status"], report.inspect
    assert_equal "no_outbox_crash_loses_message", report["reason"]
    assert_equal true, report["lost"]
    assert_equal [7], report.dig("final_state", "committed")
    assert_equal [], report.dig("final_state", "outbox")
    assert_equal [], report.dig("final_state", "published")
    assert_equal true, report.dig("final_state", "crashed")
    runtime = report.fetch("runtime")
    assert_equal "reproduced", runtime["status"], runtime.inspect
    assert_equal "committed_unpublished", runtime["reason"]
    assert_equal "message_lost", runtime["outcome"]
    assert_equal 83, runtime["exit_code"]
    assert_equal 83, runtime["exitstatus"]
    assert_equal 83, runtime["child_exit_code"]
    assert_equal 7, runtime["message_id"]
    assert_equal true, runtime["committed"]
    assert_equal false, runtime["published"]
    assert_equal 1, runtime["committed_count"]
    assert_equal 0, runtime["published_count"]
    assert_equal true, runtime["lost"]
    assert_equal true, runtime["matched"]
    assert_equal "wal", runtime["journal_mode"]
    assert_equal true, runtime["wal"]
    assert_equal RUBY_VERSION, runtime["runtime_version"]
    assert_boundaries_unknown(report)
  end

  def test_outbox_inbox_effectively_once_with_sqlite_wal_and_duplicate_deliveries
    model = {
      "kind" => "outbox_inbox_effectively_once",
      "orders" => [5, 6],
      "deliveries" => [5, 5, 6, 5, 6, 6]
    }
    report = run_model(model) do |rep, dir|
      assert File.exist?(File.join(dir, "outbox_wfg.lean"))
      assert_equal "proved", rep.dig("certificate", "status"), rep.inspect
    end
    assert_equal "checked", report["status"], report.inspect
    assert_equal "effectively_once", report["reason"]
    assert_equal true, report["matched"]
    assert_equal 6, report["trace"].length
    assert_equal [5, 6], report.dig("final_state", "inbox")
    assert_equal [5, 6], report.dig("final_state", "applied")
    assert_equal 2, report.dig("final_state", "effects")
    assert_equal true, report.dig("final_state", "matched")
    runtime = report.fetch("runtime")
    assert_equal "completed", runtime["status"], runtime.inspect
    assert_equal "completed", report.dig("replay", "status"), runtime.inspect
    assert_equal "effectively_once", runtime["reason"]
    assert_equal [5, 6], runtime["orders"]
    assert_equal 6, runtime["delivery_count"]
    assert_equal 4, runtime["duplicate_deliveries"]
    assert_equal 2, runtime["inbox_count"]
    assert_equal 2, runtime["effects"]
    assert_equal [5, 6], runtime["applied"]
    assert_equal true, runtime["matched"]
    assert_equal "wal", runtime["journal_mode"]
    assert_equal "wal", runtime["receiver_journal_mode"]
    assert_equal true, runtime["wal"]
    assert_equal RUBY_VERSION, runtime["runtime_version"]
    assert_equal 2, runtime["trace"].count { |event| event["applied"] }
    assert_equal 4, runtime["trace"].count { |event| event["duplicate"] }
    assert_boundaries_unknown(report)
  end

  def test_state_limit_invalid_input_and_tampered_certificate
    models = [
      { "kind" => "wfg_ordered" },
      { "kind" => "wfg_cyclic" },
      { "kind" => "no_outbox_crash" },
      { "kind" => "outbox_inbox_effectively_once" }
    ]
    models.each do |model|
      Dir.mktmpdir do |dir|
        limited = RailsFormal::GenOutboxWfg.new(model, limit: 1).run(dir)
        assert_equal "unknown", limited["status"], limited.inspect
        assert_equal "state_limit", limited["reason"]
        assert_equal "unknown", limited.dig("certificate", "status")
        assert_equal "skipped", limited.dig("runtime", "status")
        assert File.exist?(File.join(dir, "outbox_wfg.lean"))
        assert_boundaries_unknown(limited)
      end
    end

    assert_raises(ArgumentError) { RailsFormal::GenOutboxWfg.new("not a hash") }
    assert_raises(ArgumentError) { RailsFormal::GenOutboxWfg.new({}) }
    assert_raises(ArgumentError) { RailsFormal::GenOutboxWfg.new({ "kind" => "bogus" }) }
    assert_raises(ArgumentError) do
      RailsFormal::GenOutboxWfg.new({ "kind" => "wfg_ordered", "unknown" => 1 })
    end
    assert_raises(ArgumentError) do
      RailsFormal::GenOutboxWfg.new(
        { "kind" => "wfg_ordered", "resources" => [1, 2], "edges" => [[2, 1]] }
      )
    end
    assert_raises(ArgumentError) do
      RailsFormal::GenOutboxWfg.new(
        { "kind" => "wfg_ordered", "edges" => [[0, 1, 2]] }
      )
    end
    assert_raises(ArgumentError) do
      RailsFormal::GenOutboxWfg.new({ "kind" => "wfg_cyclic", "resources" => 0 })
    end
    assert_raises(ArgumentError) do
      RailsFormal::GenOutboxWfg.new({ "kind" => "wfg_cyclic", "resources" => [1, 2] })
    end
    assert_raises(ArgumentError) do
      RailsFormal::GenOutboxWfg.new({ "kind" => "no_outbox_crash", "message_id" => -1 })
    end
    assert_raises(ArgumentError) do
      RailsFormal::GenOutboxWfg.new({ "kind" => "outbox_inbox_effectively_once", "orders" => [] })
    end
    assert_raises(ArgumentError) do
      RailsFormal::GenOutboxWfg.new(
        { "kind" => "outbox_inbox_effectively_once", "orders" => [1], "deliveries" => [2] }
      )
    end
    assert_raises(ArgumentError) do
      RailsFormal::GenOutboxWfg.new({ "kind" => "wfg_ordered", "limit" => 0 })
    end

    Dir.mktmpdir do |dir|
      safe = RailsFormal::GenOutboxWfg.new({ "kind" => "wfg_ordered" }).run(dir)
      assert_equal "checked", safe["status"]
      path = File.join(dir, "outbox_wfg.lean")
      original = File.binread(path)
      tampered = original.sub(
        "theorem witnessOrderedB : WellOrderedB witnessGraph = true",
        "theorem witnessOrderedB : WellOrderedB witnessGraph = false"
      )
      refute_equal original, tampered
      proof = RailsFormal::GenAudit.verify(dir, "tampered.lean", tampered)
      assert_equal "unknown", proof["status"], proof.inspect
    end
  end

  def test_boundaries_and_cli_exit_codes
    Dir.mktmpdir do |dir|
      cases = [
        [0, { "kind" => "wfg_ordered" }],
        [0, { "kind" => "outbox_inbox_effectively_once", "orders" => [1, 2] }],
        [1, { "kind" => "wfg_cyclic" }],
        [1, { "kind" => "no_outbox_crash" }],
        [1, { "kind" => "wfg_cyclic", "limit" => 1 }]
      ]
      cases.each_with_index do |(expected, model), index|
        model_path = File.join(dir, "model#{index}.json")
        out_dir = File.join(dir, "out#{index}")
        File.binwrite(model_path, JSON.generate(model))
        stdout, stderr, status = Open3.capture3(RbConfig.ruby, TOOL, model_path, out_dir)
        assert_equal expected, status.exitstatus, "stdout=#{stdout} stderr=#{stderr}"
        report = JSON.parse(File.binread(File.join(out_dir, "report.json")))
        assert_equal report["status"], JSON.parse(stdout)["status"]
        assert File.exist?(File.join(out_dir, "outbox_wfg.lean"))
        assert_boundaries_unknown(report)
        if expected.zero?
          assert_equal "checked", report["status"]
          assert_equal "proved", report.dig("certificate", "status")
        end
      end

      invalid_model = File.join(dir, "invalid.json")
      File.binwrite(invalid_model, JSON.generate({ "kind" => "bogus" }))
      _stdout, _stderr, status = Open3.capture3(
        RbConfig.ruby, TOOL, invalid_model, File.join(dir, "invalid_out")
      )
      assert_equal 2, status.exitstatus

      malformed = File.join(dir, "malformed.json")
      File.binwrite(malformed, "{not json")
      _stdout, _stderr, status = Open3.capture3(
        RbConfig.ruby, TOOL, malformed, File.join(dir, "malformed_out")
      )
      assert_equal 2, status.exitstatus

      _stdout, _stderr, status = Open3.capture3(
        RbConfig.ruby, TOOL, File.join(dir, "missing.json"), File.join(dir, "missing_out")
      )
      assert_equal 2, status.exitstatus

      _stdout, _stderr, status = Open3.capture3(RbConfig.ruby, TOOL)
      assert_equal 2, status.exitstatus
    end
  end
end
