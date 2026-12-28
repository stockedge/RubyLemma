require "minitest/autorun"
require "tmpdir"
require "json"
require "open3"
require "rbconfig"
require_relative "../lib/rails_formal/gen_sync"
require_relative "../lib/rails_formal/gen_audit"

class GenSyncTest < Minitest::Test
  BOUNDARIES = %w[
    unbounded_threads
    os_scheduler_fairness
    external_broker_exactly_once
    model_correspondence
  ].freeze

  def assert_boundaries_unknown(report)
    BOUNDARIES.each do |key|
      assert_equal "unknown", report[key], "expected #{key} to remain unknown: #{report.inspect}"
    end
  end

  def test_condvar_unguarded_lost_wakeup_counterexample_and_replay
    model = { "kind" => "condvar", "guarded" => false, "threads" => 2 }
    Dir.mktmpdir do |dir|
      report = RailsFormal::GenSync.new(model).run(dir)
      assert_equal "refuted", report["status"], report.inspect
      assert_equal "lost_wakeup", report["reason"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_equal "reproduced", report.dig("runtime", "status"), report.inspect
      assert_equal "reproduced", report.dig("replay", "status"), report.inspect
      assert_equal "timed_out", report.dig("runtime", "outcome")
      refute_empty report["trace"]
      assert File.exist?(File.join(dir, "sync_witness.lean"))
      assert_boundaries_unknown(report)
    end
  end

  def test_condvar_guarded_is_safe_and_completes_in_runtime
    model = { "kind" => "condvar", "guarded" => true, "threads" => 2 }
    Dir.mktmpdir do |dir|
      report = RailsFormal::GenSync.new(model).run(dir)
      assert_equal "checked", report["status"], report.inspect
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_equal "completed", report.dig("runtime", "status"), report.inspect
      assert_equal "completed", report.dig("runtime", "outcome")
      assert_boundaries_unknown(report)
    end
  end

  def test_rwlock_upgrade_deadlock_and_safe_models
    deadlock_model = {
      "kind" => "rwlock",
      "threads" => [
        %w[rlock upgrade wunlock],
        %w[rlock upgrade wunlock]
      ]
    }
    Dir.mktmpdir do |dir|
      report = RailsFormal::GenSync.new(deadlock_model).run(dir)
      assert_equal "refuted", report["status"], report.inspect
      assert_equal "upgrade_deadlock", report["reason"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_equal "reproduced", report.dig("runtime", "status"), report.inspect
      assert_equal true, report.dig("runtime", "deadlocked")
      results = report.dig("runtime", "results")
      assert_equal "deadlock_timeout", results["0"]
      assert_equal "deadlock_timeout", results["1"]
      assert_equal ["acquired", "deadlock_timeout"], report.dig("runtime", "outcomes", "0")
      assert_equal ["acquired", "deadlock_timeout"], report.dig("runtime", "outcomes", "1")
      assert_boundaries_unknown(report)
    end

    [
      [%w[wlock wunlock], %w[wlock wunlock]],
      [%w[rlock runlock], %w[rlock runlock]]
    ].each do |first, second|
      safe_model = { "kind" => "rwlock", "threads" => [first, second] }
      Dir.mktmpdir do |dir|
        report = RailsFormal::GenSync.new(safe_model).run(dir)
        assert_equal "checked", report["status"], report.inspect
        assert_equal "proved", report.dig("certificate", "status"), report.inspect
        assert_equal "completed", report.dig("runtime", "status"), report.inspect
        assert_boundaries_unknown(report)
      end
    end
  end

  def test_dedup_delivery_persistent_and_evicted
    persistent = { "kind" => "dedup_delivery", "eviction" => false, "events" => [1, 2, 1] }
    Dir.mktmpdir do |dir|
      report = RailsFormal::GenSync.new(persistent).run(dir)
      assert_equal "checked", report["status"], report.inspect
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_equal({ "1" => 1, "2" => 1 }, report["effects"])
      assert_equal "completed", report.dig("runtime", "status"), report.inspect
      assert_equal({ "1" => 1, "2" => 1 }, report.dig("runtime", "effects"))
      assert_boundaries_unknown(report)
    end

    evicted = {
      "kind" => "dedup_delivery",
      "eviction" => true,
      "events" => [
        { "op" => "deliver", "id" => 1 },
        { "op" => "evict", "id" => 1 },
        { "op" => "deliver", "id" => 1 }
      ]
    }
    Dir.mktmpdir do |dir|
      report = RailsFormal::GenSync.new(evicted).run(dir)
      assert_equal "refuted", report["status"], report.inspect
      assert_equal "duplicate_effect", report["reason"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_equal({ "1" => 2 }, report["effects"])
      assert_equal "reproduced", report.dig("runtime", "status"), report.inspect
      assert_equal({ "1" => 2 }, report.dig("runtime", "effects"))
      assert_boundaries_unknown(report)
    end
  end

  def test_state_limit_unknown_unsupported_instruction_and_tampering
    limited = { "kind" => "condvar", "guarded" => false, "threads" => 2, "limit" => 1 }
    Dir.mktmpdir do |dir|
      report = RailsFormal::GenSync.new(limited).run(dir)
      assert_equal "unknown", report["status"], report.inspect
      assert_equal "state_limit", report["reason"]
      assert_boundaries_unknown(report)
    end

    assert_raises(ArgumentError) do
      RailsFormal::GenSync.new(
        { "kind" => "rwlock", "threads" => [%w[rlock bogus]] }
      )
    end
    assert_raises(ArgumentError) do
      RailsFormal::GenSync.new(
        { "kind" => "dedup_delivery", "eviction" => false, "events" => [{ "op" => "evict", "id" => 1 }] }
      )
    end

    safe = { "kind" => "condvar", "guarded" => true, "threads" => 2 }
    Dir.mktmpdir do |dir|
      report = RailsFormal::GenSync.new(safe).run(dir)
      assert_equal "checked", report["status"]
      path = File.join(dir, "sync_witness.lean")
      original = File.binread(path)
      tampered = original.sub("cvSafeB true = true", "cvSafeB true = false")
      refute_equal original, tampered
      proof = RailsFormal::GenAudit.verify(dir, "tampered.lean", tampered)
      assert_equal "unknown", proof["status"], proof.inspect
    end

    evicted = { "kind" => "dedup_delivery", "eviction" => true, "events" => [1, 1] }
    Dir.mktmpdir do |dir|
      report = RailsFormal::GenSync.new(evicted).run(dir)
      assert_equal "refuted", report["status"]
      path = File.join(dir, "sync_witness.lean")
      original = File.binread(path)
      tampered = original.sub("countId 1 (runDedup syncOps).effects = 2", "countId 1 (runDedup syncOps).effects = 1")
      refute_equal original, tampered
      proof = RailsFormal::GenAudit.verify(dir, "tampered.lean", tampered)
      assert_equal "unknown", proof["status"], proof.inspect
    end
  end

  def test_boundaries_are_always_unknown_across_statuses
    models = [
      { "kind" => "condvar", "guarded" => false, "threads" => 2 },
      { "kind" => "dedup_delivery", "eviction" => false, "events" => [1] },
      { "kind" => "rwlock", "threads" => [%w[rlock bogus]] }
    ]
    reports = []
    Dir.mktmpdir do |dir|
      reports << RailsFormal::GenSync.new(models[0]).run(File.join(dir, "a"))
      reports << RailsFormal::GenSync.new(models[1]).run(File.join(dir, "b"))
      begin
        RailsFormal::GenSync.new(models[2])
      rescue ArgumentError => e
        reports << { "status" => "invalid", "error" => e.message }
      end
    end
    reports.select { |r| r.key?("status") && r["status"] != "invalid" }.each do |report|
      assert_boundaries_unknown(report)
    end
  end

  def test_cli_report_outputs_and_exit_codes
    tool = File.expand_path("../tools/gen_sync.rb", __dir__)
    ruby = RbConfig.ruby
    Dir.mktmpdir do |dir|
      safe_model = File.join(dir, "safe.json")
      File.write(safe_model, JSON.generate({ "kind" => "condvar", "guarded" => true, "threads" => 2 }))
      safe_out = File.join(dir, "safe_out")
      _out, err, status = Open3.capture3(ruby, tool, safe_model, safe_out)
      assert_equal 0, status.exitstatus, err
      report = JSON.parse(File.read(File.join(safe_out, "report.json")))
      assert_equal "checked", report["status"]
      assert_equal "proved", report.dig("certificate", "status")
      assert File.exist?(File.join(safe_out, "sync_witness.lean"))

      bad_model = File.join(dir, "bad.json")
      File.write(bad_model, JSON.generate({ "kind" => "rwlock", "threads" => [%w[rlock upgrade wunlock], %w[rlock upgrade wunlock]] }))
      bad_out = File.join(dir, "bad_out")
      _out, _err, status = Open3.capture3(ruby, tool, bad_model, bad_out)
      assert_equal 1, status.exitstatus
      report = JSON.parse(File.read(File.join(bad_out, "report.json")))
      assert_equal "refuted", report["status"]
      assert_equal "proved", report.dig("certificate", "status")

      invalid_model = File.join(dir, "invalid.json")
      File.write(invalid_model, JSON.generate({ "kind" => "rwlock", "threads" => [["unknown_op"]] }))
      _out, _err, status = Open3.capture3(ruby, tool, invalid_model, File.join(dir, "invalid_out"))
      assert_equal 2, status.exitstatus

      malformed = File.join(dir, "malformed.json")
      File.write(malformed, "{not json")
      _out, _err, status = Open3.capture3(ruby, tool, malformed, File.join(dir, "malformed_out"))
      assert_equal 2, status.exitstatus
    end
  end
end
