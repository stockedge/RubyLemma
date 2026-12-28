require "minitest/autorun"
require "tmpdir"
require "json"
require "open3"
require "rbconfig"
require_relative "../lib/rails_formal/gen_pool_fence"
require_relative "../lib/rails_formal/gen_audit"

class GenPoolFenceTest < Minitest::Test
  BOUNDARIES = %w[
    unbounded_threads
    clock_drift_safety_without_fencing
    os_scheduler_fairness
    external_network_partition_liveness
  ].freeze

  def assert_boundaries_unknown(report)
    BOUNDARIES.each do |key|
      assert_equal "unknown", report[key], "expected #{key} to remain unknown: #{report.inspect}"
    end
  end

  def nested_pool(capacity, limit = nil)
    model = {
      "kind" => "connection_pool",
      "capacity" => capacity,
      "threads" => [
        %w[checkout checkout checkin checkin],
        %w[checkout checkout checkin checkin]
      ]
    }
    model["limit"] = limit if limit
    model
  end

  def test_connection_pool_exhaustion_deadlock_counterexample_and_runtime_replay
    Dir.mktmpdir do |dir|
      report = RailsFormal::GenPoolFence.new(nested_pool(2)).run(dir)
      assert_equal "refuted", report["status"], report.inspect
      assert_equal "pool_exhausted_deadlock", report["reason"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert File.exist?(File.join(dir, "pool_fence.lean"))
      assert_equal "reproduced", report.dig("runtime", "status"), report.inspect
      assert_equal "reproduced", report.dig("replay", "status"), report.inspect
      assert_equal "pool_exhausted_timeout", report.dig("runtime", "reason")
      assert_equal "pool_exhausted_timeout", report.dig("runtime", "outcome")
      assert_equal true, report.dig("runtime", "deadlocked")
      assert_equal 0, report.dig("runtime", "final_available")
      assert_equal %w[pool_exhausted_timeout pool_exhausted_timeout],
        report.dig("runtime", "outcomes").values.map(&:last)
      assert_equal [0, 1], report["trace"].map { |event| event["thread"] }.sort
      assert_equal [1, 1], report.dig("final_state", "held")
      assert_equal [1, 1], report.dig("final_state", "pcs")
      assert_equal 0, report.dig("final_state", "available")
      assert_boundaries_unknown(report)
    end
  end

  def test_connection_pool_capacity_sufficient_is_safe_and_completes
    Dir.mktmpdir do |dir|
      report = RailsFormal::GenPoolFence.new(nested_pool(3)).run(dir)
      assert_equal "checked", report["status"], report.inspect
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert File.exist?(File.join(dir, "pool_fence.lean"))
      assert_equal "completed", report.dig("runtime", "status"), report.inspect
      assert_equal "completed", report.dig("runtime", "outcome")
      assert_equal false, report.dig("runtime", "deadlocked")
      assert_equal 3, report.dig("runtime", "final_available")
      assert_equal %w[released released], report.dig("runtime", "results").values
      assert_boundaries_unknown(report)
    end
  end

  def test_unfenced_lease_stale_worker_overwrite_and_sqlite_replay
    model = { "kind" => "fencing_lease", "fenced" => false, "writes" => [[2, 200], [1, 100]] }
    Dir.mktmpdir do |dir|
      report = RailsFormal::GenPoolFence.new(model).run(dir)
      assert_equal "refuted", report["status"], report.inspect
      assert_equal "stale_worker_overwrite", report["reason"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert File.exist?(File.join(dir, "pool_fence.lean"))
      assert_equal "reproduced", report.dig("runtime", "status"), report.inspect
      assert_equal 100, report.dig("runtime", "final_value")
      assert_equal 0, report.dig("runtime", "rejected")
      assert_equal true, report.dig("runtime", "matched")
      assert_equal 100, report.dig("final_state", "value")
      assert_boundaries_unknown(report)
    end
  end

  def test_fenced_lease_rejects_stale_worker_with_sqlite_replay
    model = { "kind" => "fencing_lease", "fenced" => true, "writes" => [[2, 200], [1, 100]] }
    Dir.mktmpdir do |dir|
      report = RailsFormal::GenPoolFence.new(model).run(dir)
      assert_equal "checked", report["status"], report.inspect
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert File.exist?(File.join(dir, "pool_fence.lean"))
      assert_equal 200, report.dig("runtime", "final_value")
      assert_equal 2, report.dig("runtime", "final_token")
      assert_equal 1, report.dig("runtime", "rejected")
      assert_equal true, report.dig("runtime", "matched")
      assert_equal 200, report.dig("final_state", "value")
      assert_equal 1, report.dig("final_state", "rejected")
      assert_boundaries_unknown(report)
    end
  end

  def test_state_limit_invalid_input_and_certificate_tampering
    Dir.mktmpdir do |dir|
      limited = RailsFormal::GenPoolFence.new(nested_pool(2, 1)).run(dir)
      assert_equal "unknown", limited["status"], limited.inspect
      assert_equal "state_limit", limited["reason"]
      assert_equal "unknown", limited.dig("certificate", "status")
      assert File.exist?(File.join(dir, "pool_fence.lean"))
      assert_boundaries_unknown(limited)
    end

    assert_raises(ArgumentError) do
      RailsFormal::GenPoolFence.new(
        { "kind" => "connection_pool", "capacity" => 2, "threads" => [["bogus"]] }
      )
    end
    assert_raises(ArgumentError) do
      RailsFormal::GenPoolFence.new(
        { "kind" => "connection_pool", "capacity" => 0, "threads" => [%w[checkout]] }
      )
    end
    assert_raises(ArgumentError) do
      RailsFormal::GenPoolFence.new(
        { "kind" => "fencing_lease", "fenced" => true, "writes" => [[1]] }
      )
    end
    assert_raises(ArgumentError) do
      RailsFormal::GenPoolFence.new(
        { "kind" => "fencing_lease", "fenced" => "yes", "writes" => [[1, 2]] }
      )
    end

    Dir.mktmpdir do |dir|
      safe = RailsFormal::GenPoolFence.new(nested_pool(3)).run(dir)
      assert_equal "checked", safe["status"]
      path = File.join(dir, "pool_fence.lean")
      original = File.binread(path)
      tampered = original.sub(
        "theorem poolWitnessChecked : poolSafeB 3 poolProgs = true",
        "theorem poolWitnessChecked : poolSafeB 3 poolProgs = false"
      )
      refute_equal original, tampered
      proof = RailsFormal::GenAudit.verify(dir, "tampered.lean", tampered)
      assert_equal "unknown", proof["status"], proof.inspect
    end
  end

  def test_boundaries_and_cli_exit_codes
    tool = File.expand_path("../tools/gen_pool_fence.rb", __dir__)
    ruby = RbConfig.ruby
    Dir.mktmpdir do |dir|
      safe_model = File.join(dir, "safe.json")
      File.write(safe_model, JSON.generate(nested_pool(3)))
      safe_out = File.join(dir, "safe_out")
      _out, err, status = Open3.capture3(ruby, tool, safe_model, safe_out)
      assert_equal 0, status.exitstatus, err
      assert File.exist?(File.join(safe_out, "pool_fence.lean"))
      report = JSON.parse(File.read(File.join(safe_out, "report.json")))
      assert_equal "checked", report["status"]
      assert_equal "proved", report.dig("certificate", "status")
      assert_boundaries_unknown(report)

      refuted_model = File.join(dir, "refuted.json")
      File.write(refuted_model, JSON.generate(
        { "kind" => "fencing_lease", "fenced" => false, "writes" => [[2, 200], [1, 100]] }
      ))
      refuted_out = File.join(dir, "refuted_out")
      _out, _err, status = Open3.capture3(ruby, tool, refuted_model, refuted_out)
      assert_equal 1, status.exitstatus
      report = JSON.parse(File.read(File.join(refuted_out, "report.json")))
      assert_equal "refuted", report["status"]
      assert_equal "proved", report.dig("certificate", "status")
      assert_boundaries_unknown(report)

      unknown_model = File.join(dir, "unknown.json")
      File.write(unknown_model, JSON.generate(nested_pool(2, 1)))
      unknown_out = File.join(dir, "unknown_out")
      _out, _err, status = Open3.capture3(ruby, tool, unknown_model, unknown_out)
      assert_equal 1, status.exitstatus
      report = JSON.parse(File.read(File.join(unknown_out, "report.json")))
      assert_equal "unknown", report["status"]
      assert_equal "state_limit", report["reason"]
      assert_boundaries_unknown(report)

      invalid_model = File.join(dir, "invalid.json")
      File.write(invalid_model, JSON.generate(
        { "kind" => "connection_pool", "capacity" => 2, "threads" => [["unknown_op"]] }
      ))
      _out, _err, status = Open3.capture3(
        ruby, tool, invalid_model, File.join(dir, "invalid_out")
      )
      assert_equal 2, status.exitstatus

      malformed = File.join(dir, "malformed.json")
      File.write(malformed, "{not json")
      _out, _err, status = Open3.capture3(
        ruby, tool, malformed, File.join(dir, "malformed_out")
      )
      assert_equal 2, status.exitstatus
    end
  end
end
