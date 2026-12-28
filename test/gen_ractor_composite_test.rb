# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "json"
require "open3"
require "rbconfig"
require_relative "../lib/rails_formal/gen_ractor_composite"
require_relative "../lib/rails_formal/gen_audit"

class GenRactorCompositeTest < Minitest::Test
  BOUNDARIES = %w[
    unbounded_threads
    os_scheduler_fairness
    external_broker_exactly_once
    ractor_runtime_soundness
  ].freeze
  TOOL = File.expand_path("../tools/gen_ractor_composite.rb", __dir__)

  def assert_boundaries_unknown(report)
    BOUNDARIES.each do |key|
      assert_equal "unknown", report[key], "expected #{key} to remain unknown: #{report.inspect}"
    end
  end

  def run_model(model)
    Dir.mktmpdir do |dir|
      report = RailsFormal::GenRactorComposite.new(model).run(dir)
      yield report, dir if block_given?
      report
    end
  end

  def test_ractor_isolation_boundary
    report = run_model({ "kind" => "ractor_isolation" }) do |rep, dir|
      assert File.exist?(File.join(dir, "ractor_composite.lean"))
      assert_equal "proved", rep.dig("certificate", "status"), rep.inspect
    end
    assert_equal "checked", report["status"], report.inspect
    assert_equal "proved", report.dig("certificate", "status"), report.inspect
    assert_equal RUBY_VERSION, report.dig("runtime", "runtime_version")
    runtime = report.fetch("runtime")
    assert_equal "completed", runtime["status"], runtime.inspect
    assert_equal true, runtime.dig("shareable", "integer")
    assert_equal true, runtime.dig("shareable", "frozen_string")
    assert_equal false, runtime.dig("shareable", "mutable_string")
    assert_equal [42, "shareable-frozen"], runtime.dig("shareable", "received")
    assert_equal true, runtime.dig("isolation_error", "raised")
    assert_equal "Ractor::IsolationError", runtime.dig("isolation_error", "class")
    assert_equal true, runtime.dig("isolation_error", "capture_rejected")
    assert_equal true, runtime.dig("moved_error", "raised")
    assert_equal "Ractor::MovedError", runtime.dig("moved_error", "class")
    assert_equal "moved-payload", runtime.dig("moved_error", "payload")
    assert_boundaries_unknown(report)
  end

  def test_composite_reverse_order_deadlock
    report = run_model({ "kind" => "composite_deadlock", "ordered" => false })
    assert_equal "refuted", report["status"], report.inspect
    assert_equal "composite_deadlock", report["reason"]
    assert_equal "proved", report.dig("certificate", "status"), report.inspect
    assert_equal "reproduced", report.dig("runtime", "status"), report.inspect
    assert_equal "reproduced", report.dig("replay", "status"), report.inspect
    assert_equal true, report.dig("runtime", "deadlocked")
    assert_equal "composite_deadlock_timeout", report.dig("runtime", "outcome")
    refute_empty report["trace"]
    final = report.fetch("final_state")
    assert_equal 0, final["mutexOwner"]
    assert_equal 1, final["poolOwner"]
    assert_equal [1, 1], final["pcs"]
    assert_boundaries_unknown(report)
  end

  def test_composite_unified_order_completes
    report = run_model({ "kind" => "composite_deadlock", "ordered" => true })
    assert_equal "checked", report["status"], report.inspect
    assert_equal "ordered_no_deadlock", report["reason"]
    assert_equal "proved", report.dig("certificate", "status"), report.inspect
    assert_equal "completed", report.dig("runtime", "status"), report.inspect
    assert_equal "completed", report.dig("runtime", "outcome")
    assert_equal false, report.dig("runtime", "deadlocked")
    assert_nil report.dig("runtime", "mutexOwner")
    assert_nil report.dig("runtime", "poolOwner")
    assert_boundaries_unknown(report)
  end

  def test_dlq_conservation_retry_exhaustion_and_ack
    events = [
      { "op" => "enqueue", "id" => 7, "retries" => 1 },
      { "op" => "enqueue", "id" => 8, "retries" => 0 },
      { "op" => "failHead" },
      { "op" => "failHead" },
      { "op" => "ackHead" }
    ]
    report = run_model({ "kind" => "dlq_conservation", "events" => events })
    assert_equal "checked", report["status"], report.inspect
    assert_equal "dlq_conservation", report["reason"]
    assert_equal true, report["conserved"]
    assert_equal "proved", report.dig("certificate", "status"), report.inspect
    assert_equal "completed", report.dig("runtime", "status"), report.inspect
    assert_equal 5, report["steps"].length
    report["steps"].each do |step|
      assert_equal true, step["conserved"], step.inspect
      assert_equal step["totalEnqueued"], step["in_flight_count"] + step["acked_count"] + step["dlq_count"]
    end
    final = report.fetch("final_state")
    assert_equal [7], final["acked"]
    assert_equal [8], final["dlq"]
    assert_equal [], final["inFlight"]
    assert_equal 2, final["totalEnqueued"]
    assert_boundaries_unknown(report)
  end

  def test_state_limit_unknown_and_tampered_certificate
    limited = run_model({ "kind" => "composite_deadlock", "ordered" => false, "limit" => 1 }) do |rep, dir|
      assert File.exist?(File.join(dir, "ractor_composite.lean"))
      assert_equal "unknown", rep.dig("certificate", "status"), rep.inspect
    end
    assert_equal "unknown", limited["status"], limited.inspect
    assert_equal "state_limit", limited["reason"]
    assert_boundaries_unknown(limited)

    Dir.mktmpdir do |dir|
      report = RailsFormal::GenRactorComposite.new({ "kind" => "composite_deadlock", "ordered" => true }).run(dir)
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      path = File.join(dir, "ractor_composite.lean")
      tampered = File.binread(path) + "\ntheorem tamperedFalse : False := by decide +kernel\n"
      proof = RailsFormal::GenAudit.verify(dir, "ractor_composite.lean", tampered)
      assert_equal "unknown", proof["status"], proof.inspect
    end
  end

  def test_cli_exit_codes
    Dir.mktmpdir do |dir|
      cases = [
        [0, { "kind" => "composite_deadlock", "ordered" => true }],
        [1, { "kind" => "composite_deadlock", "ordered" => false }],
        [2, { "kind" => "dlq_conservation" }]
      ]
      cases.each_with_index do |(expected, model), index|
        model_path = File.join(dir, "model#{index}.json")
        out_dir = File.join(dir, "out#{index}")
        File.binwrite(model_path, JSON.generate(model))
        stdout, stderr, status = Open3.capture3(RbConfig.ruby, TOOL, model_path, out_dir)
        assert_equal expected, status.exitstatus, "stdout=#{stdout} stderr=#{stderr}"
        next unless expected != 2
        parsed = JSON.parse(File.binread(File.join(out_dir, "report.json")))
        assert_equal parsed["status"], JSON.parse(stdout)["status"]
        assert File.exist?(File.join(out_dir, "ractor_composite.lean"))
        assert_boundaries_unknown(parsed)
      end

      malformed_path = File.join(dir, "malformed.json")
      File.binwrite(malformed_path, "{not json")
      _stdout, _stderr, status = Open3.capture3(
        RbConfig.ruby, TOOL, malformed_path, File.join(dir, "out_malformed")
      )
      assert_equal 2, status.exitstatus

      _stdout, _stderr, status = Open3.capture3(RbConfig.ruby, TOOL)
      assert_equal 2, status.exitstatus
    end
  end
end
