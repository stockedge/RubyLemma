# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/frontier_audit"

class FrontierAuditTest < Minitest::Test
  REPO_ROOT = File.expand_path("..", __dir__)
  TOOL = File.expand_path("../tools/frontier_audit.rb", __dir__)

  def test_full_frontier_audit_verifies_31_theorems_and_5_live_areas
    Dir.mktmpdir("w198_audit_") do |dir|
      report = RailsFormal::FrontierAudit.run_audit(dir, root: REPO_ROOT, run_runtime: true)

      assert_equal "verified_bounded", report["status"], report.inspect
      assert_equal false, report["normative_approved"]
      assert_equal "not_run", report["live_ai_comparison"]
      assert_equal "not_run", report["human_understanding_evaluation"]
      assert_equal "blocked_not_installed", report["live_postgresql_server_execution"]
      assert_equal "unknown", report["whole_program_unconditional_decision"]

      lean = report.fetch("lean_axiom_audit")
      assert_equal "proved", lean["status"], lean.inspect
      assert_equal 5, lean["module_count"]
      assert_equal 31, lean["expected_theorems"]
      assert_equal 31, lean["verified_theorems"]
      assert_equal [], lean["forbidden_tokens"]
      assert_equal [], lean["missing_theorems"]
      assert_equal [], lean["nonstandard_axioms"]

      probes = report.fetch("runtime_probes")
      assert_equal 5, probes.size
      %w[
        W193_cap_full_print_expr
        W194_native_ruby_cext
        W195_deep_cruby_cvm_ext
        W196_frontier_consensus_mvcc
        W197_frontier_rails_eval
      ].each do |key|
        assert_equal "verified", probes.dig(key, "status"), "probe #{key} failed: #{probes[key].inspect}"
      end

      assert_equal "refuted", probes.dig("W194_native_ruby_cext", "aliased_corruption_counterexample")
      assert_equal "unknown", probes.dig("W194_native_ruby_cext", "opaque_so_fail_closed")
      assert_equal "refuted", probes.dig("W195_deep_cruby_cvm_ext", "stack_overflow_counterexample")
      assert_equal "unknown", probes.dig("W195_deep_cruby_cvm_ext", "fiber_fail_closed")
      assert_equal "refuted", probes.dig("W196_frontier_consensus_mvcc", "mvcc_write_skew_counterexample")
      assert_equal "blocked_not_installed", probes.dig("W196_frontier_consensus_mvcc", "live_postgresql_server_execution")
      assert_equal "not_run", probes.dig("W197_frontier_rails_eval", "live_ai_comparison")
      assert_equal "not_run", probes.dig("W197_frontier_rails_eval", "human_understanding_evaluation")
      assert_equal false, probes.dig("W197_frontier_rails_eval", "normative_approved")

      boundaries = report.fetch("honest_boundaries")
      assert_equal 17, boundaries.size
      assert_equal "blocked_not_installed", boundaries["live_postgresql_server_execution"]
      assert_equal "blocked_not_installed", boundaries["live_mysql_server_execution"]
      assert_equal "blocked_not_installed", boundaries["live_redis_kafka_server_execution"]
      assert_equal "not_run", boundaries["live_ai_comparison"]
      assert_equal "not_run", boundaries["human_understanding_evaluation"]
      assert_equal "unknown", boundaries["whole_program_unconditional_decision"]

      json_path = File.join(dir, "frontier_audit.json")
      assert File.file?(json_path)
      parsed = JSON.parse(File.binread(json_path))
      assert_equal "verified_bounded", parsed["status"]
    end
  end

  def test_tampered_sorry_in_native_cext_is_rejected
    Dir.mktmpdir("w198_tamper_") do |dir|
      tampered = File.join(dir, "NativeRubyCExt.lean")
      src = File.read(File.join(REPO_ROOT, "Rails/NativeRubyCExt.lean"), encoding: "UTF-8")
      File.write(tampered, "#{src}\ntheorem injected_bad : False := by sorry\n", encoding: "UTF-8")

      report = RailsFormal::FrontierAudit.run_audit(
        dir,
        root: REPO_ROOT,
        file_overrides: { "Rails/NativeRubyCExt.lean" => tampered },
        run_runtime: false
      )
      assert_equal "rejected", report["status"], report.inspect
      assert_equal "rejected", report.dig("lean_axiom_audit", "status")
      refute_empty report.dig("lean_axiom_audit", "forbidden_tokens")
    end
  end

  def test_cli_exits_zero_and_rejects_bad_args
    out_bad, _err_bad, status_bad = Open3.capture3(RbConfig.ruby, TOOL)
    assert_equal 2, status_bad.exitstatus, out_bad

    Dir.mktmpdir("w198_cli_") do |dir|
      out, err, status = Open3.capture3(RbConfig.ruby, TOOL, dir)
      assert_equal 0, status.exitstatus, "stdout=#{out}\nstderr=#{err}"
      summary = JSON.parse(out)
      assert_equal "verified_bounded", summary["status"]
      assert_equal false, summary["normative_approved"]
      assert_equal "not_run", summary["live_ai_comparison"]
      assert_equal "not_run", summary["human_understanding_evaluation"]
      assert_equal "blocked_not_installed", summary["live_postgresql_server_execution"]
      assert_equal "unknown", summary["whole_program_unconditional_decision"]
      assert_equal 5, summary["lean_modules"]
      assert_equal 31, summary["lean_theorems"]
      assert_equal 5, summary["areas_verified"]
      assert_equal 5, summary["areas_total"]
    end
  end
end
