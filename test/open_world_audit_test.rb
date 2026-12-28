# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/open_world_audit"

class OpenWorldAuditTest < Minitest::Test
  REPO_ROOT = File.expand_path("..", __dir__)
  TOOL = File.expand_path("../tools/open_world_audit.rb", __dir__)

  def test_full_open_world_expansion_audit_verifies_34_theorems_zero_partial_and_5_live_probes
    Dir.mktmpdir("w187_audit_") do |dir|
      report = RailsFormal::OpenWorldAudit.run_audit(dir, root: REPO_ROOT, run_runtime: true)

      assert_equal "verified_bounded", report["status"], report.inspect
      assert_equal 0, report["expr_lean_partial_count"]
      assert_equal "unknown", report["whole_program_unconditional_decision"]

      lean = report.fetch("lean_axiom_audit")
      assert_equal "proved", lean["status"], lean.inspect
      assert_equal 5, lean["module_count"]
      assert_equal 34, lean["expected_theorems"]
      assert_equal 34, lean["verified_theorems"]
      assert_equal [], lean["forbidden_tokens"]
      assert_equal [], lean["missing_theorems"]
      assert_equal [], lean["nonstandard_axioms"]
      assert_equal 0, lean["expr_lean_partial_count"]

      probes = report.fetch("runtime_probes")
      assert_equal 5, probes.size
      %w[
        W182_total_print_expr
        W183_open_broker_sync
        W184_open_raft_paxos
        W185_open_non_struct_matcher
        W186_open_sql_triggers
      ].each do |key|
        assert_equal "verified", probes.dig(key, "status"), "probe #{key} failed: #{probes[key].inspect}"
      end

      assert_equal "refuted", probes.dig("W183_open_broker_sync", "volatile_loss_counterexample")
      assert_equal "violated", probes.dig("W184_open_raft_paxos", "unsafe_split_brain_counterexample")
      assert_equal "unknown", probes.dig("W185_open_non_struct_matcher", "unmodeled_arbitrary_fail_closed")
      assert_equal "unknown", probes.dig("W186_open_sql_triggers", "unmodeled_udf_fail_closed")

      boundaries = report.fetch("open_world_unknown_boundaries")
      assert_operator boundaries.size, :>=, 17
      boundaries.each do |name, value|
        assert_equal "unknown", value, "open-world boundary #{name} must stay unknown"
      end

      json_path = File.join(dir, "open_world_audit.json")
      assert File.file?(json_path)
      parsed = JSON.parse(File.binread(json_path))
      assert_equal "verified_bounded", parsed["status"]
    end
  end

  def test_tampered_partial_expr_lean_is_rejected
    Dir.mktmpdir("w187_tamper_") do |dir|
      tampered = File.join(dir, "Expr.lean")
      src = File.read(File.join(REPO_ROOT, "LeanRuby/Emit/Expr.lean"), encoding: "UTF-8")
      mutated = src.sub("def printExpr", "partial def printExpr")
      refute_equal src, mutated
      File.write(tampered, mutated, encoding: "UTF-8")

      report = RailsFormal::OpenWorldAudit.run_audit(dir, root: REPO_ROOT, expr_path: tampered, run_runtime: false)
      assert_equal "rejected", report["status"], report.inspect
      assert_operator report["expr_lean_partial_count"], :>=, 1
      assert_equal "rejected", report.dig("lean_axiom_audit", "status")
    end
  end

  def test_cli_exits_zero_and_rejects_bad_args
    out_bad, _err_bad, status_bad = Open3.capture3(RbConfig.ruby, TOOL)
    assert_equal 2, status_bad.exitstatus, out_bad

    Dir.mktmpdir("w187_cli_") do |dir|
      out, err, status = Open3.capture3(RbConfig.ruby, TOOL, dir)
      assert_equal 0, status.exitstatus, "stdout=#{out}\nstderr=#{err}"
      summary = JSON.parse(out)
      assert_equal "verified_bounded", summary["status"]
      assert_equal 0, summary["expr_lean_partial_count"]
      assert_equal "unknown", summary["whole_program_unconditional_decision"]
      assert_equal 5, summary["lean_modules"]
      assert_equal 34, summary["lean_theorems"]
      assert_equal 5, summary["areas_verified"]
      assert_equal 5, summary["areas_total"]
    end
  end
end
