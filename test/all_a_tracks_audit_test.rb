# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/all_a_tracks_audit"

class AllATracksAuditTest < Minitest::Test
  REPO_ROOT = File.expand_path("..", __dir__)
  TOOL = File.expand_path("../tools/all_a_tracks_audit.rb", __dir__)

  def test_full_all_a_tracks_audit_verifies_30_theorems_and_6_live_areas
    Dir.mktmpdir("w210_audit_") do |dir|
      report = RailsFormal::AllATracksAudit.run_audit(dir, root: REPO_ROOT, run_runtime: true)

      assert_equal "verified_bounded", report["status"], report.inspect
      assert_equal true, report["account_id_redacted"]
      assert_equal true, report["user_paths_redacted"]
      assert_equal false, report["normative_approved"]
      assert_equal "not_run", report["human_understanding_evaluation"]
      assert_equal "executed_live_postgresql_18", report["live_postgresql_server_execution"]
      assert_equal "blocked_not_installed", report["live_mysql_server_execution"]
      assert_equal "blocked_not_installed", report["live_redis_kafka_server_execution"]
      assert_equal "unknown", report["whole_program_unconditional_decision"]

      lean = report.fetch("lean_axiom_audit")
      assert_equal "proved", lean["status"], lean.inspect
      assert_equal 5, lean["module_count"]
      assert_equal 30, lean["expected_theorems"]
      assert_equal 30, lean["verified_theorems"]
      assert_equal [], lean["forbidden_tokens"]
      assert_equal [], lean["missing_theorems"]
      assert_equal [], lean["nonstandard_axioms"]
      assert_equal [], lean.dig("static_files", "LeanRuby/Emit/Expr.lean", "forbidden_tokens")
      assert_equal [], lean.dig("static_files", "LeanRuby/Emit/Tail.lean", "forbidden_tokens")

      probes = report.fetch("runtime_probes")
      assert_equal 6, probes.size
      %w[
        W204_cap_tail_total_e2e
        W205_cruby_insns_def_extended
        W206_cloudflare_do_queues
        W207_postgresql_live_mvcc
        W208_oss_rails_benchmark
        W209_worktree_hygiene_audit
      ].each do |key|
        assert_equal "verified", probes.dig(key, "status"), "probe #{key} failed: #{probes[key].inspect}"
      end

      assert_equal 0, probes.dig("W204_cap_tail_total_e2e", "total_partial_count")
      assert_equal 12, probes.dig("W205_cruby_insns_def_extended", "parsed_count")
      assert_equal "refuted", probes.dig("W205_cruby_insns_def_extended", "bad_arity_counterexample")
      assert_equal "unknown", probes.dig("W205_cruby_insns_def_extended", "unmodeled_helper_fail_closed")
      assert_equal "refuted", probes.dig("W206_cloudflare_do_queues", "eviction_counterexample")
      assert_equal "unknown", probes.dig("W206_cloudflare_do_queues", "cross_do_fail_closed")
      assert_equal [], probes.dig("W206_cloudflare_do_queues", "pii_leaks")
      assert_equal "40001", probes.dig("W207_postgresql_live_mvcc", "ssi_sqlstate")
      assert_equal "refuted", probes.dig("W207_postgresql_live_mvcc", "write_skew_counterexample")
      assert_equal "executed_live_postgresql_18", probes.dig("W207_postgresql_live_mvcc", "live_postgresql_server_execution")
      assert_equal "blocked_not_installed", probes.dig("W207_postgresql_live_mvcc", "live_mysql_server_execution")
      assert_equal "refuted", probes.dig("W208_oss_rails_benchmark", "regression_counterexample")
      assert_equal "unknown", probes.dig("W208_oss_rails_benchmark", "unseen_oss_fail_closed")
      assert_equal "not_run", probes.dig("W208_oss_rails_benchmark", "human_understanding_evaluation")
      assert_equal false, probes.dig("W208_oss_rails_benchmark", "normative_approved")
      assert_equal true, probes.dig("W209_worktree_hygiene_audit", "non_destructive")
      assert_equal 0, probes.dig("W209_worktree_hygiene_audit", "destructive_actions_performed")

      json_path = File.join(dir, "all_a_tracks_audit.json")
      assert File.file?(json_path)
      raw = File.binread(json_path)
      assert_equal [], RailsFormal::AllATracksAudit.scan_pii_leaks(raw)
      parsed = JSON.parse(raw)
      assert_equal "verified_bounded", parsed["status"]
    end
  end

  def test_tampered_partial_in_tail_and_sorry_in_pg_are_rejected
    Dir.mktmpdir("w210_tamper_") do |dir|
      tampered_tail = File.join(dir, "Tail.lean")
      tail_src = File.read(File.join(REPO_ROOT, "LeanRuby/Emit/Tail.lean"), encoding: "UTF-8")
      File.write(tampered_tail, tail_src.sub(/\bdef hasAnySelfCall\b/, "partial def hasAnySelfCall"), encoding: "UTF-8")

      report1 = RailsFormal::AllATracksAudit.run_audit(
        File.join(dir, "out1"),
        root: REPO_ROOT,
        file_overrides: { "LeanRuby/Emit/Tail.lean" => tampered_tail },
        run_runtime: false
      )
      assert_equal "rejected", report1["status"], report1.inspect
      assert_includes report1.dig("lean_axiom_audit", "forbidden_tokens"), "LeanRuby/Emit/Tail.lean:partial"

      tampered_pg = File.join(dir, "PostgresqlLiveMvcc.lean")
      pg_src = File.read(File.join(REPO_ROOT, "Rails/PostgresqlLiveMvcc.lean"), encoding: "UTF-8")
      File.write(tampered_pg, "#{pg_src}\ntheorem injected_bad : False := by sorry\n", encoding: "UTF-8")

      report2 = RailsFormal::AllATracksAudit.run_audit(
        File.join(dir, "out2"),
        root: REPO_ROOT,
        file_overrides: { "Rails/PostgresqlLiveMvcc.lean" => tampered_pg },
        run_runtime: false
      )
      assert_equal "rejected", report2["status"], report2.inspect
      assert_includes report2.dig("lean_axiom_audit", "forbidden_tokens"), "Rails/PostgresqlLiveMvcc.lean:sorry"
    end
  end

  def test_cli_exits_zero_and_rejects_bad_args
    out_bad, _err_bad, status_bad = Open3.capture3(RbConfig.ruby, TOOL)
    assert_equal 2, status_bad.exitstatus, out_bad

    Dir.mktmpdir("w210_cli_") do |dir|
      out, err, status = Open3.capture3(RbConfig.ruby, TOOL, dir)
      assert_equal 0, status.exitstatus, "stdout=#{out}\nstderr=#{err}"
      summary = JSON.parse(out)
      assert_equal "verified_bounded", summary["status"]
      assert_equal true, summary["account_id_redacted"]
      assert_equal true, summary["user_paths_redacted"]
      assert_equal false, summary["normative_approved"]
      assert_equal "not_run", summary["human_understanding_evaluation"]
      assert_equal "executed_live_postgresql_18", summary["live_postgresql_server_execution"]
      assert_equal "blocked_not_installed", summary["live_mysql_server_execution"]
      assert_equal "blocked_not_installed", summary["live_redis_kafka_server_execution"]
      assert_equal "unknown", summary["whole_program_unconditional_decision"]
      assert_equal 5, summary["lean_modules"]
      assert_equal 30, summary["lean_theorems"]
      assert_equal 6, summary["areas_verified"]
      assert_equal 6, summary["areas_total"]
    end
  end
end
