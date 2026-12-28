# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/spec_to_pbt_and_stale_sync"

class SpecToPbtAndStaleSyncTest < Minitest::Test
  REPO_ROOT = File.expand_path("..", __dir__)
  TOOL = File.expand_path("../tools/spec_to_pbt_and_stale_sync.rb", __dir__)
  LEAN_FILE = File.join(REPO_ROOT, "Rails", "SpecToPbtAndStaleSync.lean")
  MOD = RailsFormal::SpecToPbtAndStaleSync

  USER_PATH_PATTERN = %r{(?:[A-Za-z]:[/\\]Users[/\\][^/\\\s]+|/(?:home|Users)/[^/\s]+)}i.freeze

  def test_lean_module_pure_ascii_zero_forbidden_and_standard_axioms
    src = File.read(LEAN_FILE, encoding: "UTF-8")
    assert src.ascii_only?, "Rails/SpecToPbtAndStaleSync.lean must be pure ASCII"
    refute_match MOD::FORBIDDEN_CERTIFICATE_TOKENS, src

    Dir.mktmpdir("w238_axioms_") do |dir|
      audit_file = File.join(dir, "audit.lean")
      lines = ["import Rails.SpecToPbtAndStaleSync", ""]
      MOD::LEAN_THEOREMS.each { |t| lines << "#print axioms #{t}" }
      File.binwrite(audit_file, lines.join("\n") + "\n")
      out, err, status = Open3.capture3("lake", "env", "lean", audit_file, chdir: REPO_ROOT)
      assert_equal 0, status.exitstatus, "stdout=#{out}\nstderr=#{err}"
      MOD::LEAN_THEOREMS.each do |thm|
        assert_includes out, "'#{thm}'", "missing axiom report for #{thm}"
      end
      refute_includes out, "sorryAx"
    end
  end

  def test_scenario_1_approved_spec_to_live_pbt_500_trials
    Dir.mktmpdir("w238_s1_") do |dir|
      res = MOD.analyze({ "scenario" => "approved_spec_to_live_pbt_500_trials" }, dir)
      assert_equal "checked", res["status"], res.inspect
      assert_equal "proved", res.dig("certificate", "status"), res.inspect
      assert_equal "fresh", res.dig("freshness", "status")
      assert_equal 0, res.dig("pbt_execution", "failed_count")
      assert_operator res.dig("pbt_execution", "pbt_stats", "total_trials_executed").to_i, :>=, 500
      assert File.file?(File.join(dir, MOD::GENERATED_PBT_FILENAME))
      assert File.file?(File.join(dir, MOD::PR_REPORT_FILENAME))
      assert_equal true, res["user_paths_redacted"]
      assert_equal false, res["normative_approved"]
      assert_equal "not_run", res["human_understanding_evaluation"]
      assert_equal "unknown", res["whole_program_unconditional_decision"]
      refute_match USER_PATH_PATTERN, JSON.generate(res)
    end
  end

  def test_scenario_2_pr_boundary_diff_report_generation
    Dir.mktmpdir("w238_s2_") do |dir|
      res = MOD.analyze({ "scenario" => "pr_boundary_diff_report_generation" }, dir)
      assert_equal "checked", res["status"], res.inspect
      assert_equal "proved", res.dig("certificate", "status"), res.inspect
      assert_equal true, res.dig("pr_boundary_diff", "changed")
      assert_equal 100_000, res.dig("pr_boundary_diff", "exact_boundary_witness")
      assert_equal false, res.dig("pr_boundary_diff", "base_at_witness")
      assert_equal true, res.dig("pr_boundary_diff", "head_at_witness")
      assert File.file?(File.join(dir, MOD::PR_REPORT_FILENAME))
      refute_match USER_PATH_PATTERN, JSON.generate(res)
    end
  end

  def test_scenario_3_mutated_impl_stale_and_pbt_shrunk_counterexample
    Dir.mktmpdir("w238_s3_") do |dir|
      res = MOD.analyze({ "scenario" => "mutated_impl_stale_and_pbt_shrunk_counterexample" }, dir)
      assert_equal "refuted", res["status"], res.inspect
      assert_equal "proved", res.dig("certificate", "status"), res.inspect
      assert_equal "stale", res.dig("freshness", "status")
      assert_includes res.dig("freshness", "stale_artifacts"), "source_sha256"
      shrunk = res.dig("pbt_execution", "pbt_stats", "shrunk_counterexample")
      assert_equal 50, shrunk["price"]
      assert_equal 10, shrunk["rate"]
      refute_match USER_PATH_PATTERN, JSON.generate(res)
    end
  end

  def test_scenario_4_schema_digest_drift_invalidates_freshness
    Dir.mktmpdir("w238_s4_") do |dir|
      res = MOD.analyze({ "scenario" => "schema_digest_drift_invalidates_freshness" }, dir)
      assert_equal "refuted", res["status"], res.inspect
      assert_equal "proved", res.dig("certificate", "status"), res.inspect
      assert_equal "stale", res.dig("freshness", "status")
      assert_equal ["schema_sha256"], res.dig("freshness", "stale_artifacts")
      refute_match USER_PATH_PATTERN, JSON.generate(res)
    end
  end

  def test_scenario_5_unapproved_draft_or_nondeterministic_pbt_fail_closed
    Dir.mktmpdir("w238_s5_") do |dir|
      res = MOD.analyze({ "scenario" => "unapproved_draft_or_nondeterministic_pbt_fail_closed" }, dir)
      assert_equal "unknown", res["status"], res.inspect
      assert_equal "proved", res.dig("certificate", "status"), res.inspect
      assert_equal true, res["fail_closed"]
      assert_equal false, res["normative_approved"]
      refute_match USER_PATH_PATTERN, JSON.generate(res)
    end
  end

  def test_certificate_tamper_rejection_and_redaction
    Dir.mktmpdir("w238_tamper_") do |dir|
      bad_sorry = "import Rails.SpecToPbtAndStaleSync\ntheorem bad : False := by sorry\n"
      r1 = MOD.verify_certificate(dir, "bad.lean", bad_sorry, expected_theorems: ["bad"])
      assert_equal "unknown", r1["status"]
      assert_equal "forbidden_proof_token", r1["reason"]

      missing_imp = "theorem x : True := trivial\n"
      r2 = MOD.verify_certificate(dir, "bad2.lean", missing_imp, expected_theorems: ["x"])
      assert_equal "unknown", r2["status"]
      assert_equal "missing_expected_import", r2["reason"]

      redacted = MOD.redact('C:\Users\alice\work\file.rb /home/bob/app.rb test@example.com Bearer secret123')
      refute_includes redacted, "alice"
      refute_includes redacted, "bob"
      refute_includes redacted, "test@example.com"
      refute_includes redacted, "secret123"
    end
  end

  def test_cli_exit_codes
    _out, _err, st_bad = Open3.capture3(RbConfig.ruby, TOOL)
    assert_equal 2, st_bad.exitstatus

    Dir.mktmpdir("w238_cli_") do |dir|
      s1_file = File.join(dir, "s1.json")
      File.write(s1_file, JSON.generate({ "scenario" => "approved_spec_to_live_pbt_500_trials" }))
      out1, err1, st1 = Open3.capture3(RbConfig.ruby, TOOL, s1_file, File.join(dir, "out1"))
      assert_equal 0, st1.exitstatus, "stdout=#{out1}\nstderr=#{err1}"
      parsed = JSON.parse(out1)
      assert_equal "checked", parsed["status"]
      assert_equal "proved", parsed.dig("certificate", "status")
      refute_match USER_PATH_PATTERN, out1

      s5_file = File.join(dir, "s5.json")
      File.write(s5_file, JSON.generate({ "scenario" => "unapproved_draft_or_nondeterministic_pbt_fail_closed" }))
      out5, err5, st5 = Open3.capture3(RbConfig.ruby, TOOL, s5_file, File.join(dir, "out5"))
      assert_equal 1, st5.exitstatus, "stdout=#{out5}\nstderr=#{err5}"
      assert_equal "unknown", JSON.parse(out5)["status"]
    end
  end
end
