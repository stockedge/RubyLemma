# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/deep_verification_audit"

class DeepVerificationAuditTest < Minitest::Test
  REPO_ROOT = File.expand_path("..", __dir__)
  TOOL = File.expand_path("../tools/deep_verification_audit.rb", __dir__)

  def test_full_deep_verification_audit_verifies_24_theorems_and_4_live_areas
    Dir.mktmpdir("w192_audit_") do |dir|
      report = RailsFormal::DeepVerificationAudit.run_audit(dir, root: REPO_ROOT, run_runtime: true)

      assert_equal "verified_bounded", report["status"], report.inspect
      assert_equal false, report["normative_approved"]
      assert_equal "unknown", report["whole_program_unconditional_decision"]

      lean = report.fetch("lean_axiom_audit")
      assert_equal "proved", lean["status"], lean.inspect
      assert_equal 4, lean["module_count"]
      assert_equal 24, lean["expected_theorems"]
      assert_equal 24, lean["verified_theorems"]
      assert_equal [], lean["forbidden_tokens"]
      assert_equal [], lean["missing_theorems"]
      assert_equal [], lean["nonstandard_axioms"]

      probes = report.fetch("runtime_probes")
      assert_equal 4, probes.size
      %w[
        W188_deep_monkey_patch
        W189_deep_cext_ffi
        W190_deep_cruby_cvm
        W191_deep_rails_fullstack
      ].each do |key|
        assert_equal "verified", probes.dig(key, "status"), "probe #{key} failed: #{probes[key].inspect}"
      end

      assert_equal "unknown", probes.dig("W188_deep_monkey_patch", "external_eval_fail_closed")
      assert_equal "refuted", probes.dig("W189_deep_cext_ffi", "uaf_counterexample")
      assert_equal "unknown", probes.dig("W189_deep_cext_ffi", "opaque_binary_fail_closed")
      assert_equal "refuted", probes.dig("W190_deep_cruby_cvm", "stack_underflow_counterexample")
      assert_equal "unknown", probes.dig("W190_deep_cruby_cvm", "gc_compaction_fail_closed")
      assert_equal "refuted", probes.dig("W191_deep_rails_fullstack", "csrf_bypass_counterexample")
      assert_equal "unknown", probes.dig("W191_deep_rails_fullstack", "unseen_rails_app_fail_closed")
      assert_equal false, probes.dig("W191_deep_rails_fullstack", "normative_approved")

      boundaries = report.fetch("strict_unknown_boundaries")
      assert_equal 12, boundaries.size
      boundaries.each do |name, value|
        assert_equal "unknown", value, "boundary #{name} must stay unknown"
      end

      json_path = File.join(dir, "deep_verification_audit.json")
      assert File.file?(json_path)
      parsed = JSON.parse(File.binread(json_path))
      assert_equal "verified_bounded", parsed["status"]
    end
  end

  def test_tampered_sorry_lean_file_is_rejected
    Dir.mktmpdir("w192_tamper_") do |dir|
      tampered = File.join(dir, "DeepCExtFfi.lean")
      src = File.read(File.join(REPO_ROOT, "Rails/DeepCExtFfi.lean"), encoding: "UTF-8")
      File.write(tampered, "#{src}\ntheorem injected : False := by sorry\n", encoding: "UTF-8")

      report = RailsFormal::DeepVerificationAudit.run_audit(
        dir,
        root: REPO_ROOT,
        file_overrides: { "Rails/DeepCExtFfi.lean" => tampered },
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

    Dir.mktmpdir("w192_cli_") do |dir|
      out, err, status = Open3.capture3(RbConfig.ruby, TOOL, dir)
      assert_equal 0, status.exitstatus, "stdout=#{out}\nstderr=#{err}"
      summary = JSON.parse(out)
      assert_equal "verified_bounded", summary["status"]
      assert_equal false, summary["normative_approved"]
      assert_equal "unknown", summary["whole_program_unconditional_decision"]
      assert_equal 4, summary["lean_modules"]
      assert_equal 24, summary["lean_theorems"]
      assert_equal 4, summary["areas_verified"]
      assert_equal 4, summary["areas_total"]
    end
  end
end
