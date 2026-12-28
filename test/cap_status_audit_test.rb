# frozen_string_literal: true
require "minitest/autorun"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/cap_status_audit"

class CapStatusAuditTest < Minitest::Test
  def test_project_status_audit_verifies_all_9_capabilities_and_54_lean_theorems
    Dir.mktmpdir do |dir|
      report = RailsFormal::CapStatusAudit.run_audit(dir)
      assert_equal "verified_bounded", report["status"], report.inspect
      assert_equal false, report["normative_approved"]
      assert_equal "unknown", report["whole_program_unconditional_decision"]
      assert_equal "unknown", report["arbitrary_rails_app_verification"]
      assert_equal "unknown", report["fully_automated_normative_recovery"]

      lean = report.fetch("lean_axiom_audit")
      assert_equal "proved", lean["status"], lean.inspect
      assert_equal 9, lean["module_count"]
      assert_equal 54, lean["theorem_count"]
      assert_equal 54, lean["verified_theorems"]
      assert_empty lean["forbidden_hits"]
      assert_empty lean["missing_theorems"]
      assert_empty lean["unapproved_axioms"]

      probes = report.fetch("runtime_probes")
      assert_equal 9, probes.size
      probes.each do |cap_key, res|
        assert_equal "verified", res["status"], "Expected #{cap_key} verified: #{res.inspect}"
      end

      report.fetch("research_or_impossible_boundaries").each do |key, value|
        assert_equal "unknown", value, "Boundary #{key} must remain unknown"
      end

      assert File.file?(File.join(dir, "project_status_audit.json"))
    end
  end

  def test_project_status_cli_exit_codes
    tool = File.expand_path("../tools/cap_status_audit.rb", __dir__)
    Dir.mktmpdir do |dir|
      out_dir = File.join(dir, "status_audit_out")
      out, err, status = Open3.capture3(RbConfig.ruby, tool, out_dir)
      assert_equal 0, status.exitstatus, out + err
      summary = JSON.parse(out.lines.last)
      assert_equal "verified_bounded", summary["status"]
      assert_equal false, summary["normative_approved"]
      assert_equal "unknown", summary["whole_program_unconditional_decision"]
      assert_equal "unknown", summary["arbitrary_rails_app_verification"]
      assert_equal "unknown", summary["fully_automated_normative_recovery"]
      assert_equal 9, summary["lean_modules"]
      assert_equal 54, summary["lean_theorems"]
      assert_equal 9, summary["capabilities_verified"]
      assert_equal 9, summary["capabilities_total"]

      _o2, _e2, st2 = Open3.capture3(RbConfig.ruby, tool)
      assert_equal 2, st2.exitstatus
    end
  end
end
