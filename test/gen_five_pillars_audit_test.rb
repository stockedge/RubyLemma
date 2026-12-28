# frozen_string_literal: true
require "minitest/autorun"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/gen_five_pillars_audit"

class GenFivePillarsAuditTest < Minitest::Test
  def test_master_audit_verifies_all_21_modules_126_theorems_220_opcodes_and_runtime_probes
    Dir.mktmpdir do |dir|
      report = RailsFormal::GenFivePillarsAudit.run_audit(dir)
      assert_equal "verified_bounded", report["status"], report.inspect
      assert_equal "unknown", report["whole_program_unconditional_decision"]

      lean = report.fetch("lean_axiom_audit")
      assert_equal "proved", lean["status"], lean.inspect
      assert_equal 21, lean["module_count"]
      assert_equal 126, lean["theorem_count"]
      assert_equal 126, lean["verified_theorems"]
      assert_empty lean["forbidden_hits"]
      assert_empty lean["missing_theorems"]
      assert_empty lean["unapproved_axioms"]

      tax = report.fetch("cruby_opcode_taxonomy")
      assert_equal "checked", tax["status"]
      assert_equal 220, tax["total_count"]
      assert_equal 110, tax["base_count"]
      assert_equal 110, tax["trace_count"]
      assert_equal 110, tax["verified_base_count"]
      assert_equal 110, tax["bisimulated_trace_count"]
      assert_equal 220, tax["verified_total_count"]
      assert_equal 0, tax["expandable_unmodeled_count"]
      assert_equal 0, tax["dynamic_vm_unmodeled_count"]
      assert_empty tax["unclassified"]
      assert_empty tax["duplicates"]

      probes = report.fetch("runtime_probes")
      assert_equal 5, probes.size
      probes.each do |pillar, res|
        assert_equal "verified", res["status"], "Expected #{pillar} verified: #{res.inspect}"
      end

      # All undecidable/impossible boundaries and open-world gaps must stay "unknown"
      report.fetch("undecidable_or_impossible_boundaries").each do |key, value|
        assert_equal "unknown", value, "Undecidable boundary #{key} must remain unknown"
      end
      report.fetch("unsupported_open_world_gaps").each do |key, value|
        assert_equal "unknown", value, "Open-world gap #{key} must remain unknown"
      end

      assert File.file?(File.join(dir, "five_pillars_audit.json"))
    end
  end

  def test_master_cli_exit_codes
    tool = File.expand_path("../tools/gen_five_pillars_audit.rb", __dir__)
    Dir.mktmpdir do |dir|
      out_dir = File.join(dir, "master_out")
      out, err, status = Open3.capture3(RbConfig.ruby, tool, out_dir)
      assert_equal 0, status.exitstatus, out + err
      summary = JSON.parse(out.lines.last)
      assert_equal "verified_bounded", summary["status"]
      assert_equal "unknown", summary["whole_program_unconditional_decision"]
      assert_equal 21, summary["lean_modules"]
      assert_equal 126, summary["lean_theorems"]
      assert_equal 110, summary["opcodes_base_verified"]
      assert_equal 110, summary["opcodes_trace_bisimulated"]
      assert_equal 220, summary["opcodes_verified_total"]
      assert_equal 220, summary["opcodes_total"]

      _o2, _e2, st2 = Open3.capture3(RbConfig.ruby, tool)
      assert_equal 2, st2.exitstatus
    end
  end
end
