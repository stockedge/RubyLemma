# frozen_string_literal: true
require "minitest/autorun"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/cap_total_print_expr"

class CapTotalPrintExprTest < Minitest::Test
  def test_total_print_expr_verified_and_zero_partial
    report = RailsFormal::CapTotalPrintExpr.audit
    assert_equal "verified", report["status"], report.inspect
    assert_equal 0, report["partial_count_in_expr_lean"]
    assert_equal [], report["forbidden_tokens"]
    assert_equal 10, report["core_theorems"].size

    axiom_audit = report.fetch("axiom_audit")
    assert_equal "proved", axiom_audit["status"], axiom_audit.inspect
    assert_equal 10, axiom_audit["theorem_count"]
    assert_equal 10, axiom_audit["verified_theorems"]
    assert_empty axiom_audit["missing_theorems"]
    assert_empty axiom_audit["unapproved_axioms"]

    RailsFormal::CapTotalPrintExpr::CORE_THEOREMS.each do |theorem|
      axioms = report.fetch("axioms_by_theorem").fetch(theorem)
      assert_empty axioms - RailsFormal::CapTotalPrintExpr::ALLOWED_AXIOMS,
                   "Theorem #{theorem} uses non-standard axioms: #{axioms.inspect}"
    end

    runtime = report.fetch("runtime_probes")
    assert_equal "verified", runtime["status"], runtime.inspect
    assert_equal 10, runtime["probe_count"]
    assert_equal 10, runtime["verified_probes"]
    runtime.fetch("probes").each do |name, probe|
      assert_equal "verified", probe["status"], "Probe #{name} failed: #{probe.inspect}"
      assert_equal true, probe["matched"], "Probe #{name} did not match: #{probe.inspect}"
    end

    boundaries = report.fetch("unknown_boundaries")
    assert_equal %w[
      arbitrary_host_ffi_effects
      full_arbitrary_ruby_printer_roundtrip
      full_cruby_vm_semantics_refinement
    ], boundaries.keys.sort
    boundaries.each do |key, value|
      assert_equal "unknown", value, "Boundary #{key} must stay unknown"
    end
  end

  def test_tampered_partial_expr_lean_is_rejected
    expr = File.join(RailsFormal::CapTotalPrintExpr.repo_root, "LeanRuby/Emit/Expr.lean")
    Dir.mktmpdir do |dir|
      tmp_expr = File.join(dir, "Expr.lean")
      tampered = File.read(expr, encoding: "UTF-8") + "\npartial def printExpr : String := \"\"\n"
      File.binwrite(tmp_expr, tampered)
      report = RailsFormal::CapTotalPrintExpr.audit(expr_path: tmp_expr, run_runtime: false)
      refute_equal "verified", report["status"], report.inspect
      assert_operator report["partial_count_in_expr_lean"], :>=, 1
    end
  end

  def test_tampered_sorry_proofs_is_rejected
    proofs = File.join(RailsFormal::CapTotalPrintExpr.repo_root, "LeanRuby/Emit/TotalPrintExprProofs.lean")
    Dir.mktmpdir do |dir|
      tmp_proofs = File.join(dir, "TotalPrintExprProofs.lean")
      tampered = File.read(proofs, encoding: "UTF-8") +
                 "\ntheorem tampered_sorry : False := by sorry\n"
      File.binwrite(tmp_proofs, tampered)
      report = RailsFormal::CapTotalPrintExpr.audit(proofs_path: tmp_proofs, run_runtime: false)
      refute_equal "verified", report["status"], report.inspect
      refute_empty report["forbidden_tokens"]
    end
  end

  def test_cli_writes_json_and_exits_zero
    tool = File.expand_path("../tools/cap_total_print_expr.rb", __dir__)
    Dir.mktmpdir do |dir|
      out_dir = File.join(dir, "out")
      out, err, status = Open3.capture3(RbConfig.ruby, tool, out_dir)
      assert_equal 0, status.exitstatus, out + err
      stdout_report = JSON.parse(out)
      assert_equal "verified", stdout_report["status"], stdout_report.inspect

      json_path = File.join(out_dir, "total_print_expr_audit.json")
      assert File.file?(json_path), "Expected CLI to write #{json_path}"
      file_report = JSON.parse(File.read(json_path, encoding: "UTF-8"))
      assert_equal "verified", file_report["status"], file_report.inspect
      assert_equal 0, file_report["partial_count_in_expr_lean"]
      assert_equal [], file_report["forbidden_tokens"]

      _out2, _err2, bad_status = Open3.capture3(RbConfig.ruby, tool, "a", "b")
      assert_equal 2, bad_status.exitstatus
    end
  end
end
