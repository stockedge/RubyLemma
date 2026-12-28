# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "open3"
require "prism"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/cap_full_print_expr"

class CapFullPrintExprTest < Minitest::Test
  MODULE = RailsFormal::CapFullPrintExpr
  REPO_ROOT = File.expand_path("..", __dir__)
  TOOL = File.expand_path("../tools/cap_full_print_expr.rb", __dir__)

  EXPECTED_PROBE_NAMES = %w[
    array_cons_owned
    array_cons_unowned
    bool_and
    bool_not
    bool_or
    data_field
    eq
    general_adt_case_in
    le
    lt
    print_program_module
    prod_new
    send
    str_append
    str_contains
    str_len
  ].freeze

  UNKNOWN_KEYS = %w[
    full_arbitrary_ruby_grammar_roundtrip
    full_cruby_c_vm_equivalence
    whole_program_unconditional_decision
  ].freeze

  def assert_unknown_boundaries(report)
    boundaries = report.fetch("unknown_boundaries")
    assert_equal UNKNOWN_KEYS.sort, boundaries.keys.sort
    boundaries.each do |key, value|
      assert_equal "unknown", value, "Boundary #{key} must stay unknown"
      assert_equal "unknown", report[key], "Top-level #{key} must stay unknown"
    end
  end

  def test_full_print_expr_verified
    report = MODULE.audit
    assert_equal "verified", report["status"], report.inspect
    assert_equal 0, report["partial_count_in_expr_lean"]
    assert_equal [], report["forbidden_tokens"]
    assert_equal 7, report["core_theorems"].size
    assert_equal 7, report["core_theorem_count"]

    axiom_audit = report.fetch("axiom_audit")
    assert_equal "proved", axiom_audit["status"], axiom_audit.inspect
    assert_equal 7, axiom_audit["theorem_count"]
    assert_equal 7, axiom_audit["verified_theorems"]
    assert_empty axiom_audit["missing_theorems"]
    assert_empty axiom_audit["unapproved_axioms"]

    MODULE::CORE_THEOREMS.each do |theorem|
      axioms = report.fetch("axioms_by_theorem").fetch(theorem)
      assert_empty axioms - MODULE::ALLOWED_AXIOMS,
                   "Theorem #{theorem} uses non-standard axioms: #{axioms.inspect}"
    end

    runtime = report.fetch("runtime_probes")
    assert_equal "verified", runtime["status"], runtime.inspect
    assert_equal 16, runtime["probe_count"]
    assert_equal 16, runtime["verified_probes"]
    assert_equal "3.4.13", runtime["ruby_version"]
    assert_equal "ruby", runtime["ruby_engine"]
    assert_equal true, runtime["cruby_3_4_13"]
    assert_equal true, runtime["runtime_loaded"]
    assert_equal MODULE::RUNTIME_REL_PATH, runtime["runtime_path"]
    assert_equal 16, runtime["prism_parse_count"]
    assert_equal 16, runtime["prism_parsed_count"]
    assert_equal true, runtime["prism_all_parsed"]

    prism_summary = report.fetch("prism_parse")
    assert_equal "verified", prism_summary["status"], prism_summary.inspect
    assert_equal 16, prism_summary["parsed_count"]
    assert_equal true, prism_summary["all_parsed"]

    probes = runtime.fetch("probes")
    assert_equal EXPECTED_PROBE_NAMES, probes.keys.sort
    probes.each do |name, probe|
      assert_equal "verified", probe["status"], "Probe #{name} failed: #{probe.inspect}"
      assert_equal true, probe["matched"], "Probe #{name} did not match: #{probe.inspect}"
      assert_equal true, probe["prism_parse_success"], "Probe #{name} did not parse: #{probe.inspect}"
      code = probe.fetch("emitted_ruby")
      assert_kind_of String, code
      refute_empty code
      assert_equal true, Prism.parse(code, filepath: "#{name}.rb").success?,
                   "Prism rejected live emitted code for #{name}: #{code.inspect}"
    end

    module_code = probes.fetch("print_program_module").fetch("emitted_ruby")
    assert_includes module_code, "module FullPrintDemo"
    assert_includes module_code, "def answer()"
    assert_includes module_code, "def _impl_answer()"

    assert_unknown_boundaries(report)
  end

  def test_tampered_sorry_in_proofs_is_rejected
    proofs = File.join(REPO_ROOT, MODULE::PROOFS_REL_PATH)
    Dir.mktmpdir do |dir|
      tmp_proofs = File.join(dir, "FullPrintExprProofs.lean")
      tampered = File.read(proofs, encoding: "UTF-8") +
                 "\ntheorem tampered_sorry : False := by sorry\n"
      File.binwrite(tmp_proofs, tampered)
      report = MODULE.audit(proofs_path: tmp_proofs, run_runtime: false)
      refute_equal "verified", report["status"], report.inspect
      assert_equal "rejected", report["status"], report.inspect
      assert_equal "forbidden_lean_token", report["reason"]
      refute_empty report["forbidden_tokens"]
      assert_unknown_boundaries(report)
    end
  end

  def test_tampered_partial_in_expr_is_rejected
    expr = File.join(REPO_ROOT, MODULE::EXPR_REL_PATH)
    Dir.mktmpdir do |dir|
      tmp_expr = File.join(dir, "Expr.lean")
      tampered = File.read(expr, encoding: "UTF-8") +
                 "\npartial def printExprTampered : String := \"\"\n"
      File.binwrite(tmp_expr, tampered)
      report = MODULE.audit(expr_path: tmp_expr, run_runtime: false)
      refute_equal "verified", report["status"], report.inspect
      assert_equal "rejected", report["status"], report.inspect
      assert_equal "partial_in_expr_lean", report["reason"]
      assert_operator report["partial_count_in_expr_lean"], :>=, 1
      assert_unknown_boundaries(report)
    end
  end

  def test_unknown_boundaries_are_always_emitted
    report = MODULE.audit(run_runtime: false)
    assert_equal "verified", report["status"], report.inspect
    assert_unknown_boundaries(report)
    UNKNOWN_KEYS.each do |key|
      assert_equal "unknown", MODULE::UNKNOWN_BOUNDARIES.fetch(key)
    end
  end

  def test_cli_writes_json_and_exit_codes
    Dir.mktmpdir do |dir|
      out_dir = File.join(dir, "out")
      out, err, status = Open3.capture3(RbConfig.ruby, TOOL, out_dir)
      assert_equal 0, status.exitstatus, out + err
      stdout_report = JSON.parse(out)
      assert_equal "verified", stdout_report["status"], stdout_report.inspect

      json_path = File.join(out_dir, "full_print_expr_audit.json")
      assert File.file?(json_path), "Expected CLI to write #{json_path}"
      file_report = JSON.parse(File.read(json_path, encoding: "UTF-8"))
      assert_equal "verified", file_report["status"], file_report.inspect
      assert_equal 0, file_report["partial_count_in_expr_lean"]
      assert_equal [], file_report["forbidden_tokens"]
      assert_equal 7, file_report["core_theorems"].size

      _out2, _err2, bad_status = Open3.capture3(RbConfig.ruby, TOOL, "a", "b")
      assert_equal 2, bad_status.exitstatus
    end
  end
end
