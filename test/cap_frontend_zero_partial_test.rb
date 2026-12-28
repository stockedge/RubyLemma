# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/cap_frontend_zero_partial"

class CapFrontendZeroPartialTest < Minitest::Test
  MOD = RailsFormal::CapFrontendZeroPartial

  def test_frontend_and_ir_zero_partial_six_theorems_and_live_cli_probes
    report = MOD.audit
    assert_equal "verified", report["status"], report.inspect
    assert_equal "W217", report["work_id"]
    assert_equal false, report["normative_approved"]

    assert_operator report["frontend_file_count"], :>=, 10
    assert_operator report["ir_file_count"], :>=, 2
    assert_equal 0, report["frontend_partial_count"], report["partial_hits"].inspect
    assert_equal 0, report["ir_partial_count"], report["partial_hits"].inspect
    assert_equal 0, report["total_partial_count"], report["partial_hits"].inspect
    assert_equal [], report["partial_hits"]
    assert_equal [], report["forbidden_tokens"]
    assert_includes report["scanned_files"], "LeanRuby/Frontend/Lower.lean"
    assert_includes report["scanned_files"], "LeanRuby/Frontend/AdtExtract.lean"
    assert_includes report["scanned_files"], "LeanRuby/Frontend/Collect.lean"
    assert_includes report["scanned_files"], "LeanRuby/Frontend/TypeLower.lean"
    assert_includes report["scanned_files"], "LeanRuby/Frontend/FrontendTotalProofs.lean"
    assert_includes report["scanned_files"], "LeanRuby/IR/Cfg.lean"
    assert_includes report["scanned_files"], "LeanRuby/IR/Numeric.lean"

    assert_equal 6, report["core_theorems"].size
    axiom_audit = report.fetch("axiom_audit")
    assert_equal "proved", axiom_audit["status"], axiom_audit.inspect
    assert_equal 6, axiom_audit["theorem_count"]
    assert_equal 6, axiom_audit["verified_theorems"]
    assert_empty axiom_audit["missing_theorems"]
    assert_empty axiom_audit["unapproved_axioms"]

    MOD::CORE_THEOREMS.each do |theorem|
      axioms = report.fetch("axioms_by_theorem").fetch(theorem)
      assert_empty axioms - MOD::ALLOWED_AXIOMS,
                   "Theorem #{theorem} uses non-standard axioms: #{axioms.inspect}"
    end

    runtime = report.fetch("runtime_probes")
    assert_equal "verified", runtime["status"], runtime.inspect
    assert_equal "3.4.13", runtime["ruby_version"]
    assert_equal "ruby", runtime["ruby_engine"]
    assert_equal true, runtime["cruby_3_4_13"]
    assert_equal true, runtime["runtime_loaded"]
    assert_equal "2.1.0", runtime["prism_version"]
    assert_equal true, runtime["prism_all_parsed"]
    assert_equal MOD::CLI_PROBES.size, runtime["probe_count"]
    assert_equal MOD::CLI_PROBES.size, runtime["verified_probes"]

    runtime.fetch("probes").each do |name, probe|
      assert_equal "verified", probe["status"], "Probe #{name} failed: #{probe.inspect}"
      assert_equal true, probe["prism_parse_success"], "Probe #{name} Prism failed: #{probe.inspect}"
      assert_equal true, probe["matched"], "Probe #{name} value mismatch: #{probe.inspect}"
    end

    boundaries = report.fetch("unknown_boundaries")
    assert_equal %w[
      full_unrestricted_lean_compilation
      unbounded_lean_meta_elaboration
      whole_program_unconditional_decision
    ], boundaries.keys.sort
    boundaries.each do |key, value|
      assert_equal "unknown", value, "Boundary #{key} must remain unknown"
      assert_equal "unknown", report[key], "Top-level boundary #{key} must remain unknown"
    end
  end

  def test_tampered_partial_in_lower_lean_is_rejected
    lower = File.join(MOD.repo_root, "LeanRuby/Frontend/Lower.lean")
    Dir.mktmpdir do |dir|
      tmp_lower = File.join(dir, "Lower.lean")
      tampered = File.read(lower, encoding: "UTF-8") + "\nprivate partial def tamperedLoop (n : Nat) : Nat := tamperedLoop n\n"
      File.binwrite(tmp_lower, tampered)

      report = MOD.audit(lower_path: tmp_lower, run_runtime: false)
      assert_equal "rejected", report["status"], report.inspect
      assert_equal "partial_in_frontend_or_ir", report["reason"]
      assert_operator report["total_partial_count"], :>=, 1
      assert report["partial_hits"].any? { |h| h.include?("LeanRuby/Frontend/Lower.lean") }
    end
  end

  def test_tampered_sorry_in_frontend_total_proofs_is_rejected
    proofs = File.join(MOD.repo_root, "LeanRuby/Frontend/FrontendTotalProofs.lean")
    Dir.mktmpdir do |dir|
      tmp_proofs = File.join(dir, "FrontendTotalProofs.lean")
      tampered = File.read(proofs, encoding: "UTF-8") + "\ntheorem tampered_sorry : False := by sorry\n"
      File.binwrite(tmp_proofs, tampered)

      report = MOD.audit(proofs_path: tmp_proofs, run_runtime: false)
      assert_equal "rejected", report["status"], report.inspect
      assert_equal "forbidden_lean_token", report["reason"]
      refute_empty report["forbidden_tokens"]
      assert report["forbidden_tokens"].any? { |h| h.include?("sorry") }
    end
  end

  def test_parse_axioms_map_handles_no_axioms_and_axiom_lists
    sample = <<~TEXT
      'Foo.pure_thm' does not depend on any axioms
      'Foo.std_thm' depends on axioms: [propext, Classical.choice, Quot.sound]
    TEXT
    parsed = MOD.parse_axioms_map(sample)
    assert_equal [], parsed["Foo.pure_thm"]
    assert_equal %w[Classical.choice Quot.sound propext], parsed["Foo.std_thm"]
    assert_nil parsed["Foo.missing"]
  end

  def test_cli_writes_json_and_handles_exit_codes
    tool = File.expand_path("../tools/cap_frontend_zero_partial.rb", __dir__)
    Dir.mktmpdir do |dir|
      out_dir = File.join(dir, "out")
      out, err, status = Open3.capture3(RbConfig.ruby, tool, out_dir)
      assert_equal 0, status.exitstatus, out + err
      stdout_report = JSON.parse(out)
      assert_equal "verified", stdout_report["status"], stdout_report.inspect

      json_path = File.join(out_dir, "frontend_zero_partial_audit.json")
      assert File.file?(json_path), "Expected CLI to write #{json_path}"
      file_report = JSON.parse(File.read(json_path, encoding: "UTF-8"))
      assert_equal "verified", file_report["status"], file_report.inspect
      assert_equal 0, file_report["total_partial_count"]
      assert_equal [], file_report["forbidden_tokens"]

      _out2, _err2, bad_status = Open3.capture3(RbConfig.ruby, tool, "arg1", "arg2")
      assert_equal 2, bad_status.exitstatus
    end
  end
end
