# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/cap_rubyimport_zero_partial"

class CapRubyImportZeroPartialTest < Minitest::Test
  def test_rubyimport_zero_partial_verified_with_theorems_and_smoke_probe
    report = RailsFormal::CapRubyImportZeroPartial.audit
    assert_equal "verified", report["status"], report.inspect
    assert_equal false, report["normative_approved"]
    assert_equal 0, report["total_partial_count"]
    assert_equal [], report["partial_hits"]
    assert_equal [], report["forbidden_tokens"]
    assert_operator report["scanned_file_count"], :>=, 10
    assert_includes report["scanned_files"], "Elaborate.lean"
    assert_includes report["scanned_files"], "EffectImport.lean"
    assert_includes report["scanned_files"], "LeanPrinter.lean"
    assert_includes report["scanned_files"], "Lift.lean"
    assert_includes report["scanned_files"], "ParsePrism.lean"
    assert_includes report["scanned_files"], "Rbs.lean"
    assert_includes report["scanned_files"], "RubyImportTotalProofs.lean"

    report.fetch("file_scans").each do |filename, scan|
      assert_equal 0, scan["partial_count"], "Expected 0 partial in #{filename}: #{scan.inspect}"
      assert_equal [], scan["forbidden_hits"], "Expected 0 forbidden tokens in #{filename}: #{scan.inspect}"
    end

    assert_equal 6, report["core_theorems"].size
    axiom_audit = report.fetch("axiom_audit")
    assert_equal "proved", axiom_audit["status"], axiom_audit.inspect
    assert_equal 6, axiom_audit["theorem_count"]
    assert_equal 6, axiom_audit["verified_theorems"]
    assert_empty axiom_audit["missing_theorems"]
    assert_empty axiom_audit["unapproved_axioms"]

    RailsFormal::CapRubyImportZeroPartial::CORE_THEOREMS.each do |theorem|
      axioms = report.fetch("axioms_by_theorem").fetch(theorem)
      assert_empty axioms - RailsFormal::CapRubyImportZeroPartial::ALLOWED_AXIOMS,
                   "Theorem #{theorem} uses non-standard axioms: #{axioms.inspect}"
    end

    smoke = report.fetch("smoke_probe")
    assert_equal "verified", smoke["status"], smoke.inspect
    assert_equal 3, smoke["case_count"]
    assert_equal 3, smoke["verified_cases"]
    smoke.fetch("cases").each do |name, c|
      assert_equal "verified", c["status"], "Smoke case #{name} failed: #{c.inspect}"
      assert_equal true, c["matched"], "Smoke case #{name} did not match: #{c.inspect}"
    end

    boundaries = report.fetch("unknown_boundaries")
    assert_equal %w[
      arbitrary_ruby_import_soundness
      unbounded_ruby_ast_nesting
      whole_program_unconditional_decision
    ], boundaries.keys.sort
    boundaries.each do |key, value|
      assert_equal "unknown", value, "Boundary #{key} must stay unknown"
    end
  end

  def test_comment_and_string_stripping_ignores_non_code_tokens
    sample = <<~LEAN
      -- partial sorry axiom
      /- nested /- partial sorry -/ axiom -/
      def ok : String := "partial sorry native_decide"
    LEAN
    scan = RailsFormal::CapRubyImportZeroPartial.scan_lean_file("Sample.lean", sample)
    assert_equal 0, scan["partial_count"]
    assert_equal [], scan["forbidden_hits"]
  end

  def test_tampered_partial_in_elaborate_lean_is_rejected
    elab_path = File.join(
      RailsFormal::CapRubyImportZeroPartial.repo_root,
      "LeanRuby/RubyImport/Elaborate.lean"
    )
    Dir.mktmpdir do |dir|
      tmp_elab = File.join(dir, "Elaborate.lean")
      tampered = File.read(elab_path, encoding: "UTF-8") +
                 "\npartial def tamperedLoop (n : Nat) : Nat := tamperedLoop n\n"
      File.binwrite(tmp_elab, tampered)
      report = RailsFormal::CapRubyImportZeroPartial.audit(
        file_overrides: { "Elaborate.lean" => tmp_elab },
        run_runtime: false
      )
      assert_equal "rejected", report["status"], report.inspect
      assert_equal "partial_in_ruby_import", report["reason"]
      assert_operator report["total_partial_count"], :>=, 1
    end
  end

  def test_tampered_sorry_in_rubyimport_total_proofs_is_rejected
    proofs_path = File.join(
      RailsFormal::CapRubyImportZeroPartial.repo_root,
      "LeanRuby/RubyImport/RubyImportTotalProofs.lean"
    )
    Dir.mktmpdir do |dir|
      tmp_proofs = File.join(dir, "RubyImportTotalProofs.lean")
      tampered = File.read(proofs_path, encoding: "UTF-8") +
                 "\ntheorem tampered_sorry : False := by sorry\n"
      File.binwrite(tmp_proofs, tampered)
      report = RailsFormal::CapRubyImportZeroPartial.audit(
        file_overrides: { "RubyImportTotalProofs.lean" => tmp_proofs },
        run_runtime: false
      )
      assert_equal "rejected", report["status"], report.inspect
      assert_equal "forbidden_lean_token", report["reason"]
      refute_empty report["forbidden_tokens"]
    end
  end

  def test_cli_exit_codes_and_json_output
    tool = File.expand_path("../tools/cap_rubyimport_zero_partial.rb", __dir__)
    Dir.mktmpdir do |dir|
      out_dir = File.join(dir, "out")
      out, err, status = Open3.capture3(RbConfig.ruby, tool, out_dir)
      assert_equal 0, status.exitstatus, out + err
      stdout_report = JSON.parse(out)
      assert_equal "verified", stdout_report["status"], stdout_report.inspect
      assert_equal 0, stdout_report["total_partial_count"]

      json_path = File.join(out_dir, "rubyimport_zero_partial_audit.json")
      assert File.file?(json_path), "Expected CLI to write #{json_path}"
      file_report = JSON.parse(File.read(json_path, encoding: "UTF-8"))
      assert_equal "verified", file_report["status"], file_report.inspect

      _out2, _err2, bad_status = Open3.capture3(RbConfig.ruby, tool, "a", "b")
      assert_equal 2, bad_status.exitstatus
    end
  end
end
