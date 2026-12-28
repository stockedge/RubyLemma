# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "json"
require "open3"
require "prism"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/cap_emit_zero_partial"

class CapEmitZeroPartialTest < Minitest::Test
  MODULE = RailsFormal::CapEmitZeroPartial
  REPO_ROOT = File.expand_path("..", __dir__)
  TOOL = File.expand_path("../tools/cap_emit_zero_partial.rb", __dir__)

  EXPECTED_PROBE_NAMES = %w[
    guard_list_nat
    guard_option_int
    guard_prod_nat_bool
    guard_recursive_expr_tree
    print_program_rejects_defects
  ].freeze

  UNKNOWN_KEYS = %w[
    full_arbitrary_ruby_grammar_roundtrip
    unbounded_recursion_termination
    whole_program_unconditional_decision
  ].freeze

  def assert_unknown_boundaries(report)
    assert_equal false, report["normative_approved"]
    boundaries = report.fetch("unknown_boundaries")
    assert_equal UNKNOWN_KEYS.sort, boundaries.keys.sort
    boundaries.each do |key, value|
      assert_equal "unknown", value, "Boundary #{key} must stay unknown"
      assert_equal "unknown", report[key], "Top-level #{key} must stay unknown"
    end
  end

  def test_emit_zero_partial_verified
    report = MODULE.audit
    assert_equal "verified", report["status"], report.inspect
    assert_equal "W211", report["work_id"]
    assert_operator report["emit_file_count"], :>=, 15
    assert_includes report["emit_files_scanned"], "Adt.lean"
    assert_includes report["emit_files_scanned"], "Program.lean"
    assert_includes report["emit_files_scanned"], "EmitterTotalProofs.lean"
    assert_equal 0, report["partial_count_in_adt_lean"]
    assert_equal 0, report["partial_count_in_program_lean"]
    assert_equal 0, report["total_partial_count"]
    report.fetch("partial_counts_by_file").each do |file, count|
      assert_equal 0, count, "Expected 0 partial in LeanRuby/Emit/#{file}, got #{count}"
    end
    assert_equal [], report["forbidden_tokens"]
    assert_equal 6, report["core_theorems"].size
    assert_equal 6, report["core_theorem_count"]

    axiom_audit = report.fetch("axiom_audit")
    assert_equal "proved", axiom_audit["status"], axiom_audit.inspect
    assert_equal 6, axiom_audit["theorem_count"]
    assert_equal 6, axiom_audit["verified_theorems"]
    assert_empty axiom_audit["missing_theorems"]
    assert_empty axiom_audit["unapproved_axioms"]

    MODULE::CORE_THEOREMS.each do |theorem|
      axioms = report.fetch("axioms_by_theorem").fetch(theorem)
      assert_empty axioms - MODULE::ALLOWED_AXIOMS,
                   "Theorem #{theorem} uses non-standard axioms: #{axioms.inspect}"
    end

    runtime = report.fetch("runtime_probes")
    assert_equal "verified", runtime["status"], runtime.inspect
    assert_equal 5, runtime["probe_count"]
    assert_equal 5, runtime["verified_probes"]
    assert_equal "3.4.13", runtime["ruby_version"]
    assert_equal "ruby", runtime["ruby_engine"]
    assert_equal true, runtime["cruby_3_4_13"]
    assert_equal true, runtime["runtime_loaded"]
    assert_equal MODULE::RUNTIME_REL_PATH, runtime["runtime_path"]
    assert_equal 5, runtime["prism_parse_count"]
    assert_equal 5, runtime["prism_parsed_count"]
    assert_equal true, runtime["prism_all_parsed"]

    prism_summary = report.fetch("prism_parse")
    assert_equal "verified", prism_summary["status"], prism_summary.inspect
    assert_equal 5, prism_summary["parsed_count"]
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

    list_nat = probes.fetch("guard_list_nat").fetch("emitted_ruby")
    assert_includes list_nat, "LeanRuntime.array!"
    assert_includes list_nat, "LeanRuntime.nat!"

    option_int = probes.fetch("guard_option_int").fetch("emitted_ruby")
    assert_includes option_int, "LeanRuntime.option!"
    assert_includes option_int, "LeanRuntime.int!"

    prod_nat_bool = probes.fetch("guard_prod_nat_bool").fetch("emitted_ruby")
    assert_includes prod_nat_bool, "LeanRuntime.prod!"
    assert_includes prod_nat_bool, "LeanRuntime.nat!"
    assert_includes prod_nat_bool, "LeanRuntime.bool!"

    expr_tree = probes.fetch("guard_recursive_expr_tree").fetch("emitted_ruby")
    assert_includes expr_tree, "GUARD_SCHEMA"
    assert_includes expr_tree, "LeanRuntime.guard_recursive!"
    assert_includes expr_tree, "def _guard_expr_tree!"
    assert_includes expr_tree, "def _bounded_guard_expr_tree!"

    rejects = probes.fetch("print_program_rejects_defects").fetch("actual")
    assert_equal [
      "error:bad: unbound variable `missing`",
      "error:invalid Ruby module name `A:B` (expected e.g. `Payroll` or `Outer::Inner`)"
    ], rejects

    assert_unknown_boundaries(report)
  end

  def test_zero_partial_and_zero_forbidden_tokens_across_all_emit_lean_files
    emit_dir = File.join(REPO_ROOT, MODULE::EMIT_DIR_REL_PATH)
    lean_files = Dir.glob(File.join(emit_dir, "**", "*.lean")).sort
    assert_operator lean_files.size, :>=, 15
    lean_files.each do |file|
      src = File.read(file, encoding: "UTF-8")
      rel = file.delete_prefix("#{emit_dir}/")
      assert_equal 0, MODULE.strip_lean_comments(src).scan(MODULE::PARTIAL_PATTERN).length,
                   "Unexpected `partial` in LeanRuby/Emit/#{rel}"
      assert_equal [], MODULE.forbidden_token_hits(rel, src),
                   "Unexpected forbidden proof token in LeanRuby/Emit/#{rel}"
    end
  end

  def test_tampered_partial_in_adt_lean_is_rejected
    adt = File.join(REPO_ROOT, MODULE::ADT_REL_PATH)
    Dir.mktmpdir do |dir|
      tmp_adt = File.join(dir, "Adt.lean")
      tampered = File.read(adt, encoding: "UTF-8") +
                 "\nprivate partial def tamperedAdtHelper (x : Nat) : Nat := x\n"
      File.binwrite(tmp_adt, tampered)
      report = MODULE.audit(adt_path: tmp_adt, run_runtime: false)
      assert_equal "rejected", report["status"], report.inspect
      assert_equal "partial_in_adt_lean", report["reason"]
      assert_operator report["partial_count_in_adt_lean"], :>=, 1
      assert_operator report["total_partial_count"], :>=, 1
      assert_unknown_boundaries(report)
    end
  end

  def test_tampered_partial_in_program_lean_is_rejected
    program = File.join(REPO_ROOT, MODULE::PROGRAM_REL_PATH)
    Dir.mktmpdir do |dir|
      tmp_program = File.join(dir, "Program.lean")
      tampered = File.read(program, encoding: "UTF-8") +
                 "\nprivate partial def tamperedProgHelper (x : Nat) : Nat := x\n"
      File.binwrite(tmp_program, tampered)
      report = MODULE.audit(program_path: tmp_program, run_runtime: false)
      assert_equal "rejected", report["status"], report.inspect
      assert_equal "partial_in_program_lean", report["reason"]
      assert_operator report["partial_count_in_program_lean"], :>=, 1
      assert_operator report["total_partial_count"], :>=, 1
      assert_unknown_boundaries(report)
    end
  end

  def test_tampered_sorry_in_proofs_is_rejected
    proofs = File.join(REPO_ROOT, MODULE::PROOFS_REL_PATH)
    Dir.mktmpdir do |dir|
      tmp_proofs = File.join(dir, "EmitterTotalProofs.lean")
      tampered = File.read(proofs, encoding: "UTF-8") +
                 "\ntheorem tampered_sorry : False := by sorry\n"
      File.binwrite(tmp_proofs, tampered)
      report = MODULE.audit(proofs_path: tmp_proofs, run_runtime: false)
      assert_equal "rejected", report["status"], report.inspect
      assert_equal "forbidden_lean_token", report["reason"]
      refute_empty report["forbidden_tokens"]
      assert_unknown_boundaries(report)
    end
  end

  def test_tampered_partial_in_other_emit_file_is_rejected
    emit_dir = File.join(REPO_ROOT, MODULE::EMIT_DIR_REL_PATH)
    Dir.mktmpdir do |dir|
      tmp_emit = File.join(dir, "Emit")
      FileUtils.cp_r(emit_dir, tmp_emit)
      File.binwrite(File.join(tmp_emit, "ExtraPartial.lean"), "partial def badLoop (n : Nat) : Nat := badLoop n\n")
      report = MODULE.audit(emit_dir: tmp_emit, run_runtime: false)
      assert_equal "rejected", report["status"], report.inspect
      assert_equal "partial_in_emit_dir", report["reason"]
      assert_equal 1, report["partial_counts_by_file"]["ExtraPartial.lean"]
      assert_unknown_boundaries(report)
    end
  end

  def test_axiom_parser_handles_no_axioms_and_multiline_lists
    sample = <<~TEXT
      'Example.pure_thm' does not depend on any axioms
      'Example.std_thm' depends on axioms: [propext,
       Classical.choice,
       Quot.sound]
    TEXT
    parsed = MODULE.parse_axioms_map(sample)
    assert_equal [], parsed["Example.pure_thm"]
    assert_equal %w[Classical.choice Quot.sound propext], parsed["Example.std_thm"]
    assert_nil parsed["Example.missing"]
  end

  def test_cli_writes_json_and_exit_codes
    Dir.mktmpdir do |dir|
      out_dir = File.join(dir, "out")
      out, err, status = Open3.capture3(RbConfig.ruby, TOOL, out_dir)
      assert_equal 0, status.exitstatus, out + err
      stdout_report = JSON.parse(out)
      assert_equal "verified", stdout_report["status"], stdout_report.inspect

      json_path = File.join(out_dir, "emit_zero_partial_audit.json")
      assert File.file?(json_path), "Expected CLI to write #{json_path}"
      file_report = JSON.parse(File.read(json_path, encoding: "UTF-8"))
      assert_equal "verified", file_report["status"], file_report.inspect
      assert_equal 0, file_report["partial_count_in_adt_lean"]
      assert_equal 0, file_report["partial_count_in_program_lean"]
      assert_equal 0, file_report["total_partial_count"]
      assert_equal [], file_report["forbidden_tokens"]
      assert_equal 6, file_report["core_theorems"].size

      _out2, _err2, bad_status = Open3.capture3(RbConfig.ruby, TOOL, "a", "b")
      assert_equal 2, bad_status.exitstatus
    end
  end

  def test_real_unsafe_and_extern_tokens_in_emit_files_are_rejected
    emit_dir = File.join(REPO_ROOT, MODULE::EMIT_DIR_REL_PATH)
    Dir.mktmpdir do |dir|
      tmp_emit = File.join(dir, "Emit")
      FileUtils.cp_r(emit_dir, tmp_emit)
      File.binwrite(File.join(tmp_emit, "UnsafeGuard.lean"),
                    "unsafe def badUnsafe (x : Nat) : Nat := x\n")
      File.binwrite(File.join(tmp_emit, "ExternGuard.lean"),
                    "@[extern \"c_helper\"] opaque badExtern : Nat\n")
      report = MODULE.audit(emit_dir: tmp_emit, run_runtime: false)
      assert_equal "rejected", report["status"], report.inspect
      assert_equal "forbidden_lean_token", report["reason"]
      assert_includes report["forbidden_tokens"], "UnsafeGuard.lean:1:unsafe"
      assert_includes report["forbidden_tokens"], "ExternGuard.lean:1:extern"
      assert_unknown_boundaries(report)
    end
  end

  def test_cli_returns_one_when_audit_failed
    lib = File.expand_path("../lib/rails_formal/cap_emit_zero_partial", __dir__)
    script = <<~RUBY
      require #{lib.inspect}
      module RailsFormal
        module CapEmitZeroPartial
          def self.audit
            { "status" => "failed" }
          end
        end
      end
      exit RailsFormal::CapEmitZeroPartial.cli([])
    RUBY
    out, err, status = Open3.capture3(RbConfig.ruby, "-e", script)
    assert_equal 1, status.exitstatus, out + err
    assert_equal "failed", JSON.parse(out)["status"]
  end
end
