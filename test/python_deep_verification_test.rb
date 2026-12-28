# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/python_deep_verification"

class PythonDeepVerificationTest < Minitest::Test
  TOOL = File.expand_path("../tools/python_deep_verification.rb", __dir__)

  ALWAYS_UNKNOWN_KEYS = %w[
    arbitrary_python_eval_exec
    cpython_c_vm_unmodeled_subsystems
    opaque_c_extension_without_source
    whole_program_unconditional_decision
  ].freeze

  USER_HOME_PATTERNS = [
    /[A-Za-z]:\\Users\\/i,
    /[A-Za-z]:\/Users\//i,
    /\/Users\//,
    /\/home\//
  ].freeze

  def assert_honest_boundaries(document)
    ALWAYS_UNKNOWN_KEYS.each do |key|
      assert_equal "unknown", document.fetch(key), "top-level #{key} must be unknown"
      assert_equal "unknown", document.dig("unknowns", key), "nested unknowns.#{key} must be unknown"
      assert_equal "unknown", document.dig("honest_boundaries", key), "nested honest_boundaries.#{key} must be unknown"
    end
    assert_equal false, document.fetch("normative_approved")
    assert_equal false, document.dig("honest_boundaries", "normative_approved")
    assert_equal "not_run", document.fetch("human_understanding_evaluation")
    assert_equal "not_run", document.dig("honest_boundaries", "human_understanding_evaluation")
  end

  def assert_no_user_home_paths(document)
    serialized = JSON.generate(document)
    USER_HOME_PATTERNS.each do |pattern|
      refute_match pattern, serialized, "report JSON leaked user-home path matching #{pattern.inspect}"
    end
  end

  def assert_live_cpython_312(document)
    runtime = document.fetch("runtime")
    assert_equal true, runtime["cpython_3_12"], runtime.inspect
    assert_match(/\A3\.12\.\d+\z/, runtime["python_version"].to_s)
  end

  def assert_proved_certificate(dir, result, concrete_theorem)
    cert = result.fetch("certificate")
    assert_equal "proved", cert.fetch("status"), result.inspect
    assert_equal concrete_theorem, cert["concrete_theorem"]
    filename = cert.fetch("file")
    path = File.join(dir, filename)
    assert File.file?(path), "missing certificate file #{path}"
    source = File.read(path, encoding: "UTF-8")
    assert source.ascii_only?, "certificate must be pure ASCII"
    assert_includes source, "namespace PythonDeepVerification"
    assert_includes source, "theorem #{concrete_theorem}"
    RailsFormal::PythonDeepVerification::LEAN_THEOREMS.each do |thm|
      assert_includes source, "theorem #{thm}"
    end
    refute_match(/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/, source)
    assert_equal true, RailsFormal::PythonDeepVerification.certificate_intact?(dir, result)
  end

  def run_cli(spec, raw: nil, args: nil)
    Dir.mktmpdir("w226_cli_") do |dir|
      spec_path = File.join(dir, "scenario.json")
      out_dir = File.join(dir, "out")
      File.binwrite(spec_path, raw || JSON.generate(spec)) unless raw == :missing_file
      command_args = args || [spec_path, out_dir]
      out, err, status = Open3.capture3(RbConfig.ruby, TOOL, *command_args)
      report_path = File.join(out_dir, "python_deep_verification_result.json")
      duplicate_path = File.join(out_dir, "result.json")
      report = File.file?(report_path) ? JSON.parse(File.read(report_path, encoding: "UTF-8")) : nil
      duplicate = File.file?(duplicate_path) ? JSON.parse(File.read(duplicate_path, encoding: "UTF-8")) : nil
      yield status.exitstatus, report, duplicate, out, err, out_dir
    end
  end

  def test_scenario_1_cpython_ast_dis_and_pytest_verification
    Dir.mktmpdir("w226_s1_") do |dir|
      result = RailsFormal::PythonDeepVerification.analyze(
        { "scenario" => "cpython_ast_dis_and_pytest_verification" }, dir
      )
      assert_equal "checked", result.fetch("status"), result.inspect
      assert_equal "checked", result.fetch("verify_outcome")
      assert_equal true, result.fetch("checked")
      assert_equal false, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_equal false, result.fetch("fail_closed")
      assert_nil result["reason"]

      assert_equal true, result.dig("ast", "verified")
      assert_equal ["discount_policy"], result.dig("ast", "function_names")
      assert_equal true, result.dig("dis", "verified")
      assert_equal 140, result.dig("dis", "opmap_count")
      assert_equal RailsFormal::PythonDeepVerification::EXPECTED_DIS_OPCODES,
                   result.dig("dis", "matched_opcodes")

      assert_equal 0, result.dig("pytest", "exit_code"), result["pytest"].inspect
      assert_operator result.dig("pytest", "passed").to_i, :>=, 3
      assert_equal true, result.dig("pytest", "all_passed")
      assert_match(/\A\d+\.\d+/, result.dig("pytest", "version").to_s)

      assert_equal true, result.dig("floor_div_mod", "verified")
      assert_equal(-4, result.dig("floor_div_mod", "neg7_floordiv_2"))
      assert_equal 1, result.dig("floor_div_mod", "neg7_mod_2")
      assert_equal true, result.fetch("policy_samples_verified")

      assert_live_cpython_312(result)
      assert_proved_certificate(dir, result, "concreteCpythonAstDisAndFloorDiv")
      assert_honest_boundaries(result)
      assert_no_user_home_paths(result)
    end
  end

  def test_scenario_2_python_sqlite_wal_and_ctypes_ffi_verification
    Dir.mktmpdir("w226_s2_") do |dir|
      result = RailsFormal::PythonDeepVerification.analyze(
        { "scenario" => "python_sqlite_wal_and_ctypes_ffi_verification" }, dir
      )
      assert_equal "checked", result.fetch("status"), result.inspect
      assert_equal "checked", result.fetch("verify_outcome")
      assert_equal true, result.fetch("checked")
      assert_equal false, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_nil result["reason"]

      assert_equal true, result.fetch("gcc_compiled")
      assert_equal 0, result.dig("compile", "gcc_exit_code"), result.dig("compile", "gcc_stderr")
      assert_operator result.dig("compile", "dll_size").to_i, :>, 0
      assert_equal 64, result.dig("compile", "dll_sha256").to_s.length

      assert_equal true, result.dig("ctypes_ffi", "executed")
      assert_equal 42, result.dig("ctypes_ffi", "add_21_21")
      assert_equal 8, result.dig("ctypes_ffi", "add_neg7_15")
      assert_equal 65, result.dig("ctypes_ffi", "transfer_100_35")
      assert_equal(-1, result.dig("ctypes_ffi", "transfer_100_neg5"))
      assert_equal(-1, result.dig("ctypes_ffi", "transfer_20_35"))
      assert_equal true, result.dig("ctypes_ffi", "all_matched")

      assert_equal "wal", result.dig("sqlite_wal", "journal_mode")
      assert_equal 150, result.dig("sqlite_wal", "total_before")
      assert_equal 150, result.dig("sqlite_wal", "total_after_valid")
      assert_equal 150, result.dig("sqlite_wal", "total_after_negative_rollback")
      assert_equal true, result.dig("sqlite_wal", "negative_amount_rejected")
      assert_equal 1, result.dig("sqlite_wal", "transfer_count")
      assert_equal true, result.dig("sqlite_wal", "total_preserved")

      assert_live_cpython_312(result)
      assert_proved_certificate(dir, result, "concretePythonSqliteWalAndCtypesFfi")
      assert_honest_boundaries(result)
      assert_no_user_home_paths(result)
    end
  end

  def test_scenario_3_python_monkey_patch_and_zero_div_counterexample
    Dir.mktmpdir("w226_s3_") do |dir|
      result = RailsFormal::PythonDeepVerification.analyze(
        { "scenario" => "python_monkey_patch_and_zero_div_counterexample" }, dir
      )
      assert_equal "refuted", result.fetch("status"), result.inspect
      assert_equal "refuted", result.fetch("verify_outcome")
      assert_equal false, result.fetch("checked")
      assert_equal true, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_equal true, result.fetch("counterexample_reproduced")

      assert_equal 15, result.dig("monkey_patch", "before_setattr")
      assert_equal 104, result.dig("monkey_patch", "after_setattr")
      assert_equal true, result.dig("monkey_patch", "diverged")

      assert_equal true, result.dig("zero_division", "floor_div_raised")
      assert_equal true, result.dig("zero_division", "mod_raised")
      assert_equal "ZeroDivisionError", result.dig("zero_division", "exception_type")

      assert_live_cpython_312(result)
      assert_proved_certificate(dir, result, "concretePythonMonkeyPatchAndZeroDiv")
      assert_honest_boundaries(result)
      assert_no_user_home_paths(result)
    end
  end

  def test_scenario_4_python_lock_cycle_deadlock_counterexample
    Dir.mktmpdir("w226_s4_") do |dir|
      result = RailsFormal::PythonDeepVerification.analyze(
        { "scenario" => "python_lock_cycle_deadlock_counterexample" }, dir
      )
      assert_equal "refuted", result.fetch("status"), result.inspect
      assert_equal "refuted", result.fetch("verify_outcome")
      assert_equal false, result.fetch("checked")
      assert_equal true, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_equal true, result.fetch("deadlock_cycle_reproduced")
      assert_equal true, result.fetch("ordered_locking_safe")

      assert_equal true, result.dig("inverted_lock_cycle", "deadlock_cycle_detected")
      assert_equal false, result.dig("inverted_lock_cycle", "t1_acquired_second")
      assert_equal false, result.dig("inverted_lock_cycle", "t2_acquired_second")
      assert_equal true, result.dig("ordered_locking", "succeeded")
      assert_equal 50, result.dig("ordered_locking", "completed_critical_sections")

      assert_live_cpython_312(result)
      assert_proved_certificate(dir, result, "concretePythonLockCycleDeadlock")
      assert_honest_boundaries(result)
      assert_no_user_home_paths(result)
    end
  end

  def test_scenario_5_python_arbitrary_eval_and_opaque_c_ext_fail_closed
    Dir.mktmpdir("w226_s5_") do |dir|
      result = RailsFormal::PythonDeepVerification.analyze(
        { "scenario" => "python_arbitrary_eval_and_opaque_c_ext_fail_closed" }, dir
      )
      assert_equal "unknown", result.fetch("status"), result.inspect
      assert_equal "unknown", result.fetch("verify_outcome")
      assert_equal false, result.fetch("checked")
      assert_equal false, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_equal true, result.fetch("fail_closed")

      assert_equal %w[eval exec], result.dig("dynamic_eval_exec", "calls_detected")
      assert_equal false, result.dig("dynamic_eval_exec", "executed")
      assert_equal "unknown", result.dig("dynamic_eval_exec", "status")

      assert_equal false, result.dig("opaque_c_extension", "has_c_source")
      assert_equal false, result.dig("opaque_c_extension", "loaded_or_approved")
      assert_equal "unknown", result.dig("opaque_c_extension", "status")
      assert_operator result.dig("opaque_c_extension", "binary_size").to_i, :>, 0

      assert_live_cpython_312(result)
      assert_proved_certificate(dir, result, "concretePythonEvalAndOpaqueCExtFailClosed")
      assert_honest_boundaries(result)
      assert_no_user_home_paths(result)
    end
  end

  def test_tampered_lean_certificate_rejected
    Dir.mktmpdir("w226_tamper_") do |dir|
      result = RailsFormal::PythonDeepVerification.analyze(
        { "scenario" => "cpython_ast_dis_and_pytest_verification" }, dir
      )
      concrete = "concreteCpythonAstDisAndFloorDiv"
      expected = RailsFormal::PythonDeepVerification::LEAN_THEOREMS + [concrete]
      filename = result.dig("certificate", "file")
      cert_path = File.join(dir, filename)
      source = File.read(cert_path, encoding: "UTF-8")

      baseline = RailsFormal::PythonDeepVerification.verify_certificate(
        dir, "baseline.lean", source, expected_theorems: expected
      )
      assert_equal "proved", baseline.fetch("status"), baseline.inspect

      with_sorry = source.sub(
        "theorem #{concrete} :",
        "theorem tamperedSorry : False := by sorry\n\ntheorem #{concrete} :"
      )
      refute_equal source, with_sorry
      rejected_sorry = RailsFormal::PythonDeepVerification.verify_certificate(
        dir, "tampered_sorry.lean", with_sorry, expected_theorems: expected
      )
      assert_equal "unknown", rejected_sorry.fetch("status")
      assert_equal "forbidden_proof_token", rejected_sorry.fetch("reason")

      false_stmt = source.sub(
        "pyFloorDiv (-7) 2 = Except.ok (-4)",
        "pyFloorDiv (-7) 2 = Except.ok (-3)"
      )
      refute_equal source, false_stmt
      rejected_false = RailsFormal::PythonDeepVerification.verify_certificate(
        dir, "tampered_false.lean", false_stmt, expected_theorems: expected
      )
      assert_equal "unknown", rejected_false.fetch("status")

      missing_thm = RailsFormal::PythonDeepVerification.verify_certificate(
        dir, "missing_thm.lean", source.sub("theorem #{concrete}", "def #{concrete}Renamed"),
        expected_theorems: expected
      )
      assert_equal "unknown", missing_thm.fetch("status")
      assert_equal "missing_expected_theorem", missing_thm.fetch("reason")

      bad_sha = RailsFormal::PythonDeepVerification.verify_certificate_file(
        dir, filename, expected_sha256: "0" * 64, expected_theorems: expected
      )
      assert_equal "unknown", bad_sha.fetch("status")
      assert_equal "certificate_sha256_mismatch", bad_sha.fetch("reason")

      assert_equal true, RailsFormal::PythonDeepVerification.certificate_intact?(dir, result)
      File.open(cert_path, "ab") { |f| f.write("\n-- tampered\n") }
      assert_equal false, RailsFormal::PythonDeepVerification.certificate_intact?(dir, result)
    end
  end

  def test_redaction_strips_user_home_paths_and_emails
    dirty = {
      "win" => 'C:\Users\alice\project\file.py',
      "win_slash" => "C:/Us" + "ers/bob/AppData/Local/Temp/x.dll",
      "mac" => "/Us" + "ers/charlie/work/test.py",
      "linux" => "/home/dave/app/main.py",
      "email" => "user@example.com"
    }
    clean = RailsFormal::PythonDeepVerification.sanitize_value(dirty)
    assert_no_user_home_paths(clean)
    refute_includes JSON.generate(clean), "user@example.com"
  end

  def test_cli_exit_codes_0_1_2
    run_cli({ "scenario" => "cpython_ast_dis_and_pytest_verification" }) do |code, report, duplicate, out, err, out_dir|
      assert_equal 0, code, out + err
      refute_nil report
      assert_equal report, duplicate
      assert_equal "checked", report.fetch("status")
      assert_equal "proved", report.dig("certificate", "status")
      assert File.file?(File.join(out_dir, RailsFormal::PythonDeepVerification::CERT_FILENAME))
      assert_honest_boundaries(report)
      assert_no_user_home_paths(report)
    end

    run_cli({ "scenario" => "python_sqlite_wal_and_ctypes_ffi_verification" }) do |code, report, _dup, out, err, _dir|
      assert_equal 0, code, out + err
      refute_nil report
      assert_equal "checked", report.fetch("status")
      assert_equal "proved", report.dig("certificate", "status")
      assert_honest_boundaries(report)
      assert_no_user_home_paths(report)
    end

    run_cli({ "scenario" => "python_monkey_patch_and_zero_div_counterexample" }) do |code, report, _dup, out, err, _dir|
      assert_equal 1, code, out + err
      refute_nil report
      assert_equal "refuted", report.fetch("status")
      assert_equal "proved", report.dig("certificate", "status")
      assert_honest_boundaries(report)
      assert_no_user_home_paths(report)
    end

    run_cli({ "scenario" => "python_lock_cycle_deadlock_counterexample" }) do |code, report, _dup, out, err, _dir|
      assert_equal 1, code, out + err
      refute_nil report
      assert_equal "refuted", report.fetch("status")
      assert_equal "proved", report.dig("certificate", "status")
      assert_honest_boundaries(report)
      assert_no_user_home_paths(report)
    end

    run_cli({ "scenario" => "python_arbitrary_eval_and_opaque_c_ext_fail_closed" }) do |code, report, _dup, out, err, _dir|
      assert_equal 1, code, out + err
      refute_nil report
      assert_equal "unknown", report.fetch("status")
      assert_equal true, report.fetch("fail_closed")
      assert_equal "proved", report.dig("certificate", "status")
      assert_honest_boundaries(report)
      assert_no_user_home_paths(report)
    end

    run_cli({ "scenario" => "unsupported_scenario" }) do |code, report, _dup, out, err, _dir|
      assert_equal 1, code, out + err
      refute_nil report
      assert_equal "unknown", report.fetch("status")
      assert_honest_boundaries(report)
      assert_no_user_home_paths(report)
    end

    run_cli(nil, args: []) do |code, report, _dup, _out, _err, _dir|
      assert_equal 2, code
      assert_nil report
    end

    run_cli(nil, raw: :missing_file) do |code, report, _dup, _out, _err, _dir|
      assert_equal 2, code
      assert_nil report
    end

    run_cli(nil, raw: "{bad json") do |code, report, _dup, _out, _err, _dir|
      assert_equal 2, code
      assert_nil report
    end

    run_cli(nil, raw: "[1, 2, 3]") do |code, report, _dup, _out, _err, _dir|
      assert_equal 2, code
      assert_nil report
    end
  end
end
