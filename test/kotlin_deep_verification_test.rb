# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/kotlin_deep_verification"

class KotlinDeepVerificationTest < Minitest::Test
  REPO_ROOT = File.expand_path("..", __dir__)
  TOOL = File.join(REPO_ROOT, "tools", "kotlin_deep_verification.rb")
  LEAN_FILE = File.join(REPO_ROOT, "Rails", "KotlinDeepVerification.lean")

  USER_PATH_PATTERN = /(?:[A-Za-z]:\\Users\\|[A-Za-z]:\/Users\/|\/Users\/|\/home\/)/i

  EXPECTED_BOUNDARIES = {
    "kotlin_k2_compiler_and_jvm_tcb" => "unknown",
    "java_platform_type_nullability_escape" => "unknown",
    "arbitrary_kotlin_reflection_and_bytecode_weaving" => "unknown",
    "whole_program_unconditional_decision" => "unknown",
    "normative_approved" => false,
    "human_understanding_evaluation" => "not_run"
  }.freeze

  def assert_honest_boundaries_and_no_pii(report)
    EXPECTED_BOUNDARIES.each do |key, expected|
      assert_equal expected, report.fetch(key), "top-level boundary #{key} mismatch"
      assert_equal expected, report.dig("honest_boundaries", key), "nested boundary #{key} mismatch"
    end
    RailsFormal::KotlinDeepVerification::ALWAYS_UNKNOWN.each do |key, expected|
      assert_equal expected, report.dig("unknowns", key), "unknowns #{key} mismatch"
    end
    raw = JSON.generate(report)
    refute_match USER_PATH_PATTERN, raw, "user-home path leaked into report JSON: #{raw}"
  end

  def assert_live_kotlin_and_jdk(report)
    runtime = report.fetch("runtime")
    assert_equal "2.2.21", runtime["kotlin_version"], runtime.inspect
    assert_equal "1.8.0", runtime["coroutines_version"], runtime.inspect
    assert_equal true, runtime["jdk_21"], runtime.inspect
    assert_equal true, runtime["javap_available"], runtime.inspect
    assert_equal true, runtime["kotlin_cache_available"], runtime.inspect
  end

  def assert_proved_certificate(report, out_dir, concrete_theorem)
    certificate = report.fetch("certificate")
    assert_equal "proved", certificate.fetch("status"), report.inspect
    assert_equal concrete_theorem, certificate.fetch("concrete_theorem")
    filename = certificate.fetch("file")
    path = File.join(out_dir, filename)
    assert File.file?(path), "missing certificate file #{path}"
    source = File.read(path, encoding: "UTF-8")
    assert source.ascii_only?, "certificate must be pure ASCII"
    assert_includes source, "namespace KotlinDeepVerification"
    assert_includes source, "theorem #{concrete_theorem}"
    RailsFormal::KotlinDeepVerification::LEAN_THEOREMS.each do |theorem|
      assert_includes source, "theorem #{theorem}"
    end
    refute_match(/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/, source)
    assert_equal true, RailsFormal::KotlinDeepVerification.certificate_intact?(out_dir, report)
  end

  def run_cli(spec, raw: nil, args: nil)
    Dir.mktmpdir("w228_cli_") do |dir|
      spec_path = File.join(dir, "scenario.json")
      out_dir = File.join(dir, "out")
      File.binwrite(spec_path, raw || JSON.generate(spec))
      command_args = args || [spec_path, out_dir]
      out, err, status = Open3.capture3(RbConfig.ruby, TOOL, *command_args)
      report_path = File.join(out_dir, "kotlin_deep_verification_result.json")
      dup_path = File.join(out_dir, "report.json")
      report = File.file?(report_path) ? JSON.parse(File.read(report_path, encoding: "UTF-8")) : nil
      duplicate = File.file?(dup_path) ? JSON.parse(File.read(dup_path, encoding: "UTF-8")) : nil
      yield status.exitstatus, report, duplicate, out, err, out_dir
    end
  end

  def test_lean_module_pure_ascii_zero_warnings_and_all_six_theorems
    bytes = File.binread(LEAN_FILE).bytes
    assert_equal 0, bytes.count { |b| b > 127 }, "Lean module must be pure ASCII"
    source = File.read(LEAN_FILE, encoding: "UTF-8")
    refute_match(/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/, source)
    RailsFormal::KotlinDeepVerification::LEAN_THEOREMS.each do |theorem|
      assert_match(/^\s*theorem\s+#{Regexp.escape(theorem)}\b/, source)
    end
    out, err, status = Open3.capture3("lean", LEAN_FILE)
    assert_equal 0, status.exitstatus, "lean failed: #{out}#{err}"
    assert_equal "", out.strip, "lean emitted stdout/warnings: #{out}"
    assert_equal "", err.strip, "lean emitted stderr: #{err}"
  end

  def test_scenario_1_sealed_smart_cast_and_javap_bytecode_live
    Dir.mktmpdir("w228_s1_") do |dir|
      result = RailsFormal::KotlinDeepVerification.analyze(
        { "scenario" => "kotlin_sealed_smart_cast_and_javap_bytecode" }, dir
      )
      assert_equal "checked", result.fetch("status"), result.inspect
      assert_equal true, result.fetch("checked")
      assert_equal false, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_equal false, result.fetch("fail_closed")
      assert_nil result["reason"]
      assert_equal true, result["kotlin_compiled"]
      assert_equal true, result["jvm_executed"]
      assert_equal 0, result["javap_exit_code"]

      javap = result.fetch("javap_checks")
      assert_equal true, javap["has_ifnull"], javap.inspect
      assert_equal true, javap["has_instanceof"], javap.inspect
      assert_equal true, javap["has_checkcast"], javap.inspect
      assert_equal true, javap["has_invokevirtual"], javap.inspect
      assert_equal true, javap["has_tailrec_goto_backedge"], javap.inspect
      assert_equal false, javap["has_recursive_call"], javap.inspect
      assert_equal true, javap["bytecode_ok"], javap.inspect

      assert_equal true, result["outputs_match_lean_model"]
      assert_equal 5050, result["sum_down_observed"]
      assert_live_kotlin_and_jdk(result)
      assert_proved_certificate(result, dir, "concreteSealedSmartCastAndBytecode")
      assert_honest_boundaries_and_no_pii(result)
    end
  end

  def test_tampered_kotlin_source_without_tailrec_fails_closed
    Dir.mktmpdir("w228_notailrec_") do |dir|
      non_tailrec_source = RailsFormal::KotlinDeepVerification::KOTLIN_SOURCE_SEALED.sub(
        "tailrec fun sumDown(n: Int, acc: Int = 0): Int =",
        "fun sumDown(n: Int, acc: Int = 0): Int ="
      )
      refute_equal RailsFormal::KotlinDeepVerification::KOTLIN_SOURCE_SEALED, non_tailrec_source
      result = RailsFormal::KotlinDeepVerification.analyze(
        { "scenario" => "kotlin_sealed_smart_cast_and_javap_bytecode", "kotlin_source" => non_tailrec_source },
        dir
      )
      assert_equal "unknown", result.fetch("status"), result.inspect
      assert_equal false, result.fetch("checked")
      assert_equal true, result.fetch("fail_closed")
      assert_equal true, result.dig("javap_checks", "has_recursive_call")
      assert_equal false, result.dig("javap_checks", "has_tailrec_goto_backedge")
      assert_equal false, result.dig("javap_checks", "bytecode_ok")
      assert_honest_boundaries_and_no_pii(result)
    end
  end

  def test_scenario_2_coroutines_mutex_conservation_live
    Dir.mktmpdir("w228_s2_") do |dir|
      result = RailsFormal::KotlinDeepVerification.analyze(
        { "scenario" => "kotlin_coroutines_mutex_conservation" }, dir
      )
      assert_equal "checked", result.fetch("status"), result.inspect
      assert_equal true, result.fetch("checked")
      assert_equal false, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_equal false, result.fetch("fail_closed")
      assert_nil result["reason"]
      assert_equal 100, result["workers"]
      assert_equal 10, result["iterations"]
      assert_equal 1000, result["expected_balance"]
      assert_equal 1000, result["observed_balance"]
      assert_equal true, result["mutex_conserved"]
      assert_equal true, result["uses_coroutines_mutex"]
      assert_live_kotlin_and_jdk(result)
      assert_proved_certificate(result, dir, "concreteCoroutinesMutexConservation")
      assert_honest_boundaries_and_no_pii(result)
    end
  end

  def test_scenario_3_bang_npe_and_int32_wrap_counterexample_live
    Dir.mktmpdir("w228_s3_") do |dir|
      result = RailsFormal::KotlinDeepVerification.analyze(
        { "scenario" => "kotlin_bang_npe_and_int32_wrap_counterexample" }, dir
      )
      assert_equal "refuted", result.fetch("status"), result.inspect
      assert_equal false, result.fetch("checked")
      assert_equal true, result.fetch("refuted")
      assert_equal true, result.fetch("counterexample")
      assert_equal true, result.fetch("proved")
      assert_equal true, result["elvis_fallback_ok"]
      assert_equal(-1, result["elvis_fallback_value"])
      assert_equal true, result["npe_caught"]
      assert_equal "java.lang.NullPointerException", result["exception_class"]
      assert_equal(-2_147_483_648, result["int32_max_plus_one"])
      assert_equal 2_147_483_647, result["int32_min_minus_one"]
      assert_equal true, result["int32_max_wrapped"]
      assert_equal true, result["int32_min_wrapped"]
      assert_equal true, result["counterexample_reproduced"]
      assert_live_kotlin_and_jdk(result)
      assert_proved_certificate(result, dir, "concreteBangNpeAndInt32WrapCounterexample")
      assert_honest_boundaries_and_no_pii(result)
    end
  end

  def test_scenario_4_coroutine_unsync_race_counterexample_live
    Dir.mktmpdir("w228_s4_") do |dir|
      result = RailsFormal::KotlinDeepVerification.analyze(
        { "scenario" => "kotlin_coroutine_unsync_race_counterexample" }, dir
      )
      assert_equal "refuted", result.fetch("status"), result.inspect
      assert_equal false, result.fetch("checked")
      assert_equal true, result.fetch("refuted")
      assert_equal true, result.fetch("counterexample")
      assert_equal true, result.fetch("proved")
      assert_equal false, result["uses_coroutines_mutex"]
      assert_equal true, result["race_reproduced"]
      assert_operator result["observed_balance"], :<, result["expected_balance"]
      assert_operator result["lost_updates"], :>, 0
      assert_live_kotlin_and_jdk(result)
      assert_proved_certificate(result, dir, "concreteCoroutineUnsyncRaceCounterexample")
      assert_honest_boundaries_and_no_pii(result)
    end
  end

  def test_scenario_5_java_platform_type_and_reflection_fail_closed_live
    Dir.mktmpdir("w228_s5_") do |dir|
      result = RailsFormal::KotlinDeepVerification.analyze(
        { "scenario" => "kotlin_java_platform_type_and_reflection_fail_closed" }, dir
      )
      assert_equal "unknown", result.fetch("status"), result.inspect
      assert_equal false, result.fetch("checked")
      assert_equal false, result.fetch("refuted")
      assert_equal false, result.fetch("proved")
      assert_equal true, result.fetch("fail_closed")
      assert_equal true, result["java_platform_type_escape_detected"]
      assert_equal true, result["platform_npe_observed"]
      assert_equal true, result["kotlin_reflection_boundary_detected"]
      assert_equal true, result["reflection_probe_observed"]
      assert_live_kotlin_and_jdk(result)
      assert_proved_certificate(result, dir, "concreteJavaPlatformTypeAndReflectionFailClosed")
      assert_honest_boundaries_and_no_pii(result)
    end
  end

  def test_tampered_lean_certificate_rejected
    Dir.mktmpdir("w228_tamper_") do |dir|
      result = RailsFormal::KotlinDeepVerification.analyze(
        { "scenario" => "kotlin_bang_npe_and_int32_wrap_counterexample" }, dir
      )
      concrete = "concreteBangNpeAndInt32WrapCounterexample"
      expected_theorems = RailsFormal::KotlinDeepVerification::LEAN_THEOREMS + [concrete]
      filename = result.dig("certificate", "file")
      cert_path = File.join(dir, filename)
      source = File.read(cert_path, encoding: "UTF-8")

      baseline = RailsFormal::KotlinDeepVerification.verify_certificate(
        dir, "baseline.lean", source, expected_theorems: expected_theorems
      )
      assert_equal "proved", baseline.fetch("status"), baseline.inspect

      with_sorry = source.sub(
        "theorem #{concrete} :",
        "theorem tamperedSorry : False := by sorry\n\ntheorem #{concrete} :"
      )
      refute_equal source, with_sorry
      rejected_sorry = RailsFormal::KotlinDeepVerification.verify_certificate(
        dir, "tampered_sorry.lean", with_sorry, expected_theorems: expected_theorems
      )
      assert_equal "unknown", rejected_sorry.fetch("status")
      assert_equal "forbidden_proof_token", rejected_sorry.fetch("reason")

      false_claim = source.sub(
        "int32Wrap (int32Max + 1) = int32Min",
        "int32Wrap (int32Max + 1) = int32Max"
      )
      refute_equal source, false_claim
      rejected_false = RailsFormal::KotlinDeepVerification.verify_certificate(
        dir, "tampered_false.lean", false_claim, expected_theorems: expected_theorems
      )
      assert_equal "unknown", rejected_false.fetch("status")
      refute_equal "proved", rejected_false.fetch("status")

      missing = RailsFormal::KotlinDeepVerification.verify_certificate(
        dir, "missing_thm.lean", source.sub("theorem #{concrete}", "def #{concrete}Renamed"),
        expected_theorems: expected_theorems
      )
      assert_equal "unknown", missing.fetch("status")
      assert_equal "missing_expected_theorem", missing.fetch("reason")

      bad_sha = RailsFormal::KotlinDeepVerification.verify_certificate_file(
        dir, filename, expected_sha256: "0" * 64, expected_theorems: expected_theorems
      )
      assert_equal "unknown", bad_sha.fetch("status")
      assert_equal "certificate_sha256_mismatch", bad_sha.fetch("reason")

      assert_equal true, RailsFormal::KotlinDeepVerification.certificate_intact?(dir, result)
      File.open(cert_path, "ab") { |f| f.write("\n-- tampered\n") }
      assert_equal false, RailsFormal::KotlinDeepVerification.certificate_intact?(dir, result)
    end
  end

  def test_cli_exit_codes_0_1_2_and_zero_user_paths
    run_cli({ "scenario" => "kotlin_sealed_smart_cast_and_javap_bytecode" }) do |code, report, dup, out, err, out_dir|
      assert_equal 0, code, out + err
      refute_nil report
      assert_equal report, dup
      assert_equal "checked", report.fetch("status")
      assert File.file?(File.join(out_dir, RailsFormal::KotlinDeepVerification::CERT_FILENAME))
      assert_honest_boundaries_and_no_pii(report)
    end

    run_cli({ "scenario" => "kotlin_coroutines_mutex_conservation" }) do |code, report, _dup, out, err, _out_dir|
      assert_equal 0, code, out + err
      refute_nil report
      assert_equal "checked", report.fetch("status")
      assert_honest_boundaries_and_no_pii(report)
    end

    run_cli({ "scenario" => "kotlin_bang_npe_and_int32_wrap_counterexample" }) do |code, report, _dup, out, err, _out_dir|
      assert_equal 1, code, out + err
      refute_nil report
      assert_equal "refuted", report.fetch("status")
      assert_equal "proved", report.dig("certificate", "status")
      assert_honest_boundaries_and_no_pii(report)
    end

    run_cli({ "scenario" => "kotlin_coroutine_unsync_race_counterexample" }) do |code, report, _dup, out, err, _out_dir|
      assert_equal 1, code, out + err
      refute_nil report
      assert_equal "refuted", report.fetch("status")
      assert_equal "proved", report.dig("certificate", "status")
      assert_honest_boundaries_and_no_pii(report)
    end

    run_cli({ "scenario" => "kotlin_java_platform_type_and_reflection_fail_closed" }) do |code, report, _dup, out, err, _out_dir|
      assert_equal 1, code, out + err
      refute_nil report
      assert_equal "unknown", report.fetch("status")
      assert_equal true, report.fetch("fail_closed")
      assert_equal "proved", report.dig("certificate", "status")
      assert_honest_boundaries_and_no_pii(report)
    end

    run_cli({ "scenario" => "unsupported_scenario" }) do |code, report, _dup, out, err, _out_dir|
      assert_equal 1, code, out + err
      refute_nil report
      assert_equal "unknown", report.fetch("status")
      assert_honest_boundaries_and_no_pii(report)
    end

    run_cli(nil, args: []) do |code, report, _dup, _out, _err, _out_dir|
      assert_equal 2, code
      assert_nil report
    end

    run_cli(nil, raw: "{bad json") do |code, report, _dup, _out, _err, _out_dir|
      assert_equal 2, code
      assert_nil report
    end
  end
end
