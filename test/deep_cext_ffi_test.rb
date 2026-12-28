# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/deep_cext_ffi"

class DeepCExtFfiTest < Minitest::Test
  REPO_ROOT = File.expand_path("..", __dir__)
  TOOL = File.expand_path("../tools/deep_cext_ffi.rb", __dir__)
  ALWAYS_UNKNOWN_KEYS = %w[
    opaque_binary_shared_library
    arbitrary_c_pointer_aliasing
    os_kernel_and_hardware_syscalls
  ].freeze

  def assert_always_unknown(document)
    ALWAYS_UNKNOWN_KEYS.each do |key|
      assert_equal "unknown", document.fetch(key),
                   "missing top-level #{key}: #{document.inspect}"
      assert_equal "unknown", document.dig("unknowns", key),
                   "missing nested #{key}: #{document.inspect}"
    end
  end

  def assert_live_runtime(document)
    runtime = document.fetch("runtime")
    assert_equal true, runtime["cruby_3_4_13"], runtime.inspect
    assert_equal "1.1.6", runtime["fiddle_version"], runtime.inspect
    assert_equal true, runtime["fiddle_1_1_6"], runtime.inspect
  end

  def assert_proved_certificate(result, concrete_theorem)
    certificate = result.fetch("certificate")
    assert_equal "proved", certificate.fetch("status"), result.inspect
    assert_equal concrete_theorem, certificate["concrete_theorem"]
    filename = certificate.fetch("file")
    base_dir = result.fetch("output_dir")
    path = File.join(base_dir, filename)
    assert File.file?(path), "missing certificate file #{path}"
    source = File.read(path, encoding: "UTF-8")
    assert source.ascii_only?, "certificate must be pure ASCII"
    assert_includes source, "namespace DeepCExtFfi"
    assert_includes source, concrete_theorem
    RailsFormal::DeepCExtFfi::LEAN_THEOREMS.each do |theorem|
      assert_includes source, "theorem #{theorem}"
    end
    refute_match(/\b(sorry|admit|axiom|native_decide|partial)\b/, source)
    assert_equal true, RailsFormal::DeepCExtFfi.certificate_intact?(base_dir, result)
  end

  def run_cli(spec, raw: nil, args: nil)
    Dir.mktmpdir("w189_cli_") do |dir|
      spec_path = File.join(dir, "scenario.json")
      out_dir = File.join(dir, "out")
      File.binwrite(spec_path, raw || JSON.generate(spec))
      command_args = args || [spec_path, out_dir]
      out, err, status = Open3.capture3(RbConfig.ruby, TOOL, *command_args)
      report_path = File.join(out_dir, "deep_cext_ffi_result.json")
      result_path = File.join(out_dir, "result.json")
      report = File.file?(report_path) ? JSON.parse(File.read(report_path, encoding: "UTF-8")) : nil
      duplicate = File.file?(result_path) ? JSON.parse(File.read(result_path, encoding: "UTF-8")) : nil
      yield status.exitstatus, report, duplicate, out, err, out_dir
    end
  end

  def test_fixnum_tagging_and_safe_arith_ffi_real_gcc_and_fiddle
    Dir.mktmpdir("w189_fixnum_") do |dir|
      result = RailsFormal::DeepCExtFfi.analyze(
        { "scenario" => "fixnum_tagging_and_safe_arith_ffi" }, dir
      )
      assert_equal "checked_proved", result.fetch("status"), result.inspect
      assert_equal "checked", result.fetch("verify_outcome")
      assert_equal true, result.fetch("checked")
      assert_equal false, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_equal false, result.fetch("fail_closed")
      assert_equal "passed", result["c_contract_status"]
      assert_equal 0, result.dig("compile", "gcc_exit_code"), result.dig("compile", "gcc_stderr")
      assert_equal true, result["gcc_compiled"]
      assert_equal true, result["compile_ok"]
      assert_equal true, result["fiddle_executed"]
      assert_operator result.dig("compile", "dll_size").to_i, :>, 0
      assert_equal 64, result.dig("compile", "dll_sha256").to_s.length
      assert_equal %w[rb_fixnum_tag rb_fixnum_untag safe_bounded_sum],
                   result["c_functions"].sort
      assert_equal true, result["fixnum_roundtrip"]
      assert_equal true, result["tag_matches_spec"]
      assert_equal true, result["untag_matches_spec"]
      assert_equal true, result["safe_bounded_sum_matches_spec"]
      assert_equal true, result["out_of_bounds_rejected"]
      cases = result.dig("ffi", "cases")
      refute_empty cases
      assert cases.all? { |row| row["tagged"] == row["expected_tagged"] }
      assert cases.all? { |row| row["untagged"] == row["n"] }
      row = cases.find { |entry| entry["n"] == 21 }
      assert_equal 43, row["tagged"]
      assert_equal 21, row["untagged"]
      assert_live_runtime(result)
      assert_proved_certificate(result, "concreteFixnumTagRoundtrip")
      assert_always_unknown(result)
    end
  end

  def test_tampered_c_source_contract_is_rejected
    Dir.mktmpdir("w189_bad_c_") do |dir|
      source = RailsFormal::DeepCExtFfi::C_SOURCE_A.sub(
        /if \(a < -W189_BOUND.*?return W189_OOB_SENTINEL;\s*\}/m, ""
      )
      refute_equal RailsFormal::DeepCExtFfi::C_SOURCE_A, source
      result = RailsFormal::DeepCExtFfi.analyze(
        { "scenario" => "fixnum_tagging_and_safe_arith_ffi", "c_source" => source }, dir
      )
      assert_equal "unknown", result.fetch("status"), result.inspect
      assert_equal false, result.fetch("checked")
      assert_equal "violated", result["c_contract_status"]
      assert_includes result.dig("c_contract", "violations"), "missing_bounds_guard"
      assert_equal true, result.dig("certificate", "status") == "proved"
      assert_always_unknown(result)
    end
  end

  def test_gc_guard_pinned_live_contract_real_ffi_buffer_transform
    Dir.mktmpdir("w189_gc_guard_") do |dir|
      result = RailsFormal::DeepCExtFfi.analyze(
        { "scenario" => "gc_guard_pinned_live_contract" }, dir
      )
      assert_equal "checked_proved", result.fetch("status"), result.inspect
      assert_equal "checked", result.fetch("verify_outcome")
      assert_equal true, result.fetch("checked")
      assert_equal true, result.fetch("proved")
      assert_equal true, result["gcc_compiled"]
      assert_equal true, result["fiddle_executed"]
      assert_equal "passed", result["c_contract_status"]
      assert_equal true, result["c_contract"]["rb_gc_guard_present"]
      assert_equal "RB_GC_GUARD(val)", result["c_contract"]["guard_macro"]
      assert_equal true, result["rb_gc_guard_pinned"]
      assert_equal [11, 12, 13, 99], result["observed_output"]
      assert_equal [11, 12, 13, 99], result.dig("ffi", "expected_output")
      assert_equal 3, result.dig("ffi", "bytes_transformed")
      assert_equal true, result["transform_matches_spec"]
      assert_equal true, result["tail_guard_preserved"]
      assert_live_runtime(result)
      assert_proved_certificate(result, "concreteGcGuardPreservesLive")
      assert_always_unknown(result)
    end
  end

  def test_unguarded_gc_uaf_detected_refuted_with_lean_counterexample
    Dir.mktmpdir("w189_uaf_") do |dir|
      result = RailsFormal::DeepCExtFfi.analyze(
        { "scenario" => "unguarded_gc_uaf_detected" }, dir
      )
      assert_equal "refuted", result.fetch("status"), result.inspect
      assert_equal "refuted", result.fetch("verify_outcome")
      assert_equal false, result.fetch("checked")
      assert_equal true, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_equal true, result["gcc_compiled"]
      assert_equal true, result["fiddle_executed"]
      assert_equal 42, result["ffi_probe_result"]
      assert_equal "violated", result["c_contract_status"]
      assert_equal true, result["uaf_detected"]
      assert_equal true, result["unguarded_allocation_across_gc"]
      assert_equal false, result["has_rb_gc_guard"]
      assert_includes result.dig("c_contract", "unguarded_functions"), "unguarded_gc_uaf"
      assert_equal true, result.dig("certificate", "status") == "proved"
      assert_proved_certificate(result, "concreteUnguardedGcUafCounterexample")
      assert_always_unknown(result)
    end
  end

  def test_rb_ensure_cleanup_on_raise_balances_normal_and_raise_paths
    Dir.mktmpdir("w189_ensure_") do |dir|
      result = RailsFormal::DeepCExtFfi.analyze(
        { "scenario" => "rb_ensure_cleanup_on_raise" }, dir
      )
      assert_equal "checked_proved", result.fetch("status"), result.inspect
      assert_equal "checked", result.fetch("verify_outcome")
      assert_equal true, result.fetch("checked")
      assert_equal true, result.fetch("proved")
      assert_equal true, result["gcc_compiled"]
      assert_equal true, result["fiddle_executed"]
      assert_equal "passed", result["c_contract_status"]
      assert_equal true, result["rb_ensure_present"]
      assert_equal true, result["rb_raise_present"]
      assert_equal true, result["cleanup_handle_present"]
      assert_equal 0, result["normal_return_leaked"]
      assert_equal 0, result["rb_raise_exit_leaked"]
      assert_equal 0, result.dig("ffi", "open_handles_after_normal")
      assert_equal 0, result.dig("ffi", "open_handles_after_raise")
      assert_equal true, result["normal_balance_preserved"]
      assert_equal true, result["raise_balance_preserved"]
      assert_equal true, result["resource_balance_preserved"]
      assert_live_runtime(result)
      assert_proved_certificate(result, "concreteRbEnsureCleanupBalanced")
      assert_always_unknown(result)
    end
  end

  def test_opaque_binary_dll_fail_closed
    Dir.mktmpdir("w189_opaque_") do |dir|
      result = RailsFormal::DeepCExtFfi.analyze(
        { "scenario" => "opaque_binary_dll_fail_closed", "has_c_source" => false }, dir
      )
      assert_equal "unknown", result.fetch("status"), result.inspect
      assert_equal "unknown", result.fetch("model_status")
      assert_equal "unknown", result.fetch("verify_outcome")
      assert_equal false, result.fetch("checked")
      assert_equal false, result.fetch("refuted")
      assert_equal false, result.fetch("proved")
      assert_equal true, result.fetch("fail_closed")
      assert_equal false, result["has_c_source"]
      assert_equal false, result["hasCSource"]
      assert_equal false, result["c_source_available"]
      assert_equal "not_analyzed", result.dig("c_contract", "status")
      assert_equal "opaque_binary_without_c_source", result["reason"]
      assert_match(/\.dll\z/i, result["binary_file"].to_s)
      assert File.file?(result["binary_path"].to_s)
      assert_operator result["binary_size"].to_i, :>, 0
      assert_equal 64, result["binary_sha256"].to_s.length
      refute_equal "checked_proved", result["status"]
      refute_equal "safe", result["verify_outcome"]
      assert_equal true, result.dig("certificate", "status") == "proved"
      assert_proved_certificate(result, "concreteOpaqueBinaryFailsClosed")
      assert_always_unknown(result)
    end
  end

  def test_tampered_lean_certificate_rejected
    Dir.mktmpdir("w189_tamper_") do |dir|
      result = RailsFormal::DeepCExtFfi.analyze(
        { "scenario" => "fixnum_tagging_and_safe_arith_ffi" }, dir
      )
      concrete = "concreteFixnumTagRoundtrip"
      expected_theorems = RailsFormal::DeepCExtFfi::LEAN_THEOREMS + [concrete]
      filename = result.dig("certificate", "file")
      cert_path = File.join(dir, filename)
      source = File.read(cert_path, encoding: "UTF-8")

      baseline = RailsFormal::DeepCExtFfi.verify_certificate(
        dir, "baseline.lean", source, expected_theorems: expected_theorems
      )
      assert_equal "proved", baseline.fetch("status"), baseline.inspect

      forbidden = source.sub(
        "theorem #{concrete} :",
        "theorem tamperedSorry : False := by sorry\n\ntheorem #{concrete} :"
      )
      refute_equal source, forbidden
      rejected_forbidden = RailsFormal::DeepCExtFfi.verify_certificate(
        dir, "tampered_forbidden.lean", forbidden, expected_theorems: expected_theorems
      )
      assert_equal "unknown", rejected_forbidden.fetch("status"), rejected_forbidden.inspect
      assert_equal "forbidden_proof_token", rejected_forbidden.fetch("reason")

      false_statement = source.sub(
        "isFixnumVal (fixnumTag concreteLiveFixnumInput) = true :=",
        "isFixnumVal (fixnumTag concreteLiveFixnumInput) = false :="
      )
      refute_equal source, false_statement
      rejected_false = RailsFormal::DeepCExtFfi.verify_certificate(
        dir, "tampered_false.lean", false_statement, expected_theorems: expected_theorems
      )
      assert_equal "unknown", rejected_false.fetch("status"), rejected_false.inspect
      refute_equal "proved", rejected_false.fetch("status")

      missing = RailsFormal::DeepCExtFfi.verify_certificate(
        dir, "missing_theorem.lean", source.sub("theorem #{concrete}", "def #{concrete}Renamed"),
        expected_theorems: expected_theorems
      )
      assert_equal "unknown", missing.fetch("status"), missing.inspect
      assert_equal "missing_expected_theorem", missing.fetch("reason")

      digest_rejected = RailsFormal::DeepCExtFfi.verify_certificate_file(
        dir, filename, expected_sha256: "0" * 64, expected_theorems: expected_theorems
      )
      assert_equal "unknown", digest_rejected.fetch("status"), digest_rejected.inspect
      assert_equal "certificate_sha256_mismatch", digest_rejected.fetch("reason")

      assert_equal true, RailsFormal::DeepCExtFfi.certificate_intact?(dir, result)
      File.open(cert_path, "ab") { |file| file.write("\n-- tampered\n") }
      assert_equal false, RailsFormal::DeepCExtFfi.certificate_intact?(dir, result)
    end
  end

  def test_cli_exit_codes_and_outputs
    run_cli({ "scenario" => "fixnum_tagging_and_safe_arith_ffi" }) do |code, report, duplicate, out, err, out_dir|
      assert_equal 0, code, out + err
      refute_nil report
      assert_equal report, duplicate
      assert_equal "checked_proved", report.fetch("status")
      assert_equal true, report.fetch("checked")
      assert_equal true, report.fetch("proved")
      assert File.file?(File.join(out_dir, "deep_cext_ffi.lean"))
      assert_always_unknown(report)
    end

    run_cli({ "scenario" => "unguarded_gc_uaf_detected" }) do |code, report, _duplicate, out, err, _out_dir|
      assert_equal 1, code, out + err
      refute_nil report
      assert_equal "refuted", report.fetch("status")
      assert_equal true, report.fetch("refuted")
      assert_equal "proved", report.dig("certificate", "status")
      assert_always_unknown(report)
    end

    run_cli({ "scenario" => "opaque_binary_dll_fail_closed" }) do |code, report, _duplicate, out, err, _out_dir|
      assert_equal 1, code, out + err
      refute_nil report
      assert_equal "unknown", report.fetch("status")
      assert_equal true, report.fetch("fail_closed")
      assert_equal "proved", report.dig("certificate", "status")
      assert_always_unknown(report)
    end

    run_cli({ "scenario" => "rb_ensure_cleanup_on_raise" }) do |code, report, _duplicate, out, err, _out_dir|
      assert_equal 0, code, out + err
      refute_nil report
      assert_equal "checked_proved", report.fetch("status")
      assert_always_unknown(report)
    end

    run_cli(nil, args: []) do |code, report, _duplicate, _out, _err, _out_dir|
      assert_equal 2, code
      assert_nil report
    end

    run_cli(nil, raw: "{bad json") do |code, report, _duplicate, _out, _err, _out_dir|
      assert_equal 2, code
      assert_nil report
    end

    run_cli({ "scenario" => "unsupported_scenario" }) do |code, report, _duplicate, out, err, _out_dir|
      assert_equal 1, code, out + err
      refute_nil report
      assert_equal "unknown", report.fetch("status")
      assert_always_unknown(report)
    end
  end
end
