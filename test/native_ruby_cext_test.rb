# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/native_ruby_cext"

class NativeRubyCExtTest < Minitest::Test
  TOOL = File.expand_path("../tools/native_ruby_cext.rb", __dir__)
  ALWAYS_UNKNOWN_KEYS = %w[
    opaque_binary_so_without_source
    arbitrary_c_aliasing_undecidable
    os_kernel_and_compiler_tcb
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
    assert_equal "ruby", runtime["ruby_engine"], runtime.inspect
    assert_equal "3.4.13", runtime["ruby_version"], runtime.inspect
    assert_equal true, runtime["ruby_header_present"], runtime.inspect
    assert_equal true, runtime["gcc_bin_dir_present"], runtime.inspect
    assert_equal "so", runtime["DLEXT"], runtime.inspect
    assert_equal "-lx64-ucrt-ruby340",
                 runtime["LIBRUBYARG_SHARED"], runtime.inspect
  end

  def assert_proved_certificate(result, concrete_theorem)
    certificate = result.fetch("certificate")
    assert_equal "proved", certificate.fetch("status"), result.inspect
    assert_equal concrete_theorem, certificate["concrete_theorem"]
    filename = certificate.fetch("file")
    assert_equal "native_ruby_cext.lean", filename
    base_dir = result.fetch("output_dir")
    path = File.join(base_dir, filename)
    assert File.file?(path), "missing certificate file #{path}"
    source = File.read(path, encoding: "UTF-8")
    assert source.ascii_only?, "certificate must be pure ASCII"
    assert_includes source, "namespace NativeRubyCExt"
    assert_includes source, concrete_theorem
    RailsFormal::NativeRubyCExt::LEAN_THEOREMS.each do |theorem|
      assert_includes source, "theorem #{theorem}"
    end
    refute_match(
      /\b(sorry|admit|axiom|native_decide|partial)\b/, source
    )
    assert_equal true,
                 RailsFormal::NativeRubyCExt.certificate_intact?(base_dir, result)
  end

  def assert_real_so_build(result)
    compile = result.fetch("compile")
    assert_equal 0, compile["gcc_exit_code"], compile["gcc_stderr"]
    assert_equal true, compile["ok"]
    assert_equal true, result["gcc_compiled"]
    assert_equal true, result["compile_ok"]
    assert_match(/\.so\z/, compile["so_file"].to_s)
    assert_match(/\.c\z/, compile["c_file"].to_s)
    assert_operator compile["so_size"].to_i, :>, 0
    assert_equal 64, compile["so_sha256"].to_s.length
    assert File.file?(compile["so_path"].to_s)
    assert_includes compile["gcc_command"].to_s, "gcc -O2 -shared"
    assert_includes compile["gcc_command"].to_s, "-lx64-ucrt-ruby340"
    c_source = File.read(compile["c_path"], encoding: "UTF-8")
    assert_includes c_source, "#include <ruby.h>"
    assert_equal "passed", result["c_contract_status"]
    assert_equal true, result.dig("c_contract", "include_ruby_h")
    assert_equal true, result.dig("c_contract", "init_extension_present")
    assert_equal "Init_native_ext_probe",
                 result.dig("c_contract", "init_extension_name")
    assert_equal true,
                 result.dig("c_contract", "module_registration_present")
    assert_equal 5,
                 result.dig("c_contract",
                            "singleton_method_registration_count")
    assert_equal true, result["child_executed"]
    assert_equal true, result["require_executed"]
    assert_equal 0, result.dig("probe", "child_exit_code")
    assert_equal "ruby", result.dig("child_data", "ruby_engine")
    assert_equal "3.4.13", result.dig("child_data", "ruby_version")
    assert_equal true, result.dig("child_data", "required")
    assert_equal true, result.dig("child_data", "module_defined")
  end

  def run_cli(spec, raw: nil, args: nil)
    Dir.mktmpdir("w194_cli_") do |dir|
      spec_path = File.join(dir, "scenario.json")
      out_dir = File.join(dir, "out")
      File.binwrite(spec_path, raw || JSON.generate(spec))
      command_args = args || [spec_path, out_dir]
      out, err, status = Open3.capture3(
        RbConfig.ruby, TOOL, *command_args
      )
      report_path = File.join(out_dir, "native_ruby_cext_result.json")
      result_path = File.join(out_dir, "result.json")
      report =
        if File.file?(report_path)
          JSON.parse(File.read(report_path, encoding: "UTF-8"))
        end
      duplicate =
        if File.file?(result_path)
          JSON.parse(File.read(result_path, encoding: "UTF-8"))
        end
      yield status.exitstatus, report, duplicate, out, err, out_dir
    end
  end

  def test_native_init_and_type_checked_arith_real_so_build_and_require
    Dir.mktmpdir("w194_arith_") do |dir|
      result = RailsFormal::NativeRubyCExt.analyze(
        { "scenario" => "native_init_and_type_checked_arith" }, dir
      )
      assert_equal "checked_proved", result.fetch("status"), result.inspect
      assert_equal "checked", result.fetch("verify_outcome")
      assert_equal true, result.fetch("checked")
      assert_equal false, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_equal false, result.fetch("fail_closed")
      assert_real_so_build(result)
      assert_equal 42, result["safe_add"]
      assert_equal 42, result["safe_add_result"]
      assert_equal true, result["safe_add_matches"]
      assert_equal true, result["type_error"]
      assert_equal true, result["type_error_raised"]
      assert_equal "TypeError", result["type_error_class"]
      assert_equal true, result["num2long_checked"]
      assert_nil result["reason"]
      assert_live_runtime(result)
      assert_proved_certificate(result, "concreteNativeInitAndTypeCheckedArith")
      assert_always_unknown(result)
    end
  end

  def test_native_rb_gc_guard_across_gc_start_real_so
    Dir.mktmpdir("w194_gc_") do |dir|
      result = RailsFormal::NativeRubyCExt.analyze(
        { "scenario" => "native_rb_gc_guard_across_gc_start" }, dir
      )
      assert_equal "checked_proved", result.fetch("status"), result.inspect
      assert_equal "checked", result.fetch("verify_outcome")
      assert_equal true, result.fetch("checked")
      assert_equal true, result.fetch("proved")
      assert_equal false, result.fetch("fail_closed")
      assert_real_so_build(result)
      assert_equal "lean:ruby", result["gc_guarded_concat"]
      assert_equal "lean:ruby", result["gc_guard_result"]
      assert_equal "lean:ruby", result["observed_gc_string"]
      assert_equal true, result["gc_guard_matches"]
      assert_equal true, result["rb_gc_guard_present"]
      assert_equal true, result["rb_gc_start_present"]
      assert_operator result.dig("c_contract", "rb_gc_guard_count").to_i,
                      :>=, 1
      assert_nil result["reason"]
      assert_live_runtime(result)
      assert_proved_certificate(result, "concreteNativeRbGcGuardAcrossGcStart")
      assert_always_unknown(result)
    end
  end

  def test_native_rb_ensure_cleanup_on_rb_raise_real_so
    Dir.mktmpdir("w194_ensure_") do |dir|
      result = RailsFormal::NativeRubyCExt.analyze(
        { "scenario" => "native_rb_ensure_cleanup_on_rb_raise" }, dir
      )
      assert_equal "checked_proved", result.fetch("status"), result.inspect
      assert_equal "checked", result.fetch("verify_outcome")
      assert_equal true, result.fetch("checked")
      assert_equal true, result.fetch("proved")
      assert_equal false, result.fetch("fail_closed")
      assert_real_so_build(result)
      assert_equal true, result["runtime_error_rescued"]
      assert_equal "RuntimeError", result["runtime_error_class"]
      assert_equal 0, result["open_resources_before"]
      assert_equal 0, result["open_resources_after"]
      assert_equal 0, result["native_open_resources_after_raise"]
      assert_equal true, result["resource_balance_preserved"]
      assert_equal true, result["rb_ensure_present"]
      assert_equal true, result["rb_raise_present"]
      assert_equal true, result["cleanup_callback_present"]
      assert_nil result["reason"]
      assert_live_runtime(result)
      assert_proved_certificate(
        result, "concreteNativeRbEnsureCleanupOnRbRaise"
      )
      assert_always_unknown(result)
    end
  end

  def test_aliased_buffer_corruption_witness_refuted_with_lean_counterexample
    Dir.mktmpdir("w194_alias_") do |dir|
      result = RailsFormal::NativeRubyCExt.analyze(
        { "scenario" => "aliased_buffer_corruption_witness" }, dir
      )
      assert_equal "refuted", result.fetch("status"), result.inspect
      assert_equal "refuted", result.fetch("verify_outcome")
      assert_equal false, result.fetch("checked")
      assert_equal true, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_equal false, result.fetch("fail_closed")
      assert_real_so_build(result)
      assert_equal [10, 20, 10, 20], result["overlap_copy_output"]
      assert_equal [10, 20, 30, 40], result["disjoint_copy_output"]
      assert_equal [10, 20, 30, 40], result["memmove_copy_output"]
      assert_equal [10, 20, 30, 40], result["expected_copy_output"]
      assert_equal true, result["overlap_corrupted"]
      assert_equal true, result["disjoint_copy_matches"]
      assert_equal true, result["memmove_matches"]
      assert_equal "aliased_overlap_copy_corrupted_output",
                   result["reason"]
      assert_equal "proved", result.dig("certificate", "status")
      assert_live_runtime(result)
      assert_proved_certificate(
        result, "concreteAliasedBufferCorruptionWitness"
      )
      assert_always_unknown(result)
    end
  end

  def test_opaque_so_without_source_fail_closed
    Dir.mktmpdir("w194_opaque_") do |dir|
      result = RailsFormal::NativeRubyCExt.analyze(
        {
          "scenario" => "opaque_so_without_source_fail_closed",
          "has_c_source" => false
        }, dir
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
      assert_equal "not_analyzed", result["c_contract_status"]
      assert_equal "opaque_binary_so_without_source", result["reason"]
      assert_match(/\.so\z/, result["binary_file"].to_s)
      assert File.file?(result["binary_path"].to_s)
      assert_operator result["binary_size"].to_i, :>, 0
      assert_equal 64, result["binary_sha256"].to_s.length
      assert_equal true, result["gcc_compiled"]
      assert_equal false, result["child_executed"]
      refute_equal "checked_proved", result["status"]
      refute_equal "safe", result["verify_outcome"]
      assert_equal "proved", result.dig("certificate", "status")
      assert_live_runtime(result)
      assert_proved_certificate(
        result, "concreteOpaqueSoWithoutSourceFailClosed"
      )
      assert_always_unknown(result)
    end
  end

  def test_tampered_lean_certificate_rejected
    Dir.mktmpdir("w194_tamper_") do |dir|
      result = RailsFormal::NativeRubyCExt.analyze(
        { "scenario" => "native_init_and_type_checked_arith" }, dir
      )
      concrete = "concreteNativeInitAndTypeCheckedArith"
      expected_theorems =
        RailsFormal::NativeRubyCExt::LEAN_THEOREMS + [concrete]
      filename = result.dig("certificate", "file")
      cert_path = File.join(dir, filename)
      source = File.read(cert_path, encoding: "UTF-8")

      baseline = RailsFormal::NativeRubyCExt.verify_certificate(
        dir, "baseline.lean", source,
        expected_theorems: expected_theorems
      )
      assert_equal "proved", baseline.fetch("status"), baseline.inspect

      forbidden = source.sub(
        "theorem #{concrete} :",
        "theorem tamperedSorry : False := by sorry\n\ntheorem #{concrete} :"
      )
      refute_equal source, forbidden
      rejected_forbidden = RailsFormal::NativeRubyCExt.verify_certificate(
        dir, "tampered_forbidden.lean", forbidden,
        expected_theorems: expected_theorems
      )
      assert_equal "unknown", rejected_forbidden.fetch("status"),
                   rejected_forbidden.inspect
      assert_equal "forbidden_proof_token",
                   rejected_forbidden.fetch("reason")

      false_statement = source.sub(
        "rbNum2Long (RubyVal.fixnum 10) = Except.ok 10",
        "rbNum2Long (RubyVal.fixnum 10) = Except.ok 11"
      )
      refute_equal source, false_statement
      rejected_false = RailsFormal::NativeRubyCExt.verify_certificate(
        dir, "tampered_false.lean", false_statement,
        expected_theorems: expected_theorems
      )
      assert_equal "unknown", rejected_false.fetch("status"),
                   rejected_false.inspect
      refute_equal "proved", rejected_false.fetch("status")

      missing = RailsFormal::NativeRubyCExt.verify_certificate(
        dir, "missing_theorem.lean",
        source.sub("theorem #{concrete}", "def #{concrete}Renamed"),
        expected_theorems: expected_theorems
      )
      assert_equal "unknown", missing.fetch("status"), missing.inspect
      assert_equal "missing_expected_theorem", missing.fetch("reason")

      digest_rejected =
        RailsFormal::NativeRubyCExt.verify_certificate_file(
          dir, filename,
          expected_sha256: "0" * 64,
          expected_theorems: expected_theorems
        )
      assert_equal "unknown", digest_rejected.fetch("status"),
                   digest_rejected.inspect
      assert_equal "certificate_sha256_mismatch",
                   digest_rejected.fetch("reason")

      assert_equal true,
                   RailsFormal::NativeRubyCExt.certificate_intact?(dir, result)
      File.open(cert_path, "ab") { |file| file.write("\n-- tampered\n") }
      assert_equal false,
                   RailsFormal::NativeRubyCExt.certificate_intact?(dir, result)
    end
  end

  def test_tampered_c_source_contract_fails_closed
    Dir.mktmpdir("w194_bad_c_") do |dir|
      source = RailsFormal::NativeRubyCExt::C_SOURCE_EXT.gsub(
        /^\s*RB_GC_GUARD\(.*\);\s*$/, ""
      )
      refute_equal RailsFormal::NativeRubyCExt::C_SOURCE_EXT, source
      result = RailsFormal::NativeRubyCExt.analyze(
        {
          "scenario" => "native_rb_gc_guard_across_gc_start",
          "c_source" => source
        }, dir
      )
      assert_equal "unknown", result.fetch("status"), result.inspect
      assert_equal false, result.fetch("checked")
      assert_equal false, result.fetch("proved")
      assert_equal "violated", result["c_contract_status"]
      assert_includes result.dig("c_contract", "violations"),
                      "missing_rb_gc_guard"
      assert_equal false, result["rb_gc_guard_present"]
      assert_equal "proved", result.dig("certificate", "status")
      assert_always_unknown(result)
    end
  end

  def test_cli_exit_codes_and_outputs
    run_cli({ "scenario" => "native_init_and_type_checked_arith" }) do |code, report, duplicate, out, err, out_dir|
      assert_equal 0, code, out + err
      refute_nil report
      assert_equal report, duplicate
      assert_equal "checked_proved", report.fetch("status")
      assert_equal true, report.fetch("checked")
      assert_equal true, report.fetch("proved")
      assert File.file?(File.join(out_dir, "native_ruby_cext.lean"))
      assert_always_unknown(report)
    end

    run_cli({ "scenario" => "aliased_buffer_corruption_witness" }) do |code, report, _duplicate, out, err, _out_dir|
      assert_equal 1, code, out + err
      refute_nil report
      assert_equal "refuted", report.fetch("status")
      assert_equal true, report.fetch("refuted")
      assert_equal "proved", report.dig("certificate", "status")
      assert_always_unknown(report)
    end

    run_cli({
      "scenario" => "opaque_so_without_source_fail_closed",
      "has_c_source" => false
    }) do |code, report, _duplicate, out, err, _out_dir|
      assert_equal 1, code, out + err
      refute_nil report
      assert_equal "unknown", report.fetch("status")
      assert_equal true, report.fetch("fail_closed")
      assert_equal "proved", report.dig("certificate", "status")
      assert_always_unknown(report)
    end

    run_cli({ "scenario" => "unsupported_scenario" }) do |code, report, _duplicate, out, err, _out_dir|
      assert_equal 1, code, out + err
      refute_nil report
      assert_equal "unknown", report.fetch("status")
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
  end
end
