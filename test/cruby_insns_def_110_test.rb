# frozen_string_literal: true

require "minitest/autorun"
require "digest"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/cruby_insns_def_110"

class CrubyInsnsDef110Test < Minitest::Test
  MODULE = RailsFormal::CrubyInsnsDef110
  REPO_ROOT = File.expand_path("..", __dir__)
  TOOL = File.expand_path("../tools/cruby_insns_def_110.rb", __dir__)
  ALWAYS_UNKNOWN_KEYS = %w[
    full_cruby_c_macro_preprocessor
    c_compiler_tcb_gcc_clang
    unmodeled_vm_c_helper_calls
  ].freeze
  CORE_THEOREMS = %w[
    all_110_base_insns_distinct_and_complete
    all_110_define_insns_stack_delta_exact
    parsed_wc_locals_and_int2fix_specializations_sound
    parsed_constants_globals_specials_defined_sound
    parsed_splat_expand_pattern_string_sound
    parsed_opt_with_case_dispatch_once_sound
    parsed_define_send_super_throw_builtin_sound
    unmodeled_c_macro_or_open_world_c_builtin_fails_closed
  ].freeze

  def assert_always_unknown(document)
    ALWAYS_UNKNOWN_KEYS.each do |key|
      assert_equal "unknown", document.fetch(key), "missing top-level #{key}: #{document.inspect}"
      assert_equal "unknown", document.dig("unknowns", key), "missing nested #{key}: #{document.inspect}"
    end
  end

  def assert_proved_certificate(result, concrete_theorem)
    certificate = result.fetch("certificate")
    assert_equal "proved", certificate.fetch("status"), result.inspect
    assert_equal concrete_theorem, certificate["theorem"]
    assert_equal concrete_theorem, certificate["concrete_theorem"]
    assert_nil certificate["diagnostic"]
    filename = certificate.fetch("file")
    output_dir = result.fetch("output_dir")
    path = File.join(output_dir, filename)
    assert File.file?(path), "missing certificate file #{path}"
    source = File.read(path, encoding: "UTF-8")
    assert_equal Digest::SHA256.hexdigest(File.binread(path)), certificate["sha256"]
    assert source.ascii_only?, "certificate #{filename} must be pure ASCII"
    assert_includes source, "namespace CrubyInsnsDef110"
    assert_includes source, "theorem #{concrete_theorem}"
    CORE_THEOREMS.each do |theorem|
      assert_includes source, "theorem #{theorem}"
    end
    refute_match(MODULE::FORBIDDEN_CERTIFICATE_TOKENS, source)
    assert_equal true, MODULE.certificate_intact?(output_dir, result)
    source
  end

  def assert_live_cruby(result)
    runtime = result.fetch("runtime")
    assert_equal "ruby", runtime["ruby_engine"]
    assert_equal "3.4.13", runtime["ruby_version"]
    assert_equal true, runtime["cruby_3_4_13"]
    assert_equal true, runtime["instruction_sequence_available"]
    assert_equal true, runtime["instruction_names_available"]
    assert_equal 220, runtime["instruction_names_count"]
    assert_equal 110, runtime["base_instruction_names_count"]
    assert_equal 110, runtime["trace_instruction_names_count"]
    live = result.fetch("live_cruby")
    assert_equal "live", live["status"]
    assert_equal "CRuby 3.4.13", live["engine"]
    assert_equal "3.4.13", live["ruby_version"]
    assert_equal true, live["cruby_3_4_13"]
    assert_equal 220, live["instruction_names_count"]
  end

  def test_live_cruby_exact_110_base_and_220_total_and_base_lean_zero_warnings
    assert_equal "3.4.13", RUBY_VERSION
    assert_equal "ruby", RUBY_ENGINE
    base_names = RubyVM::INSTRUCTION_NAMES.reject { |n| n.start_with?("trace_") }
    trace_names = RubyVM::INSTRUCTION_NAMES.select { |n| n.start_with?("trace_") }
    assert_equal 110, base_names.length
    assert_equal 110, trace_names.length
    assert_equal 220, RubyVM::INSTRUCTION_NAMES.length
    assert_equal base_names.map { |n| "trace_#{n}" }, trace_names
    assert_equal 110, MODULE::ALL_110_BASE_OPCODES.uniq.length
    assert_equal [], base_names - MODULE::ALL_110_BASE_OPCODES
    assert_equal [], MODULE::ALL_110_BASE_OPCODES - base_names
    assert_equal base_names.sort, MODULE::ALL_110_BASE_OPCODES.sort
    assert_equal 110, MODULE::AUTHENTIC_INSNS_DEFS.length

    base = File.read(File.join(REPO_ROOT, "Rails/CrubyInsnsDef110.lean"), encoding: "UTF-8")
    assert base.ascii_only?, "Rails/CrubyInsnsDef110.lean must be pure ASCII"
    refute_match(MODULE::FORBIDDEN_CERTIFICATE_TOKENS, base)
    CORE_THEOREMS.each do |theorem|
      assert_includes base, "theorem #{theorem}"
    end

    stdout, stderr, status = Open3.capture3("lean", "Rails/CrubyInsnsDef110.lean", chdir: REPO_ROOT)
    assert_equal 0, status.exitstatus, stdout + stderr
    assert_equal "", stdout.strip, "lean emitted stdout: #{stdout}"
    assert_equal "", stderr.strip, "lean emitted stderr: #{stderr}"
  end

  def test_all_110_base_and_220_total_insns_def_verified
    Dir.mktmpdir("w223_all110_") do |dir|
      result = MODULE.analyze({"scenario" => "all_110_base_and_220_total_insns_def_verified"}, dir)
      assert_equal "checked", result["status"], result.inspect
      assert_equal "checked", result["model_status"]
      assert_equal true, result["checked"]
      assert_equal false, result["refuted"]
      assert_equal true, result["proved"]
      assert_equal 110, result["parsed_count"]
      assert_equal 220, result["total_with_trace_count"]
      assert_equal 100.0, result["coverage_pct"]
      assert_equal true, result["exact_base_set_match"]
      assert_equal true, result["exact_trace_bijection"]
      assert_equal [], result["missing_base_opcodes"]
      assert_equal [], result["extra_base_opcodes"]
      assert_equal 110, result.dig("base_opcode_coverage", "modeled")
      assert_equal 110, result.dig("base_opcode_coverage", "total_base")
      assert_equal 110, result.dig("base_opcode_coverage", "total_trace")
      assert_equal 220, result.dig("base_opcode_coverage", "total_all")
      assert_equal 100.0, result.dig("base_opcode_coverage", "percent")
      MODULE::ALL_110_BASE_OPCODES.each do |op|
        assert_equal "proved", result.dig("verdicts", op), "verdict mismatch for #{op}"
      end
      assert_live_cruby(result)
      assert_proved_certificate(
        result, MODULE::CONCRETE_THEOREMS.fetch("all_110_base_and_220_total_insns_def_verified")
      )
      assert_always_unknown(result)
    end
  end

  def test_specialized_locals_constants_globals_live_check
    Dir.mktmpdir("w223_spec_") do |dir|
      result = MODULE.analyze({"scenario" => "specialized_locals_constants_globals_live_check"}, dir)
      assert_equal "checked", result["status"], result.inspect
      assert_equal true, result["checked"]
      assert_equal true, result["proved"]
      assert_equal 19, result["parsed_count"]
      assert_equal true, result["lowered_steps_match"]
      assert_equal [0, 1, 11, 99, 42, 42, "instance-variable", "constant", "ruby", [1, 2], 123],
                   result["live_eval"]
      assert_equal true, result.dig("live_cruby", "contains_all_parsed_opcodes")
      assert_live_cruby(result)
      source = assert_proved_certificate(
        result, MODULE::CONCRETE_THEOREMS.fetch("specialized_locals_constants_globals_live_check")
      )
      assert_includes source, "parsed_wc_locals_and_int2fix_specializations_sound"
      assert_includes source, "parsed_constants_globals_specials_defined_sound"
      assert_always_unknown(result)
    end
  end

  def test_splat_expand_pattern_dispatch_live_check
    Dir.mktmpdir("w223_splat_") do |dir|
      result = MODULE.analyze({"scenario" => "splat_expand_pattern_dispatch_live_check"}, dir)
      assert_equal "checked", result["status"], result.inspect
      assert_equal true, result["checked"]
      assert_equal true, result["proved"]
      assert_equal 31, result["parsed_count"]
      assert_equal true, result["lowered_steps_match"]
      assert_equal true, result.dig("live_cruby", "builtin_delegate_observed")
      assert_equal true, result.dig("live_cruby", "contains_all_expected_live_opcodes")
      assert_equal(
        ["chilled_2", "frozen_u", [1, 2, [3, 4]], [1, 2, 3, 4], [5, 6], [1, {k: 7}], 20, 2,
         true, 4, :two, 55, "abc1", 16, :sub_tag, [3, 6], 77],
        result["live_eval"]
      )
      assert_live_cruby(result)
      source = assert_proved_certificate(
        result, MODULE::CONCRETE_THEOREMS.fetch("splat_expand_pattern_dispatch_live_check")
      )
      assert_includes source, "parsed_splat_expand_pattern_string_sound"
      assert_includes source, "parsed_opt_with_case_dispatch_once_sound"
      assert_includes source, "parsed_define_send_super_throw_builtin_sound"
      assert_always_unknown(result)
    end
  end

  def test_variadic_or_throw_underflow_counterexample_refuted
    Dir.mktmpdir("w223_refuted_") do |dir|
      result = MODULE.analyze({"scenario" => "variadic_or_throw_underflow_counterexample"}, dir)
      assert_equal "refuted", result["status"], result.inspect
      assert_equal "refuted", result["model_status"]
      assert_equal false, result["checked"]
      assert_equal true, result["refuted"]
      assert_equal true, result["proved"]
      assert_equal "refuted", result.dig("bad_arity_verdicts", "bad_pushtoarray")
      assert_equal "refuted", result.dig("bad_arity_verdicts", "bad_expandarray")
      assert_equal true, result["never_proved"]
      assert_equal "FrozenError", result.dig("live_frozen_error", "class")
      assert_equal true, result.dig("live_cruby", "raised_frozen_error")
      assert_equal "stack_underflow", result.dig("fault_checks", "throw_underflow", "reason")
      assert_equal "stack_underflow", result.dig("fault_checks", "pushtoarray_underflow", "reason")
      assert_equal "stack_underflow", result.dig("fault_checks", "send_underflow", "reason")
      assert_equal "stack_underflow", result.dig("fault_checks", "invokebuiltin_underflow", "reason")
      assert_live_cruby(result)
      assert_proved_certificate(
        result, MODULE::CONCRETE_THEOREMS.fetch("variadic_or_throw_underflow_counterexample")
      )
      assert_always_unknown(result)
    end
  end

  def test_unmodeled_c_macro_or_opaque_builtin_fail_closed
    Dir.mktmpdir("w223_unknown_") do |dir|
      result = MODULE.analyze({"scenario" => "unmodeled_c_macro_or_opaque_builtin_fail_closed"}, dir)
      assert_equal "unknown", result["status"], result.inspect
      assert_equal "unknown", result["model_status"]
      assert_equal false, result["checked"]
      assert_equal false, result["refuted"]
      assert_equal false, result["proved"]
      assert_equal true, result["fail_closed"]
      assert_equal "unknown", result["verdict"]
      assert_equal true, result["never_proved"]
      %w[RB_VM_LOCK_ENTER rb_vm_check_ints vm_exec_core].each do |helper|
        assert_includes result["unmodeled_c_helpers"], helper
      end
      assert_equal %w[unknown unknown unknown unknown], result["verdicts"]
      %w[invokebuiltin opt_invokebuiltin_delegate opt_invokebuiltin_delegate_leave].each do |op|
        assert_equal "unknown", result.dig("opaque_builtin_steps", op, "status")
      end
      assert_live_cruby(result)
      assert_proved_certificate(
        result, MODULE::CONCRETE_THEOREMS.fetch("unmodeled_c_macro_or_opaque_builtin_fail_closed")
      )
      assert_always_unknown(result)
    end
  end

  def test_tampered_lean_certificate_is_rejected
    Dir.mktmpdir("w223_tamper_") do |dir|
      result = MODULE.analyze({"scenario" => "all_110_base_and_220_total_insns_def_verified"}, dir)
      concrete = MODULE::CONCRETE_THEOREMS.fetch("all_110_base_and_220_total_insns_def_verified")
      filename = result.dig("certificate", "file")
      original = File.read(File.join(dir, filename), encoding: "UTF-8")
      assert_includes original, "base_count : all110BaseNames.length = 110"

      changed_statement = original.sub(
        "base_count : all110BaseNames.length = 110",
        "base_count : all110BaseNames.length = 109"
      )
      refute_equal original, changed_statement
      rejected = MODULE.verify_certificate(dir, "tampered_false.lean", changed_statement, theorem: concrete)
      assert_equal "unknown", rejected.fetch("status"), rejected.inspect
      refute_equal "proved", rejected["status"]

      with_sorry = original + "\ntheorem tampered_sorry : False := by sorry\n"
      rejected_sorry = MODULE.verify_certificate(dir, "tampered_sorry.lean", with_sorry, theorem: concrete)
      assert_equal "unknown", rejected_sorry.fetch("status"), rejected_sorry.inspect
      assert_equal "forbidden_lean_token", rejected_sorry.fetch("reason")

      missing = original.sub("theorem #{concrete}", "theorem renamed_#{concrete}")
      missing_result = MODULE.verify_certificate(dir, "missing_theorem.lean", missing, theorem: concrete)
      assert_equal "unknown", missing_result.fetch("status"), missing_result.inspect
      assert_equal "missing_expected_theorem", missing_result.fetch("reason")

      digest_result = MODULE.verify_certificate(
        dir, filename, nil, expected_sha256: "0" * 64, theorem: concrete
      )
      assert_equal "unknown", digest_result.fetch("status"), digest_result.inspect
      assert_equal "certificate_digest_mismatch", digest_result.fetch("reason")

      absent_result = MODULE.verify_certificate(dir, "absent_certificate.lean", nil, theorem: concrete)
      assert_equal "unknown", absent_result.fetch("status"), absent_result.inspect
      assert_equal "certificate_missing", absent_result.fetch("reason")

      File.binwrite(File.join(dir, filename), changed_statement)
      assert_equal false, MODULE.certificate_intact?(dir, result)
    end
  end

  def test_cli_exit_codes_and_output_reports
    Dir.mktmpdir("w223_cli_") do |root|
      run_cli = lambda do |spec_content, args: nil|
        spec_path = File.join(root, "scenario_#{rand(1_000_000)}.json")
        out_dir = File.join(root, "out_#{rand(1_000_000)}")
        File.binwrite(spec_path, spec_content) if spec_content
        command_args = args || [spec_path, out_dir]
        stdout, stderr, status = Open3.capture3(RbConfig.ruby, TOOL, *command_args)
        [status.exitstatus, stdout, stderr, out_dir]
      end

      code, stdout, stderr, out = run_cli.call(
        JSON.generate({"scenario" => "all_110_base_and_220_total_insns_def_verified"})
      )
      assert_equal 0, code, "stdout=#{stdout}\nstderr=#{stderr}"
      summary = JSON.parse(stdout)
      assert_equal "all_110_base_and_220_total_insns_def_verified", summary["scenario"]
      assert_equal "checked", summary["status"]
      assert_equal "proved", summary["certificate"]
      ALWAYS_UNKNOWN_KEYS.each { |key| assert_equal "unknown", summary[key] }
      report = JSON.parse(File.read(File.join(out, "report.json"), encoding: "UTF-8"))
      assert_equal "checked", report["status"]
      assert_equal "proved", report.dig("certificate", "status")
      assert_equal report, JSON.parse(File.read(File.join(out, "result.json"), encoding: "UTF-8"))
      assert_equal report, JSON.parse(File.read(File.join(out, "cruby_insns_def_110_result.json"), encoding: "UTF-8"))
      assert_always_unknown(report)

      code_refuted, stdout_refuted, stderr_refuted, =
        run_cli.call(JSON.generate({"scenario" => "variadic_or_throw_underflow_counterexample"}))
      assert_equal 1, code_refuted, "stdout=#{stdout_refuted}\nstderr=#{stderr_refuted}"
      refuted_summary = JSON.parse(stdout_refuted)
      assert_equal "refuted", refuted_summary["status"]
      assert_equal "proved", refuted_summary["certificate"]

      code_unknown, stdout_unknown, stderr_unknown, =
        run_cli.call(JSON.generate({"scenario" => "unmodeled_c_macro_or_opaque_builtin_fail_closed"}))
      assert_equal 1, code_unknown, "stdout=#{stdout_unknown}\nstderr=#{stderr_unknown}"
      unknown_summary = JSON.parse(stdout_unknown)
      assert_equal "unknown", unknown_summary["status"]
      assert_equal "proved", unknown_summary["certificate"]

      code_bad_args, = run_cli.call(nil, args: [])
      assert_equal 2, code_bad_args
      code_one_arg, = run_cli.call(nil, args: [File.join(root, "only_one.json")])
      assert_equal 2, code_one_arg
      code_missing, = run_cli.call(nil, args: [File.join(root, "missing.json"), File.join(root, "out_missing")])
      assert_equal 2, code_missing
      code_bad_json, = run_cli.call("{not json")
      assert_equal 2, code_bad_json
      code_bad_shape, = run_cli.call("123")
      assert_equal 2, code_bad_shape
    end
  end
end
