# frozen_string_literal: true

require "minitest/autorun"
require "digest"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/cruby_insns_def_30"

class CrubyInsnsDef30Test < Minitest::Test
  MODULE = RailsFormal::CrubyInsnsDef30
  REPO_ROOT = File.expand_path("..", __dir__)
  TOOL = File.expand_path("../tools/cruby_insns_def_30.rb", __dir__)
  ALWAYS_UNKNOWN_KEYS = %w[
    full_cruby_c_macro_preprocessor
    c_compiler_tcb_gcc_clang
    unmodeled_vm_c_helper_calls
  ].freeze
  CORE_THEOREMS = %w[
    thirty_define_insns_stack_delta_exact
    parsed_div_mod_and_zero_div_fault_sound
    parsed_comparisons_and_predicates_sound
    parsed_array_ops_and_stack_shuffles_sound
    parsed_branchif_and_jump_control_sound
    unmodeled_insn_or_div_zero_fails_closed
  ].freeze
  ALL_THIRTY_OPCODES = %w[
    opt_plus
    putobject
    getlocal
    branchunless
    leave
    opt_minus
    opt_mult
    opt_lt
    setlocal
    opt_send_without_block
    newarray
    invokeblock
    opt_div
    opt_mod
    opt_eq
    opt_neq
    opt_le
    opt_gt
    opt_ge
    opt_not
    opt_nil_p
    opt_aref
    opt_length
    opt_empty_p
    dup
    pop
    swap
    branchif
    jump
    putnil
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
    assert_includes source, "namespace CrubyInsnsDef30"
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
    assert_equal RubyVM::INSTRUCTION_NAMES.length, runtime["instruction_names_count"]
    live = result.fetch("live_cruby")
    assert_equal "live", live["status"]
    assert_equal "CRuby 3.4.13", live["engine"]
    assert_equal "3.4.13", live["ruby_version"]
    assert_equal true, live["cruby_3_4_13"]
    assert_equal RubyVM::INSTRUCTION_NAMES.length, live["instruction_names_count"]
  end

  def test_live_cruby_all_thirty_opcodes_and_base_lean_file_zero_warnings
    assert_equal "3.4.13", RUBY_VERSION
    assert_equal "ruby", RUBY_ENGINE
    assert_equal 30, ALL_THIRTY_OPCODES.uniq.length
    ALL_THIRTY_OPCODES.each do |opcode|
      assert_includes RubyVM::INSTRUCTION_NAMES, opcode
    end
    assert_equal(
      [3, 2, true, true, true, true, true, true, true],
      RubyVM::InstructionSequence.compile(MODULE::DIV_MOD_CMP_PRED_LIVE_SOURCE).eval
    )
    assert_equal(
      [20, 3, false, nil, 5, 2],
      RubyVM::InstructionSequence.compile(MODULE::ARRAY_STACK_CONTROL_LIVE_SOURCE).eval
    )
    assert_equal(
      [3, 2, true, true, true, true, true, true, true, true, false, nil, 5, 0, 16],
      RubyVM::InstructionSequence.compile(MODULE::ALL_THIRTY_LIVE_SOURCE).eval
    )

    assert_equal "getlocal", MODULE.base_opcode_name("trace_getlocal_WC_0")
    assert_equal "setlocal", MODULE.base_opcode_name("trace_setlocal_WC_1")
    assert_equal "putobject", MODULE.base_opcode_name("putobject_INT2FIX_1_")
    assert_equal "opt_div", MODULE.base_opcode_name("trace_opt_div")

    base = File.read(File.join(REPO_ROOT, "Rails/CrubyInsnsDef30.lean"), encoding: "UTF-8")
    assert base.ascii_only?, "Rails/CrubyInsnsDef30.lean must be pure ASCII"
    refute_match(MODULE::FORBIDDEN_CERTIFICATE_TOKENS, base)
    CORE_THEOREMS.each do |theorem|
      assert_includes base, "theorem #{theorem}"
    end

    stdout, stderr, status = Open3.capture3("lean", "Rails/CrubyInsnsDef30.lean", chdir: REPO_ROOT)
    assert_equal 0, status.exitstatus, stdout + stderr
    assert_equal "", stdout.strip, "lean emitted stdout: #{stdout}"
    assert_equal "", stderr.strip, "lean emitted stderr: #{stderr}"
  end

  def test_all_thirty_insns_def_verified_against_live_cruby_and_lean
    Dir.mktmpdir("w215_all30_") do |dir|
      result = MODULE.analyze({"scenario" => "all_thirty_insns_def_verified"}, dir)
      assert_equal "checked", result["status"], result.inspect
      assert_equal "checked", result["model_status"]
      assert_equal true, result["checked"]
      assert_equal false, result["refuted"]
      assert_equal true, result["proved"]
      assert_equal 30, result["parsed_count"]
      assert_equal ALL_THIRTY_OPCODES, result["opcodes"]
      ALL_THIRTY_OPCODES.each do |op|
        assert_equal true, result.dig("rubyvm_instruction_names_include", op), "missing #{op}"
        assert_equal "proved", result.dig("verdicts", op), "verdict mismatch for #{op}"
      end
      assert_equal true, result.dig("live_cruby", "contains_all_thirty_base_opcodes")
      assert_equal(
        [3, 2, true, true, true, true, true, true, true, true, false, nil, 5, 0, 16],
        result["live_eval"]
      )
      assert_live_cruby(result)

      assert_proved_certificate(
        result, MODULE::CONCRETE_THEOREMS.fetch("all_thirty_insns_def_verified")
      )
      assert_always_unknown(result)
    end
  end

  def test_div_mod_cmp_predicates_live_check_matches_live_cruby_and_lean
    Dir.mktmpdir("w215_divcmp_") do |dir|
      result = MODULE.analyze({"scenario" => "div_mod_cmp_predicates_live_check"}, dir)
      assert_equal "checked", result["status"], result.inspect
      assert_equal "checked", result["model_status"]
      assert_equal true, result["checked"]
      assert_equal false, result["refuted"]
      assert_equal true, result["proved"]
      assert_equal 9, result["parsed_count"]
      assert_equal %w[opt_div opt_mod opt_eq opt_neq opt_le opt_gt opt_ge opt_not opt_nil_p], result["opcodes"]
      assert_equal(
        {
          "opt_div" => -1, "opt_mod" => -1, "opt_eq" => -1, "opt_neq" => -1,
          "opt_le" => -1, "opt_gt" => -1, "opt_ge" => -1, "opt_not" => 0, "opt_nil_p" => 0
        },
        result["stack_deltas"]
      )
      assert_equal true, result["lowered_steps_match"]
      assert_equal [3], result.dig("lowered_steps", "opt_div", "stack")
      assert_equal [2], result.dig("lowered_steps", "opt_mod", "stack")
      assert_equal [true], result.dig("lowered_steps", "opt_eq", "stack")
      assert_equal [true], result.dig("lowered_steps", "opt_neq", "stack")
      assert_equal [true], result.dig("lowered_steps", "opt_le", "stack")
      assert_equal [true], result.dig("lowered_steps", "opt_gt", "stack")
      assert_equal [true], result.dig("lowered_steps", "opt_ge", "stack")
      assert_equal [true], result.dig("lowered_steps", "opt_not", "stack")
      assert_equal [true], result.dig("lowered_steps", "opt_nil_p", "stack")
      assert_equal [3, 2, true, true, true, true, true, true, true], result["live_eval"]
      assert_equal true, result.dig("live_cruby", "contains_all_parsed_base_opcodes")
      assert_live_cruby(result)

      source = assert_proved_certificate(
        result, MODULE::CONCRETE_THEOREMS.fetch("div_mod_cmp_predicates_live_check")
      )
      assert_includes source, "parsed_div_mod_and_zero_div_fault_sound"
      assert_includes source, "parsed_comparisons_and_predicates_sound"
      assert_always_unknown(result)
    end
  end

  def test_array_stack_and_control_live_check_matches_live_cruby_and_lean
    Dir.mktmpdir("w215_arrctl_") do |dir|
      result = MODULE.analyze({"scenario" => "array_stack_and_control_live_check"}, dir)
      assert_equal "checked", result["status"], result.inspect
      assert_equal "checked", result["model_status"]
      assert_equal true, result["checked"]
      assert_equal false, result["refuted"]
      assert_equal true, result["proved"]
      assert_equal 9, result["parsed_count"]
      assert_equal %w[opt_aref opt_length opt_empty_p dup pop swap branchif jump putnil], result["opcodes"]
      assert_equal(
        {
          "opt_aref" => -1, "opt_length" => 0, "opt_empty_p" => 0,
          "dup" => 1, "pop" => -1, "swap" => 0,
          "branchif" => -1, "jump" => 0, "putnil" => 1
        },
        result["stack_deltas"]
      )
      assert_equal true, result["lowered_steps_match"]
      assert_equal [20], result.dig("lowered_steps", "opt_aref", "stack")
      assert_equal [3], result.dig("lowered_steps", "opt_length", "stack")
      assert_equal [false], result.dig("lowered_steps", "opt_empty_p", "stack")
      assert_equal [5, 5], result.dig("lowered_steps", "dup", "stack")
      assert_equal [9], result.dig("lowered_steps", "pop", "stack")
      assert_equal [1, 2], result.dig("lowered_steps", "swap", "stack")
      assert_equal [nil, 1], result.dig("lowered_steps", "putnil", "stack")
      assert_equal({"kind" => "jump", "target" => 20}, result.dig("lowered_steps", "branchif_taken", "control"))
      assert_equal({"kind" => "next", "pc" => 8}, result.dig("lowered_steps", "branchif_fallthrough", "control"))
      assert_equal({"kind" => "jump", "target" => 30}, result.dig("lowered_steps", "jump", "control"))
      assert_equal [20, 3, false, nil, 5, 2], result["live_eval"]
      assert_equal true, result.dig("live_cruby", "contains_all_parsed_base_opcodes")
      assert_live_cruby(result)

      source = assert_proved_certificate(
        result, MODULE::CONCRETE_THEOREMS.fetch("array_stack_and_control_live_check")
      )
      assert_includes source, "parsed_array_ops_and_stack_shuffles_sound"
      assert_includes source, "parsed_branchif_and_jump_control_sound"
      assert_always_unknown(result)
    end
  end

  def test_zero_division_or_underflow_counterexample_refuted_with_proved_certificate
    Dir.mktmpdir("w215_refuted_") do |dir|
      result = MODULE.analyze({"scenario" => "zero_division_or_underflow_counterexample"}, dir)
      assert_equal "refuted", result["status"], result.inspect
      assert_equal "refuted", result["model_status"]
      assert_equal false, result["checked"]
      assert_equal true, result["refuted"]
      assert_equal true, result["proved"]
      assert_equal "refuted", result["bad_arity_verdict"]
      assert_equal true, result["never_proved"]
      assert_equal "ZeroDivisionError", result.dig("live_zero_division", "class")
      assert_equal true, result.dig("live_cruby", "raised_zero_division_error")
      assert_equal "fault", result.dig("fault_checks", "opt_div_by_zero", "status")
      assert_equal "zero_division", result.dig("fault_checks", "opt_div_by_zero", "reason")
      assert_equal "fault", result.dig("fault_checks", "opt_mod_by_zero", "status")
      assert_equal "zero_division", result.dig("fault_checks", "opt_mod_by_zero", "reason")
      assert_equal "fault", result.dig("fault_checks", "swap_underflow", "status")
      assert_equal "stack_underflow", result.dig("fault_checks", "swap_underflow", "reason")
      assert_live_cruby(result)

      assert_proved_certificate(
        result, MODULE::CONCRETE_THEOREMS.fetch("zero_division_or_underflow_counterexample")
      )
      assert_always_unknown(result)
    end
  end

  def test_unmodeled_c_macro_or_opcode_fails_closed_unknown_with_proved_certificate
    Dir.mktmpdir("w215_unmodeled_") do |dir|
      result = MODULE.analyze({"scenario" => "unmodeled_c_macro_or_opcode_fail_closed"}, dir)
      assert_equal "unknown", result["status"], result.inspect
      assert_equal "unknown", result["model_status"]
      assert_equal false, result["checked"]
      assert_equal false, result["refuted"]
      assert_equal false, result["proved"]
      assert_equal true, result["fail_closed"]
      assert_equal "unknown", result["verdict"]
      assert_equal true, result["never_proved"]
      %w[rb_vm_check_ints vm_exec_core].each do |helper|
        assert_includes result["unmodeled_c_helpers"], helper
      end
      assert_equal %w[unknown unknown unknown], result["verdicts"]
      assert_live_cruby(result)

      assert_proved_certificate(
        result, MODULE::CONCRETE_THEOREMS.fetch("unmodeled_c_macro_or_opcode_fail_closed")
      )
      assert_always_unknown(result)
    end
  end

  def test_tampered_lean_certificate_is_rejected
    Dir.mktmpdir("w215_tamper_") do |dir|
      result = MODULE.analyze({"scenario" => "div_mod_cmp_predicates_live_check"}, dir)
      concrete = MODULE::CONCRETE_THEOREMS.fetch("div_mod_cmp_predicates_live_check")
      filename = result.dig("certificate", "file")
      original = File.read(File.join(dir, filename), encoding: "UTF-8")
      assert_includes original, "delta_div : stackDelta optDivInsn 0 = -1"

      baseline = MODULE.verify_certificate(dir, "baseline_copy.lean", original, theorem: concrete)
      assert_equal "proved", baseline.fetch("status"), baseline.inspect
      assert_nil baseline["diagnostic"]

      changed_statement = original.sub(
        "delta_div : stackDelta optDivInsn 0 = -1",
        "delta_div : stackDelta optDivInsn 0 = 0"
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
    Dir.mktmpdir("w215_cli_") do |root|
      run_cli = lambda do |spec_content, args: nil|
        spec_path = File.join(root, "scenario_#{rand(1_000_000)}.json")
        out_dir = File.join(root, "out_#{rand(1_000_000)}")
        File.binwrite(spec_path, spec_content) if spec_content
        command_args = args || [spec_path, out_dir]
        stdout, stderr, status = Open3.capture3(RbConfig.ruby, TOOL, *command_args)
        [status.exitstatus, stdout, stderr, out_dir]
      end

      code, stdout, stderr, out = run_cli.call(JSON.generate({"scenario" => "all_thirty_insns_def_verified"}))
      assert_equal 0, code, "stdout=#{stdout}\nstderr=#{stderr}"
      summary = JSON.parse(stdout)
      assert_equal "all_thirty_insns_def_verified", summary["scenario"]
      assert_equal "checked", summary["status"]
      assert_equal "proved", summary["certificate"]
      ALWAYS_UNKNOWN_KEYS.each { |key| assert_equal "unknown", summary[key] }
      report = JSON.parse(File.read(File.join(out, "report.json"), encoding: "UTF-8"))
      assert_equal "checked", report["status"]
      assert_equal "proved", report.dig("certificate", "status")
      assert_equal report, JSON.parse(File.read(File.join(out, "result.json"), encoding: "UTF-8"))
      assert_equal report, JSON.parse(File.read(File.join(out, "cruby_insns_def_30_result.json"), encoding: "UTF-8"))
      assert_always_unknown(report)

      code_refuted, stdout_refuted, stderr_refuted, =
        run_cli.call(JSON.generate({"scenario" => "zero_division_or_underflow_counterexample"}))
      assert_equal 1, code_refuted, "stdout=#{stdout_refuted}\nstderr=#{stderr_refuted}"
      refuted_summary = JSON.parse(stdout_refuted)
      assert_equal "refuted", refuted_summary["status"]
      assert_equal "proved", refuted_summary["certificate"]

      code_unknown, stdout_unknown, stderr_unknown, =
        run_cli.call(JSON.generate({"scenario" => "unmodeled_c_macro_or_opcode_fail_closed"}))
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
