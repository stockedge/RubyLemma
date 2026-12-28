# frozen_string_literal: true

require "minitest/autorun"
require "digest"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/cruby_insns_def_60"

class CrubyInsnsDef60Test < Minitest::Test
  MODULE = RailsFormal::CrubyInsnsDef60
  REPO_ROOT = File.expand_path("..", __dir__)
  TOOL = File.expand_path("../tools/cruby_insns_def_60.rb", __dir__)
  ALWAYS_UNKNOWN_KEYS = %w[
    full_cruby_c_macro_preprocessor
    c_compiler_tcb_gcc_clang
    unmodeled_vm_c_helper_calls
  ].freeze
  CORE_THEOREMS = %w[
    sixty_define_insns_stack_delta_exact
    parsed_bitwise_and_succ_sound
    parsed_string_hash_range_ops_sound
    parsed_stack_dupn_setn_topn_adjuststack_sound
    parsed_ivar_cvar_and_aset_ltlt_sound
    unmodeled_insn_or_bad_variadic_fails_closed
  ].freeze
  ALL_SIXTY_OPCODES = %w[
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
    nop
    putself
    putstring
    duparray
    duphash
    newhash
    newrange
    concatstrings
    toregexp
    intern
    opt_and
    opt_or
    opt_size
    opt_succ
    opt_aset
    opt_ltlt
    opt_str_freeze
    opt_ary_freeze
    opt_hash_freeze
    opt_reverse
    dupn
    setn
    topn
    adjuststack
    branchnil
    getinstancevariable
    setinstancevariable
    getclassvariable
    setclassvariable
    checkkeyword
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
    assert_includes source, "namespace CrubyInsnsDef60"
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

  def test_live_cruby_all_sixty_opcodes_and_base_lean_file_zero_warnings
    assert_equal "3.4.13", RUBY_VERSION
    assert_equal "ruby", RUBY_ENGINE
    assert_equal 60, ALL_SIXTY_OPCODES.uniq.length
    base_names = RubyVM::INSTRUCTION_NAMES.reject { |n| n.start_with?("trace_") }
    assert_equal 110, base_names.length
    ALL_SIXTY_OPCODES.each do |opcode|
      assert_includes RubyVM::INSTRUCTION_NAMES, opcode
      assert_includes base_names, opcode
    end
    assert_equal 54.5, ((ALL_SIXTY_OPCODES.length * 100.0) / base_names.length).round(1)

    assert_equal(
      [8, 14, 13, "hi_10", :k_10, {a: 10, b: 12}, [1, 10, false],
       "frozen", [1, 2], {x: 1}, [1, 2, 3], {p: 1, q: 2}, "hi", 3],
      RubyVM::InstructionSequence.compile(MODULE::BITWISE_STRING_HASH_RANGE_LIVE_SOURCE).eval
    )
    assert_equal(
      [11, true, 7, [4, 2, 9], [4, 5, 6], 5, nil, 40, 1],
      RubyVM::InstructionSequence.compile(MODULE::IVAR_STACK_SHUFFLE_BRANCHNIL_LIVE_SOURCE).eval
    )
    assert_equal(
      [3, 2, true, true, true, true, true, true, true, true, false, nil, 5, 0, 16,
       8, 14, 13, "hi_5", :k_5, 5, 5, "frozen", [1, 2], {x: 1}, 3, 1, "hi", 3,
       [5, 3, 2], [9, 2, 8], 5, nil, 30, 1, 7, 11],
      RubyVM::InstructionSequence.compile(MODULE::ALL_SIXTY_LIVE_SOURCE).eval
    )

    assert_equal "getlocal", MODULE.base_opcode_name("trace_getlocal_WC_0")
    assert_equal "setlocal", MODULE.base_opcode_name("trace_setlocal_WC_1")
    assert_equal "putobject", MODULE.base_opcode_name("putobject_INT2FIX_1_")
    assert_equal "opt_and", MODULE.base_opcode_name("trace_opt_and")
    assert_equal "branchnil", MODULE.base_opcode_name("trace_branchnil")

    base = File.read(File.join(REPO_ROOT, "Rails/CrubyInsnsDef60.lean"), encoding: "UTF-8")
    assert base.ascii_only?, "Rails/CrubyInsnsDef60.lean must be pure ASCII"
    refute_match(MODULE::FORBIDDEN_CERTIFICATE_TOKENS, base)
    CORE_THEOREMS.each do |theorem|
      assert_includes base, "theorem #{theorem}"
    end

    stdout, stderr, status = Open3.capture3("lean", "Rails/CrubyInsnsDef60.lean", chdir: REPO_ROOT)
    assert_equal 0, status.exitstatus, stdout + stderr
    assert_equal "", stdout.strip, "lean emitted stdout: #{stdout}"
    assert_equal "", stderr.strip, "lean emitted stderr: #{stderr}"
  end

  def test_all_sixty_insns_def_verified_against_live_cruby_and_lean
    Dir.mktmpdir("w219_all60_") do |dir|
      result = MODULE.analyze({"scenario" => "all_sixty_insns_def_verified"}, dir)
      assert_equal "checked", result["status"], result.inspect
      assert_equal "checked", result["model_status"]
      assert_equal true, result["checked"]
      assert_equal false, result["refuted"]
      assert_equal true, result["proved"]
      assert_equal 60, result["parsed_count"]
      assert_equal ALL_SIXTY_OPCODES, result["opcodes"]
      assert_equal 60, result.dig("base_opcode_coverage", "modeled")
      assert_equal 110, result.dig("base_opcode_coverage", "total_base")
      assert_equal 54.5, result.dig("base_opcode_coverage", "percent")
      ALL_SIXTY_OPCODES.each do |op|
        assert_equal true, result.dig("rubyvm_instruction_names_include", op), "missing #{op}"
        assert_equal "proved", result.dig("verdicts", op), "verdict mismatch for #{op}"
      end
      assert_equal true, result.dig("live_cruby", "contains_all_sixty_base_opcodes")
      assert_equal(
        [3, 2, true, true, true, true, true, true, true, true, false, nil, 5, 0, 16,
         8, 14, 13, "hi_5", :k_5, 5, 5, "frozen", [1, 2], {x: 1}, 3, 1, "hi", 3,
         [5, 3, 2], [9, 2, 8], 5, nil, 30, 1, 7, 11],
        result["live_eval"]
      )
      assert_live_cruby(result)

      assert_proved_certificate(
        result, MODULE::CONCRETE_THEOREMS.fetch("all_sixty_insns_def_verified")
      )
      assert_always_unknown(result)
    end
  end

  def test_bitwise_string_hash_range_live_check_matches_live_cruby_and_lean
    Dir.mktmpdir("w219_bitstr_") do |dir|
      result = MODULE.analyze({"scenario" => "bitwise_string_hash_range_live_check"}, dir)
      assert_equal "checked", result["status"], result.inspect
      assert_equal "checked", result["model_status"]
      assert_equal true, result["checked"]
      assert_equal false, result["refuted"]
      assert_equal true, result["proved"]
      assert_equal 15, result["parsed_count"]
      assert_equal MODULE::BITWISE_STRING_HASH_RANGE_OPCODES, result["opcodes"]
      assert_equal true, result["lowered_steps_match"]
      assert_equal [8], result.dig("lowered_steps", "opt_and", "stack")
      assert_equal [14], result.dig("lowered_steps", "opt_or", "stack")
      assert_equal [13], result.dig("lowered_steps", "opt_succ", "stack")
      assert_equal [3], result.dig("lowered_steps", "opt_size", "stack")
      assert_equal ["hi"], result.dig("lowered_steps", "putstring", "stack")
      assert_equal ["hi_10"], result.dig("lowered_steps", "concatstrings", "stack")
      assert_equal [{a: 10, b: 12}], result.dig("lowered_steps", "newhash", "stack")
      assert_equal [{"lo" => 1, "hi" => 10, "exclusive" => false}], result.dig("lowered_steps", "newrange", "stack")
      assert_equal [:k_10], result.dig("lowered_steps", "intern", "stack")
      assert_equal [{"regexp_source" => "hi"}], result.dig("lowered_steps", "toregexp", "stack")
      assert_equal ["frozen"], result.dig("lowered_steps", "opt_str_freeze", "stack")
      assert_equal [[1, 2]], result.dig("lowered_steps", "opt_ary_freeze", "stack")
      assert_equal [{x: 1}], result.dig("lowered_steps", "opt_hash_freeze", "stack")
      assert_equal true, result.dig("live_cruby", "contains_all_parsed_base_opcodes")
      assert_live_cruby(result)

      source = assert_proved_certificate(
        result, MODULE::CONCRETE_THEOREMS.fetch("bitwise_string_hash_range_live_check")
      )
      assert_includes source, "parsed_bitwise_and_succ_sound"
      assert_includes source, "parsed_string_hash_range_ops_sound"
      assert_always_unknown(result)
    end
  end

  def test_ivar_stack_shuffle_branchnil_live_check_matches_live_cruby_and_lean
    Dir.mktmpdir("w219_ivarstk_") do |dir|
      result = MODULE.analyze({"scenario" => "ivar_stack_shuffle_branchnil_live_check"}, dir)
      assert_equal "checked", result["status"], result.inspect
      assert_equal "checked", result["model_status"]
      assert_equal true, result["checked"]
      assert_equal false, result["refuted"]
      assert_equal true, result["proved"]
      assert_equal 15, result["parsed_count"]
      assert_equal MODULE::IVAR_STACK_SHUFFLE_BRANCHNIL_OPCODES, result["opcodes"]
      assert_equal true, result["lowered_steps_match"]
      assert_equal [1, 2, 1, 2, 3], result.dig("lowered_steps", "dupn", "stack")
      assert_equal [9, 2, 9], result.dig("lowered_steps", "setn", "stack")
      assert_equal [2, 1, 2, 3], result.dig("lowered_steps", "topn", "stack")
      assert_equal [3], result.dig("lowered_steps", "adjuststack", "stack")
      assert_equal [42], result.dig("lowered_steps", "nop", "stack")
      assert_equal [:item], result.dig("lowered_steps", "putself", "stack")
      assert_equal({"kind" => "jump", "target" => 20}, result.dig("lowered_steps", "branchnil_taken", "control"))
      assert_equal({"kind" => "next", "pc" => 6}, result.dig("lowered_steps", "branchnil_fallthrough", "control"))
      assert_equal({"@iv" => 7}, result.dig("lowered_steps", "setinstancevariable", "ivars"))
      assert_equal [7], result.dig("lowered_steps", "getinstancevariable", "stack")
      assert_equal({"@@cv" => 11}, result.dig("lowered_steps", "setclassvariable", "cvars"))
      assert_equal [11], result.dig("lowered_steps", "getclassvariable", "stack")
      assert_equal [4], result.dig("lowered_steps", "opt_aset", "stack")
      assert_equal [[4, 2, 9]], result.dig("lowered_steps", "opt_ltlt", "stack")
      assert_equal [4, 5, 6], result.dig("lowered_steps", "opt_reverse", "stack")
      assert_equal [true], result.dig("lowered_steps", "checkkeyword", "stack")
      assert_equal [11, true, 7, [4, 2, 9], [4, 5, 6], 5, nil, 40, 1], result["live_eval"]
      assert_equal true, result.dig("live_cruby", "contains_all_parsed_base_opcodes")
      assert_live_cruby(result)

      source = assert_proved_certificate(
        result, MODULE::CONCRETE_THEOREMS.fetch("ivar_stack_shuffle_branchnil_live_check")
      )
      assert_includes source, "parsed_stack_dupn_setn_topn_adjuststack_sound"
      assert_includes source, "parsed_ivar_cvar_and_aset_ltlt_sound"
      assert_always_unknown(result)
    end
  end

  def test_variadic_underflow_counterexample_refuted_with_proved_certificate
    Dir.mktmpdir("w219_refuted_") do |dir|
      result = MODULE.analyze({"scenario" => "variadic_underflow_counterexample"}, dir)
      assert_equal "refuted", result["status"], result.inspect
      assert_equal "refuted", result["model_status"]
      assert_equal false, result["checked"]
      assert_equal true, result["refuted"]
      assert_equal true, result["proved"]
      assert_equal "refuted", result.dig("bad_variadic_verdicts", "bad_newhash")
      assert_equal "refuted", result.dig("bad_variadic_verdicts", "bad_adjuststack")
      assert_equal true, result["never_proved"]
      assert_equal "FrozenError", result.dig("live_frozen_error", "class")
      assert_equal true, result.dig("live_cruby", "raised_frozen_error")
      assert_equal "stack_underflow", result.dig("fault_checks", "dupn_underflow", "reason")
      assert_equal "stack_underflow", result.dig("fault_checks", "adjuststack_underflow", "reason")
      assert_equal "stack_underflow", result.dig("fault_checks", "concatstrings_underflow", "reason")
      assert_equal "odd_hash_arity", result.dig("fault_checks", "newhash_odd_arity", "reason")
      assert_live_cruby(result)

      assert_proved_certificate(
        result, MODULE::CONCRETE_THEOREMS.fetch("variadic_underflow_counterexample")
      )
      assert_always_unknown(result)
    end
  end

  def test_unmodeled_c_helper_fails_closed_unknown_with_proved_certificate
    Dir.mktmpdir("w219_unmodeled_") do |dir|
      result = MODULE.analyze({"scenario" => "unmodeled_c_helper_fail_closed"}, dir)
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
        result, MODULE::CONCRETE_THEOREMS.fetch("unmodeled_c_helper_fail_closed")
      )
      assert_always_unknown(result)
    end
  end

  def test_tampered_lean_certificate_is_rejected
    Dir.mktmpdir("w219_tamper_") do |dir|
      result = MODULE.analyze({"scenario" => "bitwise_string_hash_range_live_check"}, dir)
      concrete = MODULE::CONCRETE_THEOREMS.fetch("bitwise_string_hash_range_live_check")
      filename = result.dig("certificate", "file")
      original = File.read(File.join(dir, filename), encoding: "UTF-8")
      assert_includes original, "delta_and : stackDelta optAndInsn 0 = -1"

      baseline = MODULE.verify_certificate(dir, "baseline_copy.lean", original, theorem: concrete)
      assert_equal "proved", baseline.fetch("status"), baseline.inspect
      assert_nil baseline["diagnostic"]

      changed_statement = original.sub(
        "delta_and : stackDelta optAndInsn 0 = -1",
        "delta_and : stackDelta optAndInsn 0 = 0"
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
    Dir.mktmpdir("w219_cli_") do |root|
      run_cli = lambda do |spec_content, args: nil|
        spec_path = File.join(root, "scenario_#{rand(1_000_000)}.json")
        out_dir = File.join(root, "out_#{rand(1_000_000)}")
        File.binwrite(spec_path, spec_content) if spec_content
        command_args = args || [spec_path, out_dir]
        stdout, stderr, status = Open3.capture3(RbConfig.ruby, TOOL, *command_args)
        [status.exitstatus, stdout, stderr, out_dir]
      end

      code, stdout, stderr, out = run_cli.call(JSON.generate({"scenario" => "all_sixty_insns_def_verified"}))
      assert_equal 0, code, "stdout=#{stdout}\nstderr=#{stderr}"
      summary = JSON.parse(stdout)
      assert_equal "all_sixty_insns_def_verified", summary["scenario"]
      assert_equal "checked", summary["status"]
      assert_equal "proved", summary["certificate"]
      ALWAYS_UNKNOWN_KEYS.each { |key| assert_equal "unknown", summary[key] }
      report = JSON.parse(File.read(File.join(out, "report.json"), encoding: "UTF-8"))
      assert_equal "checked", report["status"]
      assert_equal "proved", report.dig("certificate", "status")
      assert_equal report, JSON.parse(File.read(File.join(out, "result.json"), encoding: "UTF-8"))
      assert_equal report, JSON.parse(File.read(File.join(out, "cruby_insns_def_60_result.json"), encoding: "UTF-8"))
      assert_always_unknown(report)

      code_refuted, stdout_refuted, stderr_refuted, =
        run_cli.call(JSON.generate({"scenario" => "variadic_underflow_counterexample"}))
      assert_equal 1, code_refuted, "stdout=#{stdout_refuted}\nstderr=#{stderr_refuted}"
      refuted_summary = JSON.parse(stdout_refuted)
      assert_equal "refuted", refuted_summary["status"]
      assert_equal "proved", refuted_summary["certificate"]

      code_unknown, stdout_unknown, stderr_unknown, =
        run_cli.call(JSON.generate({"scenario" => "unmodeled_c_helper_fail_closed"}))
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
