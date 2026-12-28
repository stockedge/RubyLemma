# frozen_string_literal: true

require "minitest/autorun"
require "digest"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/cruby_insns_def_parser"

class CrubyInsnsDefParserTest < Minitest::Test
  MODULE = RailsFormal::CrubyInsnsDefParser
  REPO_ROOT = File.expand_path("..", __dir__)
  TOOL = File.expand_path("../tools/cruby_insns_def_parser.rb", __dir__)
  ALWAYS_UNKNOWN_KEYS = %w[
    full_cruby_c_macro_preprocessor
    c_compiler_tcb_gcc_clang
    unmodeled_vm_c_helper_calls
  ].freeze
  CORE_THEOREMS = %w[
    define_insn_stack_delta_exact
    parsed_opt_plus_matches_cvm_semantics
    parsed_putobject_and_getlocal_sound
    parsed_branchunless_and_leave_sound
    malformed_insns_def_rejected
    unmodeled_c_macro_in_insns_def_fails_closed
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
    assert_includes source, "namespace CrubyInsnsDefParser"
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

  def live_base_opcode(raw)
    return live_base_opcode(raw.delete_prefix("trace_")) if raw.start_with?("trace_")
    return "getlocal" if raw.start_with?("getlocal_WC_")
    return "setlocal" if raw.start_with?("setlocal_WC_")
    return "putobject" if raw.start_with?("putobject_")

    raw
  end

  def live_opcodes(source)
    body = RubyVM::InstructionSequence.compile(source).to_a[13]
    body.filter_map do |entry|
      next unless entry.is_a?(Array) && entry[0].is_a?(Symbol)

      live_base_opcode(entry[0].to_s)
    end
  end

  def test_live_cruby_version_and_base_lean_file_zero_warnings
    assert_equal "3.4.13", RUBY_VERSION
    assert_equal "ruby", RUBY_ENGINE
    %w[opt_plus putobject getlocal branchunless leave].each do |opcode|
      assert_includes RubyVM::INSTRUCTION_NAMES, opcode
    end
    assert_equal 5, RubyVM::InstructionSequence.compile("2 + 3").eval
    assert_equal 5, RubyVM::InstructionSequence.compile(MODULE::SET_LIVE_SOURCE).eval
    assert_equal 5, RubyVM::InstructionSequence.compile(MODULE::COMPOSITION_LIVE_SOURCE).eval

    base = File.read(File.join(REPO_ROOT, "Rails/CrubyInsnsDefParser.lean"), encoding: "UTF-8")
    assert base.ascii_only?, "Rails/CrubyInsnsDefParser.lean must be pure ASCII"
    refute_match(MODULE::FORBIDDEN_CERTIFICATE_TOKENS, base)
    CORE_THEOREMS.each do |theorem|
      assert_includes base, "theorem #{theorem}"
    end

    stdout, stderr, status = Open3.capture3("lean", "Rails/CrubyInsnsDefParser.lean", chdir: REPO_ROOT)
    assert_equal 0, status.exitstatus, stdout + stderr
    assert_equal "", stdout.strip, "lean emitted stdout: #{stdout}"
    assert_equal "", stderr.strip, "lean emitted stderr: #{stderr}"
  end

  def test_authentic_opt_plus_insns_def_matches_live_cruby_and_lean
    Dir.mktmpdir("w200_opt_plus_") do |dir|
      result = MODULE.analyze({"scenario" => "authentic_opt_plus_insns_def"}, dir)
      assert_equal "checked", result["status"], result.inspect
      assert_equal "checked", result["model_status"]
      assert_equal true, result["checked"]
      assert_equal false, result["refuted"]
      assert_equal true, result["proved"]
      assert_equal 1, result["parsed_count"]
      assert_equal ["opt_plus"], result["opcodes"]
      assert_equal(-1, result["stack_delta"])
      assert_equal true, result["stack_delta_ok"]
      assert_equal({ "opt_plus" => -1 }, result["stack_deltas"])
      assert_equal true, result["lowered_step_matches"]
      assert_equal [5], result["lowered_step"]["stack"]
      assert_equal 5, result["live_eval"]
      assert_equal 5, result["expected_live_eval"]
      assert_equal true, result.dig("rubyvm_instruction_names_include", "opt_plus")

      live = result.dig("live_cruby", "iseq")
      assert_equal 5, live["eval"]
      assert_includes live["base_opcodes"], "opt_plus"
      assert_includes live["raw_opcodes"], "opt_plus"
      assert_includes live_opcodes(MODULE::OPT_PLUS_LIVE_SOURCE), "opt_plus"
      assert_live_cruby(result)

      source = assert_proved_certificate(
        result, MODULE::CONCRETE_THEOREMS.fetch("authentic_opt_plus_insns_def")
      )
      assert_includes source, "theorem parsed_opt_plus_matches_cvm_semantics"
      assert_always_unknown(result)
    end
  end

  def test_authentic_putobject_getlocal_branchunless_leave_matches_live_cruby_and_lean
    Dir.mktmpdir("w200_set_") do |dir|
      result = MODULE.analyze({"scenario" => "authentic_putobject_getlocal_branchunless_leave"}, dir)
      assert_equal "checked", result["status"], result.inspect
      assert_equal "checked", result["model_status"]
      assert_equal true, result["checked"]
      assert_equal false, result["refuted"]
      assert_equal true, result["proved"]
      assert_equal 4, result["parsed_count"]
      assert_equal %w[putobject getlocal branchunless leave], result["opcodes"]
      assert_equal(
        { "putobject" => 1, "getlocal" => 1, "branchunless" => -1, "leave" => 0 },
        result["stack_deltas"]
      )
      assert_equal true, result["lowered_steps_match"]
      steps = result.fetch("lowered_steps")
      assert_equal [42], steps.dig("putobject", "stack")
      assert_equal [20], steps.dig("getlocal", "stack")
      assert_equal "next", steps.dig("branchunless_truthy", "control", "kind")
      assert_equal "jump", steps.dig("branchunless_falsey", "control", "kind")
      assert_equal 9, steps.dig("branchunless_falsey", "control", "target")
      assert_equal "ret", steps.dig("leave", "control", "kind")
      assert_equal 42, steps.dig("leave", "control", "return_value")
      assert_equal true, result.dig("live_cruby", "contains_all_parsed_base_opcodes")
      assert_equal 5, result["live_eval"]
      assert_equal 5, result.dig("live_cruby", "iseq", "eval")

      rubyvm_live = RubyVM::InstructionSequence.compile(MODULE::SET_LIVE_SOURCE).eval
      assert_equal result["live_eval"], rubyvm_live
      compiled_ops = live_opcodes(MODULE::SET_LIVE_SOURCE)
      %w[putobject getlocal branchunless leave].each do |opcode|
        assert_includes compiled_ops, opcode
        assert_equal true, result.dig("rubyvm_instruction_names_include", opcode)
      end
      assert_live_cruby(result)

      source = assert_proved_certificate(
        result,
        MODULE::CONCRETE_THEOREMS.fetch("authentic_putobject_getlocal_branchunless_leave")
      )
      assert_includes source, "theorem parsed_putobject_and_getlocal_sound"
      assert_includes source, "theorem parsed_branchunless_and_leave_sound"
      assert_always_unknown(result)
    end
  end

  def test_malformed_insns_def_syntax_rejected
    arrow_error = assert_raises(MODULE::ParseError) do
      MODULE.parse_define_insn(MODULE::MALFORMED_MISSING_ARROW_INSNS_DEF)
    end
    assert_equal "missing_arrow", arrow_error.code

    body_error = assert_raises(MODULE::ParseError) do
      MODULE.parse_define_insn(MODULE::MALFORMED_MISSING_BODY_INSNS_DEF)
    end
    assert_equal "missing_body_close", body_error.code

    Dir.mktmpdir("w200_malformed_") do |dir|
      result = MODULE.analyze({"scenario" => "malformed_insns_def_syntax_rejected"}, dir)
      assert_equal "refuted", result["status"], result.inspect
      assert_equal "refuted", result["model_status"]
      assert_equal false, result["checked"]
      assert_equal true, result["refuted"]
      assert_equal true, result["proved"]
      assert_equal 0, result["parsed_count"]
      assert_equal [], result["parsed_insns"]
      assert_equal true, result["parse_rejected"]
      assert_equal %w[missing_arrow missing_body_close], result["rejected_errors"]
      assert_live_cruby(result)
      assert_proved_certificate(
        result, MODULE::CONCRETE_THEOREMS.fetch("malformed_insns_def_syntax_rejected")
      )
      assert_always_unknown(result)
    end
  end

  def test_unmodeled_c_macro_fails_closed_unknown_with_proved_certificate
    insn = MODULE.parse_define_insn(MODULE::UNMODELED_C_MACRO_INSNS_DEF)
    assert_equal true, insn["has_unmodeled_c_macro"]
    assert_equal ["rb_vm_check_ints"], insn["unmodeled_macros"]
    assert_equal "unknown", MODULE.insn_verdict(insn)
    refute_equal "proved", MODULE.insn_verdict(insn)

    Dir.mktmpdir("w200_unmodeled_") do |dir|
      result = MODULE.analyze({"scenario" => "unmodeled_c_macro_fail_closed"}, dir)
      assert_equal "unknown", result["status"], result.inspect
      assert_equal "unknown", result["model_status"]
      assert_equal false, result["checked"]
      assert_equal false, result["refuted"]
      assert_equal false, result["proved"]
      assert_equal true, result["fail_closed"]
      assert_equal 1, result["parsed_count"]
      assert_equal ["opt_plus"], result["opcodes"]
      assert_equal true, result["has_unmodeled_c_macro"]
      assert_equal ["rb_vm_check_ints"], result["unmodeled_macros"]
      assert_equal "unknown", result["verdict"]
      assert_equal true, result["never_proved"]
      assert_equal "unknown", result["lowest_verdict"]
      assert_includes result["reason"], "unmodeled"
      assert_match(/unknown/, result["reason"])
      assert_equal true, result.dig("live_cruby", "rubyvm_instruction_names_include", "opt_plus")
      assert_live_cruby(result)

      assert_proved_certificate(
        result, MODULE::CONCRETE_THEOREMS.fetch("unmodeled_c_macro_fail_closed")
      )
      assert_always_unknown(result)
    end
  end

  def test_stack_delta_composition_program_check_matches_live_cruby_and_lean
    Dir.mktmpdir("w200_composition_") do |dir|
      result = MODULE.analyze({"scenario" => "stack_delta_composition_program_check"}, dir)
      assert_equal "checked", result["status"], result.inspect
      assert_equal "checked", result["model_status"]
      assert_equal true, result["checked"]
      assert_equal false, result["refuted"]
      assert_equal true, result["proved"]
      assert_equal 4, result["parsed_count"]
      assert_equal %w[putobject putobject opt_plus leave], result["opcodes"]
      assert_equal({ "putobject" => 1, "opt_plus" => -1, "leave" => 0 }, result["stack_deltas"])
      assert_equal [1, 1, -1, 0], result["delta_trace"]
      assert_equal [1, 2, 1, 1], result["depth_trace"]
      assert_equal 1, result["sum_stack_delta"]
      assert_equal 1, result["net_stack_depth_change"]
      assert_equal true, result["composition_matches"]
      assert_equal 5, result["live_eval"]
      assert_equal 5, result["lowered_return_value"]
      assert_equal [5], result["lowered_final_stack"]
      assert_equal true, result["live_eval_matches"]
      assert_equal true, result.dig("live_cruby", "modeled_all_live_instructions")
      assert_equal %w[putobject putobject opt_plus leave], result.dig("live_cruby", "iseq", "base_opcodes")
      assert_equal 5, RubyVM::InstructionSequence.compile(MODULE::COMPOSITION_LIVE_SOURCE).eval
      assert_equal %w[putobject putobject opt_plus leave], live_opcodes(MODULE::COMPOSITION_LIVE_SOURCE)
      assert_live_cruby(result)

      source = assert_proved_certificate(
        result, MODULE::CONCRETE_THEOREMS.fetch("stack_delta_composition_program_check")
      )
      assert_includes source, "sum_delta"
      assert_always_unknown(result)
    end
  end

  def test_tampered_lean_certificate_is_rejected
    Dir.mktmpdir("w200_tamper_") do |dir|
      result = MODULE.analyze({"scenario" => "authentic_opt_plus_insns_def"}, dir)
      concrete = MODULE::CONCRETE_THEOREMS.fetch("authentic_opt_plus_insns_def")
      filename = result.dig("certificate", "file")
      original = File.read(File.join(dir, filename), encoding: "UTF-8")
      assert_includes original, "stackDelta optPlusInsn = -1"

      baseline = MODULE.verify_certificate(dir, "baseline_copy.lean", original, theorem: concrete)
      assert_equal "proved", baseline.fetch("status"), baseline.inspect
      assert_nil baseline["diagnostic"]

      changed_statement = original.sub(
        "stackDelta optPlusInsn = -1",
        "stackDelta optPlusInsn = 0"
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

  def test_fail_closed_unknown_document_and_invalid_specs
    Dir.mktmpdir("w200_unknown_") do |dir|
      unsupported = MODULE.analyze({"scenario" => "unsupported_scenario"}, dir)
      assert_equal "unknown", unsupported["status"]
      assert_equal "unknown", unsupported["model_status"]
      assert_equal false, unsupported["checked"]
      assert_equal false, unsupported["refuted"]
      assert_equal false, unsupported["proved"]
      assert_equal true, unsupported["fail_closed"]
      assert_equal "unknown", unsupported.dig("certificate", "status")
      assert_equal "unsupported_scenario", unsupported["reason"]
      assert_always_unknown(unsupported)

      unknown = MODULE.unknown_document("bad_input", dir, scenario: "unsupported_scenario")
      assert_equal "unknown", unknown["status"]
      assert_equal false, unknown["proved"]
      assert_equal true, unknown["fail_closed"]
      assert_equal "bad_input", unknown["reason"]
      assert_always_unknown(unknown)

      runtime_disabled = MODULE.analyze(
        {"scenario" => "authentic_opt_plus_insns_def"}, File.join(dir, "runtime_disabled"), runtime: false
      )
      assert_equal "unknown", runtime_disabled["status"]
      assert_equal "unknown", runtime_disabled["model_status"]
      assert_equal false, runtime_disabled["checked"]
      assert_equal false, runtime_disabled["refuted"]
      assert_equal false, runtime_disabled["proved"]
      assert_equal true, runtime_disabled["fail_closed"]
      assert_equal "proved", runtime_disabled.dig("certificate", "status")
      assert_equal "runtime_disabled", runtime_disabled["reason"]
      assert_always_unknown(runtime_disabled)
    end
  end

  def test_cli_exit_codes_and_output_reports
    Dir.mktmpdir("w200_cli_") do |root|
      run_cli = lambda do |spec_content, args: nil|
        spec_path = File.join(root, "scenario_#{rand(1_000_000)}.json")
        out_dir = File.join(root, "out_#{rand(1_000_000)}")
        File.binwrite(spec_path, spec_content) if spec_content
        command_args = args || [spec_path, out_dir]
        stdout, stderr, status = Open3.capture3(RbConfig.ruby, TOOL, *command_args)
        [status.exitstatus, stdout, stderr, out_dir]
      end

      code, stdout, stderr, out = run_cli.call(JSON.generate({"scenario" => "authentic_opt_plus_insns_def"}))
      assert_equal 0, code, "stdout=#{stdout}\nstderr=#{stderr}"
      summary = JSON.parse(stdout)
      assert_equal "authentic_opt_plus_insns_def", summary["scenario"]
      assert_equal "checked", summary["status"]
      assert_equal "proved", summary["certificate"]
      ALWAYS_UNKNOWN_KEYS.each { |key| assert_equal "unknown", summary[key] }
      report = JSON.parse(File.read(File.join(out, "report.json"), encoding: "UTF-8"))
      assert_equal "checked", report["status"]
      assert_equal "proved", report.dig("certificate", "status")
      assert_equal report, JSON.parse(File.read(File.join(out, "result.json"), encoding: "UTF-8"))
      assert_equal report, JSON.parse(File.read(File.join(out, "cruby_insns_def_parser_result.json"), encoding: "UTF-8"))
      assert File.file?(File.join(out, report.dig("certificate", "file")))
      assert_always_unknown(report)

      code_refuted, stdout_refuted, stderr_refuted, out_refuted =
        run_cli.call(JSON.generate({"scenario" => "malformed_insns_def_syntax_rejected"}))
      assert_equal 1, code_refuted, "stdout=#{stdout_refuted}\nstderr=#{stderr_refuted}"
      refuted_summary = JSON.parse(stdout_refuted)
      assert_equal "refuted", refuted_summary["status"]
      assert_equal "proved", refuted_summary["certificate"]
      refuted_report = JSON.parse(File.read(File.join(out_refuted, "report.json"), encoding: "UTF-8"))
      assert_equal "refuted", refuted_report["status"]
      assert_equal "proved", refuted_report.dig("certificate", "status")

      code_unknown, stdout_unknown, stderr_unknown, out_unknown =
        run_cli.call(JSON.generate({"scenario" => "unmodeled_c_macro_fail_closed"}))
      assert_equal 1, code_unknown, "stdout=#{stdout_unknown}\nstderr=#{stderr_unknown}"
      unknown_summary = JSON.parse(stdout_unknown)
      assert_equal "unknown", unknown_summary["status"]
      assert_equal "proved", unknown_summary["certificate"]
      unknown_report = JSON.parse(File.read(File.join(out_unknown, "report.json"), encoding: "UTF-8"))
      assert_equal "unknown", unknown_report["status"]
      assert_equal true, unknown_report["fail_closed"]
      assert_equal "proved", unknown_report.dig("certificate", "status")
      assert_always_unknown(unknown_report)

      code_bad_args, = run_cli.call(nil, args: [])
      assert_equal 2, code_bad_args
      code_one_arg, = run_cli.call(nil, args: [File.join(root, "only_one.json")])
      assert_equal 2, code_one_arg
      missing_file = File.join(root, "missing.json")
      code_missing, = run_cli.call(nil, args: [missing_file, File.join(root, "out_missing")])
      assert_equal 2, code_missing
      code_bad_json, = run_cli.call("{not json")
      assert_equal 2, code_bad_json
      code_bad_shape, = run_cli.call("123")
      assert_equal 2, code_bad_shape
      code_empty_array, stdout_empty, stderr_empty, = run_cli.call("[]")
      assert_equal 1, code_empty_array, "stdout=#{stdout_empty}\nstderr=#{stderr_empty}"
      empty_summary = JSON.parse(stdout_empty)
      assert_nil empty_summary["scenario"]
      assert_equal "unknown", empty_summary["status"]
    end
  end
end
