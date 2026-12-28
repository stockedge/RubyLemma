# frozen_string_literal: true

require "minitest/autorun"
require "digest"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/deep_cruby_cvm_ext"

class DeepCrubyCVmExtTest < Minitest::Test
  MODULE = RailsFormal::DeepCrubyCVmExt
  REPO_ROOT = File.expand_path("..", __dir__)
  TOOL = File.expand_path("../tools/deep_cruby_cvm_ext.rb", __dir__)
  ALWAYS_UNKNOWN_KEYS = %w[
    full_cruby_c_codebase_unmodeled_subsystems
    c_compiler_tcb_gcc_clang
    native_thread_gvl_and_gc_compaction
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
    filename = certificate.fetch("file")
    output_dir = result.fetch("output_dir")
    path = File.join(output_dir, filename)
    assert File.file?(path), "missing certificate file #{path}"
    source = File.read(path, encoding: "UTF-8")
    assert_equal Digest::SHA256.hexdigest(File.binread(path)), certificate["sha256"]
    assert_includes source, "namespace DeepCrubyCVmExt"
    assert_includes source, "theorem #{concrete_theorem}"
    MODULE::LEAN_THEOREMS.each do |theorem|
      assert_includes source, "theorem #{theorem}"
    end
    refute_match(MODULE::FORBIDDEN_CERTIFICATE_TOKENS, source)
    assert_equal true, MODULE.certificate_intact?(output_dir, result)
    source
  end

  def test_lean_base_file_compiles_cleanly_with_expected_theorems
    assert_equal "3.4.13", RUBY_VERSION
    assert_equal "ruby", RUBY_ENGINE

    base_path = File.join(REPO_ROOT, "Rails/DeepCrubyCVmExt.lean")
    base = File.read(base_path, encoding: "UTF-8")
    refute_match(MODULE::FORBIDDEN_CERTIFICATE_TOKENS, base)
    MODULE::LEAN_THEOREMS.each do |theorem|
      assert_includes base, "theorem #{theorem}"
    end
    MODULE::CONCRETE_THEOREMS.each_value do |theorem|
      refute_includes base, "theorem #{theorem}"
    end

    stdout, stderr, status = Open3.capture3("lean", "Rails/DeepCrubyCVmExt.lean", chdir: REPO_ROOT)
    assert_equal 0, status.exitstatus, stdout + stderr
    assert_equal "", stdout.strip, "lean emitted stdout: #{stdout}"
    assert_equal "", stderr.strip, "lean emitted stderr: #{stderr}"
  end

  def test_always_unknown_subsystem_keys_are_all_unknown
    assert_equal ALWAYS_UNKNOWN_KEYS.sort, MODULE::ALWAYS_UNKNOWN.keys.sort
    ALWAYS_UNKNOWN_KEYS.each do |key|
      assert_equal "unknown", MODULE::ALWAYS_UNKNOWN.fetch(key)
    end
  end

  def test_multi_frame_method_call_refinement_is_checked_and_proved
    Dir.mktmpdir("w195_call_") do |dir|
      result = MODULE.analyze({"scenario" => "multi_frame_method_call_refinement"}, dir)
      assert_equal "checked", result["status"], result.inspect
      assert_equal "checked", result["model_status"]
      assert_equal true, result["checked"]
      assert_equal false, result["refuted"]
      assert_equal true, result["proved"]
      assert_equal false, result["fail_closed"]
      assert_equal true, result["refinement_match"]
      assert_equal 20, result["concrete_return_value"]
      assert_equal 20, result["abstract_return_value"]
      assert_equal 20, result["live_eval_return_value"]
      assert_equal 20, result.dig("live_cruby", "iseq_eval")
      assert_equal %w[helper], result["methods"]
      assert_equal 10, result["steps"]
      assert_empty result["blocks"]
      assert_empty result["catch_table"]
      assert_empty result["unmodeled_instructions"]
      assert_nil result["trap"]

      ops = result["instructions"].map { |insn| insn["op"] }
      %w[putself putobject opt_send_without_block opt_plus leave].each do |op|
        assert_includes ops, op
      end

      trace = result["step_trace"]
      assert_equal result["steps"] + 1, trace.length
      assert trace.all? { |row| row["refines"] == true }
      assert trace.any? { |row| row.dig("concrete", "cfp_length") == 2 }
      assert trace.any? { |row| row.dig("abstract", "frames_length") == 2 }
      assert_equal 1, result.dig("concrete_final", "cfp_length")
      assert_equal [20], result.dig("abstract_final", "top_stack")
      assert_equal true, result.dig("runtime", "cruby_3_4_13")
      assert_equal true, result.dig("live_cruby", "cruby_3_4_13")

      source = assert_proved_certificate(
        result, MODULE::CONCRETE_THEOREMS.fetch("multi_frame_method_call_refinement")
      )
      assert_includes source, "theorem multi_frame_call_leave_refines_cfp_stack"
      assert_includes source, "theorem certificate_multi_frame_method_call_refinement"
      assert_always_unknown(result)
    end
  end

  def test_array_and_string_insns_refinement_is_checked_and_proved
    Dir.mktmpdir("w195_array_string_") do |dir|
      result = MODULE.analyze({"scenario" => "array_and_string_insns_refinement"}, dir)
      assert_equal "checked", result["status"], result.inspect
      assert_equal "checked", result["model_status"]
      assert_equal true, result["checked"]
      assert_equal false, result["refuted"]
      assert_equal true, result["proved"]
      assert_equal true, result["refinement_match"]
      assert_equal "lean-ruby3", result["concrete_return_value"]
      assert_equal "lean-ruby3", result["abstract_return_value"]
      assert_equal "lean-ruby3", result["live_eval_return_value"]
      assert_equal "lean-ruby3", result.dig("live_cruby", "iseq_eval")
      assert_equal %w[x a len p q r], result["local_table"]
      assert_equal 30, result["steps"]
      assert_empty result["unmodeled_instructions"]
      assert_nil result["trap"]

      ops = result["instructions"].map { |insn| insn["op"] }
      %w[putobject setlocal getlocal opt_plus newarray opt_length tostring concatstrings leave].each do |op|
        assert_includes ops, op
      end
      raw = result.dig("live_cruby", "raw_instruction_names")
      %w[dup objtostring anytostring putchilledstring].each do |op|
        assert_includes raw, op
      end
      assert_includes result["instructions"], {"op" => "newarray", "n" => 3}
      assert_includes result["instructions"], {"op" => "concatstrings", "n" => 4}
      trace = result["step_trace"]
      assert_equal result["steps"] + 1, trace.length
      assert trace.all? { |row| row["refines"] == true }
      assert_equal [10, 20, 30], result.dig("abstract_final", "top_locals")[1]
      assert_equal ["lean-ruby3"], result.dig("abstract_final", "top_stack")

      source = assert_proved_certificate(
        result, MODULE::CONCRETE_THEOREMS.fetch("array_and_string_insns_refinement")
      )
      assert_includes source, "theorem array_and_string_insns_refine_yarv"
      assert_includes source, "theorem certificate_array_and_string_insns_refinement"
      assert_always_unknown(result)
    end
  end

  def test_rescue_ensure_exception_unwind_refinement_is_checked_and_proved
    Dir.mktmpdir("w195_exc_") do |dir|
      result = MODULE.analyze({"scenario" => "rescue_ensure_exception_unwind_refinement"}, dir)
      assert_equal "checked", result["status"], result.inspect
      assert_equal "checked", result["model_status"]
      assert_equal true, result["checked"]
      assert_equal false, result["refuted"]
      assert_equal true, result["proved"]
      assert_equal true, result["refinement_match"]
      assert_equal 7, result["concrete_return_value"]
      assert_equal 7, result["abstract_return_value"]
      assert_equal 7, result["live_eval_return_value"]
      assert_equal 7, result.dig("live_cruby", "iseq_eval")
      assert_equal %w[risky], result["methods"]
      assert_equal 8, result["steps"]
      assert_empty result["unmodeled_instructions"]
      assert_nil result["trap"]

      catch_table = result["catch_table"]
      assert_equal %w[ensure rescue], catch_table.map { |entry| entry["kind"] }
      assert_equal 3, catch_table.find { |entry| entry["kind"] == "ensure" }["targetPc"]
      assert_equal 4, catch_table.find { |entry| entry["kind"] == "rescue" }["targetPc"]
      ops = result["instructions"].map { |insn| insn["op"] }
      %w[putself opt_send_without_block leave rethrow putobject].each do |op|
        assert_includes ops, op
      end
      trace = result["step_trace"]
      assert_equal result["steps"] + 1, trace.length
      assert trace.all? { |row| row["refines"] == true }
      assert trace.any? { |row| row.dig("concrete", "inEnsure") == true }
      assert_equal [7], result.dig("abstract_final", "top_stack")

      source = assert_proved_certificate(
        result, MODULE::CONCRETE_THEOREMS.fetch("rescue_ensure_exception_unwind_refinement")
      )
      assert_includes source, "theorem exception_table_rescue_and_ensure_unwind_refines"
      assert_includes source, "theorem certificate_rescue_ensure_exception_unwind_refinement"
      assert_always_unknown(result)
    end
  end

  def test_block_yield_closure_refinement_is_checked_and_proved
    Dir.mktmpdir("w195_block_") do |dir|
      result = MODULE.analyze({"scenario" => "block_yield_closure_refinement"}, dir)
      assert_equal "checked", result["status"], result.inspect
      assert_equal "checked", result["model_status"]
      assert_equal true, result["checked"]
      assert_equal false, result["refuted"]
      assert_equal true, result["proved"]
      assert_equal true, result["refinement_match"]
      assert_equal 16, result["concrete_return_value"]
      assert_equal 16, result["abstract_return_value"]
      assert_equal 16, result["live_eval_return_value"]
      assert_equal 16, result.dig("live_cruby", "iseq_eval")
      assert_equal %w[apply], result["methods"]
      assert_equal %w[offset], result["local_table"]
      assert_equal 1, result["blocks"].length
      assert_equal 15, result["steps"]
      assert_empty result["unmodeled_instructions"]
      assert_nil result["trap"]

      closures = result["block_closures"]
      assert_equal 1, closures.length
      closure = closures.first
      assert_equal "apply", closure["mid"]
      assert_equal 1, closure["argc"]
      assert_equal 0, closure["body_id"]
      assert_equal [10], closure["captured"]
      send_insn = result["instructions"].find { |insn| insn["op"] == "send_with_block" }
      refute_nil send_insn
      assert_equal 0, send_insn.dig("block", "bodyId")
      assert_equal [10], send_insn.dig("block", "captured")
      method_ops = result["method_codes"].flat_map { |entry| entry["code"].map { |insn| insn["op"] } }
      assert_includes method_ops, "invokeblock"
      assert_includes result["blocks"].first.map { |insn| insn["op"] }, "getlocal"

      trace = result["step_trace"]
      assert_equal result["steps"] + 1, trace.length
      assert trace.all? { |row| row["refines"] == true }
      assert trace.any? { |row| row.dig("concrete", "cfp_length") == 3 }
      assert_equal [16], result.dig("abstract_final", "top_stack")

      source = assert_proved_certificate(
        result, MODULE::CONCRETE_THEOREMS.fetch("block_yield_closure_refinement")
      )
      assert_includes source, "theorem block_closure_invokeblock_refines_captured_env"
      assert_includes source, "theorem certificate_block_yield_closure_refinement"
      assert_always_unknown(result)
    end
  end

  def test_stack_overflow_variant_is_refuted_with_proved_lean_counterexample
    Dir.mktmpdir("w195_overflow_") do |dir|
      result = MODULE.analyze({"scenario" => "stack_overflow_or_fiber_fail_closed"}, dir)
      assert_equal "refuted", result["status"], result.inspect
      assert_equal "refuted", result["model_status"]
      assert_equal false, result["checked"]
      assert_equal true, result["refuted"]
      assert_equal true, result["proved"]
      assert_equal false, result["refinement_match"]
      assert_equal "stackLevelTooDeep", result["trap"]
      assert_equal true, result["live_stack_overflow"]
      assert_equal true, result["abstract_stuck"]
      assert_equal 2, result["concrete_stack_depth_at_trap"]
      assert_equal 2, result["abstract_stack_depth_at_trap"]
      assert_equal %w[rec], result["methods"]
      assert_equal 4, result["steps"]
      assert_nil result["concrete_return_value"]
      assert_nil result["abstract_return_value"]
      assert_nil result["live_eval_return_value"]
      assert_nil result.dig("live_cruby", "iseq_eval")
      assert_includes result.dig("live_cruby", "iseq_eval_error").to_s, "SystemStackError"
      assert_includes result["source"], "def rec"
      assert_equal "stack_overflow_trap_counterexample", result["reason"]
      assert_empty result["unmodeled_instructions"]

      trace = result["step_trace"]
      assert_equal result["steps"] + 1, trace.length
      assert trace.all? { |row| row["refines"] == true }
      assert_equal "stackLevelTooDeep", trace.last["trap"]

      source = assert_proved_certificate(
        result, MODULE::CONCRETE_THEOREMS.fetch("stack_overflow_or_fiber_fail_closed")
      )
      assert_includes source, "theorem uncaught_exception_or_frame_overflow_counterexample"
      assert_includes source, "cRun 4 w195C0 = .error .stackLevelTooDeep"
      assert_includes source, "theorem certificate_stack_overflow_or_fiber_fail_closed"
      assert_always_unknown(result)
    end
  end

  def test_fiber_variant_fails_closed_unknown_with_proved_lean_certificate
    Dir.mktmpdir("w195_fiber_") do |dir|
      result = MODULE.analyze(
        {"scenario" => "stack_overflow_or_fiber_fail_closed", "source" => MODULE::SOURCE_FIBER},
        dir
      )
      assert_equal "unknown", result["status"], result.inspect
      assert_equal "unknown", result["model_status"]
      assert_equal false, result["checked"]
      assert_equal false, result["refuted"]
      assert_equal true, result["proved"]
      assert_equal true, result["fail_closed"]
      assert_equal false, result["refinement_match"]
      assert_equal true, result["fiber_detected"]
      assert_equal ["fiber_c_stack_switch"], result["unmodeled_subsystems"]
      assert_equal 3, result["live_eval_return_value"]
      assert_equal 3, result.dig("live_cruby", "iseq_eval")
      assert_equal 0, result["steps"]
      assert_nil result["trap"]
      assert_nil result["concrete_return_value"]
      assert_nil result["abstract_return_value"]
      assert_nil result["concrete_final"]
      assert_nil result["abstract_final"]
      assert_includes result["source"], "Fiber.new"
      assert_includes result["unmodeled_instructions"], "opt_getconstant_path"
      assert_empty result["step_trace"]
      assert_empty result["concrete_trace"]
      assert_empty result["abstract_trace"]
      assert_match(/fiber_c_stack_switch/, result["reason"])
      assert_match(/fail_closed_unknown/, result["reason"])

      ops = result["instructions"].map { |insn| insn["op"] }
      assert_includes ops, "send_with_block"
      assert_includes ops, "opt_send_without_block"
      assert_equal 1, result["blocks"].length

      source = assert_proved_certificate(
        result, MODULE::CONCRETE_THEOREMS.fetch("stack_overflow_or_fiber_fail_closed")
      )
      assert_includes source, "theorem unmodeled_cvm_ext_subsystem_fails_closed"
      assert_includes source, "verifySubsystem .fiberCStackSwitch = .unknown"
      assert_includes source, "w195UnmodeledSubsystem : String := \"fiber_c_stack_switch\""
      assert_includes source, "w195UnmodeledInstruction : String := \"opt_getconstant_path\""
      assert_always_unknown(result)
    end
  end

  def test_tampered_lean_certificate_is_rejected
    Dir.mktmpdir("w195_tamper_") do |dir|
      result = MODULE.analyze({"scenario" => "multi_frame_method_call_refinement"}, dir)
      concrete = MODULE::CONCRETE_THEOREMS.fetch("multi_frame_method_call_refinement")
      filename = result.dig("certificate", "file")
      original = File.read(File.join(dir, filename), encoding: "UTF-8")
      assert_includes original, "cTopStack w195CFinal = some [Val.int 20]"

      baseline = MODULE.verify_certificate(dir, "baseline_copy.lean", original, theorem: concrete)
      assert_equal "proved", baseline.fetch("status"), baseline.inspect

      changed_statement = original.sub(
        "cTopStack w195CFinal = some [Val.int 20]",
        "cTopStack w195CFinal = some [Val.int 21]"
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

      File.binwrite(File.join(dir, filename), changed_statement)
      assert_equal false, MODULE.certificate_intact?(dir, result)
      tampered_on_disk = MODULE.verify_certificate(
        dir, filename, nil, expected_sha256: result.dig("certificate", "sha256"), theorem: concrete
      )
      assert_equal "unknown", tampered_on_disk.fetch("status"), tampered_on_disk.inspect
      assert_equal "certificate_digest_mismatch", tampered_on_disk.fetch("reason")
    end
  end

  def test_cli_exit_codes_and_output_reports
    Dir.mktmpdir("w195_cli_") do |root|
      run_cli = lambda do |spec_content, args: nil|
        spec_path = File.join(root, "scenario_#{rand(1_000_000)}.json")
        out_dir = File.join(root, "out_#{rand(1_000_000)}")
        File.binwrite(spec_path, spec_content) if spec_content
        command_args = args || [spec_path, out_dir]
        stdout, stderr, status = Open3.capture3(RbConfig.ruby, TOOL, *command_args)
        [status.exitstatus, stdout, stderr, out_dir]
      end

      code, stdout, stderr, out = run_cli.call(JSON.generate({"scenario" => "multi_frame_method_call_refinement"}))
      assert_equal 0, code, "stdout=#{stdout}\nstderr=#{stderr}"
      summary = JSON.parse(stdout)
      assert_equal "multi_frame_method_call_refinement", summary["scenario"]
      assert_equal "checked", summary["status"]
      assert_equal "proved", summary["certificate"]
      ALWAYS_UNKNOWN_KEYS.each do |key|
        assert_equal "unknown", summary.fetch(key)
      end
      report = JSON.parse(File.read(File.join(out, "report.json"), encoding: "UTF-8"))
      assert_equal "checked", report["status"]
      assert_equal "proved", report.dig("certificate", "status")
      assert_equal report, JSON.parse(File.read(File.join(out, "result.json"), encoding: "UTF-8"))
      assert_equal report, JSON.parse(File.read(File.join(out, "deep_cruby_cvm_ext_result.json"), encoding: "UTF-8"))
      assert File.file?(File.join(out, report.dig("certificate", "file")))
      assert_always_unknown(report)

      code_refuted, stdout_refuted, stderr_refuted, out_refuted =
        run_cli.call(JSON.generate({"scenario" => "stack_overflow_or_fiber_fail_closed"}))
      assert_equal 1, code_refuted, "stdout=#{stdout_refuted}\nstderr=#{stderr_refuted}"
      refuted_summary = JSON.parse(stdout_refuted)
      assert_equal "refuted", refuted_summary["status"]
      assert_equal "proved", refuted_summary["certificate"]
      refuted_report = JSON.parse(File.read(File.join(out_refuted, "report.json"), encoding: "UTF-8"))
      assert_equal "refuted", refuted_report["status"]
      assert_equal "proved", refuted_report.dig("certificate", "status")
      assert_equal true, refuted_report["refuted"]
      assert_equal true, refuted_report["proved"]
      assert_always_unknown(refuted_report)

      code_unknown, stdout_unknown, stderr_unknown, out_unknown =
        run_cli.call(JSON.generate({"scenario" => "stack_overflow_or_fiber_fail_closed", "source" => MODULE::SOURCE_FIBER}))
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
    end
  end
end
