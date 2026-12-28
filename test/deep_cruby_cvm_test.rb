# frozen_string_literal: true

require "minitest/autorun"
require "digest"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/deep_cruby_cvm"

class DeepCrubyCVmTest < Minitest::Test
  MODULE = RailsFormal::DeepCrubyCVm
  REPO_ROOT = File.expand_path("..", __dir__)
  TOOL = File.expand_path("../tools/deep_cruby_cvm.rb", __dir__)
  ALWAYS_UNKNOWN_KEYS = %w[
    full_cruby_c_codebase_unmodeled_subsystems
    c_compiler_tcb_gcc_clang
    gc_compaction_and_native_thread_gvl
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
    assert_includes source, "namespace DeepCrubyCVm"
    assert_includes source, "theorem #{concrete_theorem}"
    assert_includes source, "theorem c_vm_run_refines_yarv_run"
    assert_includes source, "theorem c_vm_bop_fallback_preserves_refinement"
    assert_includes source, "theorem c_vm_stack_underflow_counterexample"
    assert_includes source, "theorem unmodeled_cvm_subsystem_fails_closed"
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
    live = result.fetch("live_cruby")
    assert_equal "live", live["status"]
    assert_equal "CRuby 3.4.13", live["engine"]
    assert_equal "3.4.13", live["ruby_version"]
    assert_equal true, live["cruby_3_4_13"]
  end

  def test_live_cruby_version_and_base_lean_file_zero_warnings
    assert_equal "3.4.13", RUBY_VERSION
    assert_equal "ruby", RUBY_ENGINE
    assert_equal 25, RubyVM::InstructionSequence.compile(MODULE::SOURCE_A).eval
    base = File.read(File.join(REPO_ROOT, "Rails/DeepCrubyCVm.lean"), encoding: "UTF-8")
    refute_match(MODULE::FORBIDDEN_CERTIFICATE_TOKENS, base)
    MODULE::LEAN_THEOREMS.each do |theorem|
      assert_includes base, "theorem #{theorem}"
    end
    stdout, stderr, status = Open3.capture3("lean", "Rails/DeepCrubyCVm.lean", chdir: REPO_ROOT)
    assert_equal 0, status.exitstatus, stdout + stderr
    assert_equal "", stdout.strip, "lean emitted stdout: #{stdout}"
    assert_equal "", stderr.strip, "lean emitted stderr: #{stderr}"
  end

  def test_arithmetic_and_locals_refinement_matches_live_cruby_and_lean
    Dir.mktmpdir("w190_arith_") do |dir|
      result = MODULE.analyze({"scenario" => "arithmetic_and_locals_refinement"}, dir)
      assert_equal "checked", result["status"], result.inspect
      assert_equal "checked", result["model_status"]
      assert_equal true, result["checked"]
      assert_equal false, result["refuted"]
      assert_equal true, result["proved"]
      assert_equal true, result["refinement_match"]
      assert_equal 25, result["concrete_return_value"]
      assert_equal 25, result["abstract_return_value"]
      assert_equal 25, result["live_eval_return_value"]
      assert_equal 25, result.dig("live_cruby", "iseq_eval")
      assert_equal %w[a b c], result["local_table"]
      ops = result["instructions"].map { |insn| insn["op"] }
      %w[putobject setlocal getlocal opt_plus opt_mult leave].each do |op|
        assert_includes ops, op
      end
      assert_includes result.dig("live_cruby", "raw_instruction_names"), "putobject_INT2FIX_1_"
      assert_empty result["unmodeled_instructions"]
      refute_empty result["concrete_trace"]
      refute_empty result["abstract_trace"]
      assert_equal result["concrete_trace"].length, result["abstract_trace"].length
      assert result["concrete_trace"].all? { |row| row["refines"] == true }
      assert result["step_trace"].all? { |row| row["refines"] == true }
      first = result["concrete_trace"].first
      assert_equal 0, first.dig("concrete", "ep")
      assert_equal 3, first.dig("concrete", "base")
      assert_equal 3, first.dig("concrete", "sp")
      assert_equal true, first.dig("concrete", "bopFlags")
      final = result.fetch("concrete_final")
      assert_equal 14, final["pc"]
      assert_equal 0, final["cfpFrameDepth"]
      assert_equal 4, final["sp"]
      assert_equal [25], result.dig("abstract_final", "stack")
      assert_live_cruby(result)
      assert_proved_certificate(result, MODULE::CONCRETE_THEOREMS.fetch("arithmetic_and_locals_refinement"))
      assert_always_unknown(result)
    end
  end

  def test_branchunless_control_flow_refinement_traces_both_branches
    Dir.mktmpdir("w190_branch_") do |dir|
      result = MODULE.analyze({"scenario" => "branchunless_control_flow_refinement"}, dir)
      assert_equal "checked", result["status"], result.inspect
      assert_equal "checked", result["model_status"]
      assert_equal true, result["refinement_match"]
      assert_equal 2, result["branches"].length
      branches = result["branches"]
      assert_equal %w[then_branch else_branch], branches.map { |row| row["branch_label"] }
      then_row, else_row = branches
      assert_equal false, then_row["branch_taken"]
      assert_equal true, else_row["branch_taken"]
      assert_equal 20, then_row["concrete_return_value"]
      assert_equal 20, then_row["abstract_return_value"]
      assert_equal 20, then_row.dig("live_cruby", "iseq_eval")
      assert_equal(-14, else_row["concrete_return_value"])
      assert_equal(-14, else_row["abstract_return_value"])
      assert_equal(-14, else_row.dig("live_cruby", "iseq_eval"))
      branches.each do |row|
        ops = row["instructions"].map { |insn| insn["op"] }
        assert_includes ops, "branchunless"
        assert_includes ops, "jump"
        assert_includes ops, "opt_lt"
        assert_includes ops, "opt_plus"
        assert_includes ops, "opt_minus"
        assert row["refinement_match"] == true
        assert row["concrete_trace"].all? { |trace| trace["refines"] == true }
        branch_instruction = row["instructions"].find { |insn| insn["op"] == "branchunless" }
        assert_operator branch_instruction["target"], :>, 0
      end
      assert_equal 20, RubyVM::InstructionSequence.compile(MODULE::SOURCE_B_THEN).eval
      assert_equal(-14, RubyVM::InstructionSequence.compile(MODULE::SOURCE_B_ELSE).eval)
      assert_equal 2, result["branch_traces"].length
      assert_live_cruby(result)
      assert_proved_certificate(result, MODULE::CONCRETE_THEOREMS.fetch("branchunless_control_flow_refinement"))
      assert_always_unknown(result)
    end
  end

  def test_bop_fallback_slowpath_refinement_matches_redefined_integer_plus_child
    assert_equal 5, 2 + 3
    before_owner = Integer.instance_method(:+).owner
    before_source = Integer.instance_method(:+).source_location

    Dir.mktmpdir("w190_bop_") do |dir|
      result = MODULE.analyze({"scenario" => "bop_fallback_slowpath_refinement"}, dir)
      assert_equal "checked", result["status"], result.inspect
      assert_equal "checked", result["model_status"]
      assert_equal true, result["refinement_match"]
      assert_equal false, result["bop_flags"]
      assert_equal false, result["bop_intact"]
      assert_equal 1, result.dig("slow_path_invocations", "concrete")
      assert_equal 1, result.dig("slow_path_invocations", "abstract")
      assert_equal 107, result["concrete_return_value"]
      assert_equal 107, result["abstract_return_value"]
      assert_equal 107, result["live_eval_return_value"]
      assert_equal 7, result.dig("live_cruby", "iseq_eval_fast")
      assert_equal 107, result.dig("live_cruby", "iseq_eval_fallback")
      assert_equal "Integer", result.dig("live_cruby", "fallback_child", "plus_owner")
      assert_equal 0, result.dig("live_cruby", "fallback_child", "child_exit_status")
      assert_includes result.dig("live_cruby", "fallback_child", "opcodes"), "opt_plus"
      refute_empty result["fallback_trace"]
      assert result["concrete_trace"].all? { |trace| trace["refines"] == true }
      assert_live_cruby(result)
      assert_proved_certificate(result, MODULE::CONCRETE_THEOREMS.fetch("bop_fallback_slowpath_refinement"))
      assert_always_unknown(result)
    end

    assert_equal 5, 2 + 3
    assert_equal before_owner, Integer.instance_method(:+).owner
    if before_source.nil?
      assert_nil Integer.instance_method(:+).source_location
    else
      assert_equal before_source, Integer.instance_method(:+).source_location
    end
  end

  def test_stack_underflow_trap_witness_is_refuted_with_proved_lean_trap_certificate
    Dir.mktmpdir("w190_underflow_") do |dir|
      result = MODULE.analyze({"scenario" => "stack_underflow_trap_witness"}, dir)
      assert_equal "refuted", result["status"], result.inspect
      assert_equal "refuted", result["model_status"]
      assert_equal false, result["checked"]
      assert_equal true, result["refuted"]
      assert_equal true, result["proved"]
      assert_equal "stackUnderflow", result["trap"]
      assert_equal 1, result["concrete_stack_depth_at_trap"]
      assert_equal 1, result["abstract_stack_depth_at_trap"]
      assert_equal true, result["abstract_stuck"]
      assert_equal 1, result["concrete_final"]["pc"]
      assert_equal [7], result["concrete_final"]["mem"]
      assert_equal [7], result.dig("abstract_final", "stack")
      assert_equal false, result["refinement_match"]
      assert_equal %w[putobject opt_plus], result["instructions"].map { |insn| insn["op"] }
      source = assert_proved_certificate(result, MODULE::CONCRETE_THEOREMS.fetch("stack_underflow_trap_witness"))
      assert_includes source, "cVmStepWithTrap w190Slow w190Prog w190C1 = .error .stackUnderflow"
      assert_includes source, "cVmOutcomeDecision w190Slow w190Prog w190C1 = \"refuted\""
      assert_always_unknown(result)
    end
  end

  def test_unmodeled_gc_compaction_fails_closed_unknown_with_proved_lean_certificate
    Dir.mktmpdir("w190_gc_") do |dir|
      result = MODULE.analyze({"scenario" => "unmodeled_gc_compaction_fail_closed"}, dir)
      assert_equal "unknown", result["status"], result.inspect
      assert_equal "unknown", result["model_status"]
      assert_equal false, result["checked"]
      assert_equal false, result["refuted"]
      assert_equal true, result["fail_closed"]
      assert_equal 3, result["live_eval_return_value"]
      assert_equal 3, result.dig("live_cruby", "iseq_eval")
      assert_equal true, result.dig("live_cruby", "gc_compaction_source_detected")
      assert_includes result["source"], "GC.compact"
      assert_includes result["unmodeled_instructions"], "opt_send_without_block"
      assert_includes result["unmodeled_instructions"], "opt_getconstant_path"
      assert_includes result["unmodeled_instructions"], "pop"
      assert_empty result["concrete_trace"]
      assert_includes result["reason"], "unmodeled"
      assert_match(/unknown/, result["reason"])
      assert_live_cruby(result)
      source = assert_proved_certificate(result, MODULE::CONCRETE_THEOREMS.fetch("unmodeled_gc_compaction_fail_closed"))
      assert_includes source, "unmodeled_cvm_subsystem_fails_closed"
      assert_includes source, "w190UnmodeledGcOpcode"
      assert_includes source, "cVmOutcomeDecision w190Slow w190Prog w190C0 = \"unknown\""
      assert_always_unknown(result)
    end
  end

  def test_tampered_lean_certificate_is_rejected
    Dir.mktmpdir("w190_tamper_") do |dir|
      result = MODULE.analyze({"scenario" => "arithmetic_and_locals_refinement"}, dir)
      concrete = MODULE::CONCRETE_THEOREMS.fetch("arithmetic_and_locals_refinement")
      filename = result.dig("certificate", "file")
      original = File.read(File.join(dir, filename), encoding: "UTF-8")
      assert_includes original, "cVmLeaveReturnValue w190Prog w190CFinal = some 25"

      baseline = MODULE.verify_certificate(dir, "baseline_copy.lean", original, theorem: concrete)
      assert_equal "proved", baseline.fetch("status"), baseline.inspect

      changed_statement = original.sub(
        "cVmLeaveReturnValue w190Prog w190CFinal = some 25",
        "cVmLeaveReturnValue w190Prog w190CFinal = some 26"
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
    end
  end

  def test_cli_exit_codes_and_output_reports
    Dir.mktmpdir("w190_cli_") do |root|
      run_cli = lambda do |spec_content, args: nil|
        spec_path = File.join(root, "scenario_#{rand(1_000_000)}.json")
        out_dir = File.join(root, "out_#{rand(1_000_000)}")
        File.binwrite(spec_path, spec_content) if spec_content
        command_args = args || [spec_path, out_dir]
        stdout, stderr, status = Open3.capture3(RbConfig.ruby, TOOL, *command_args)
        [status.exitstatus, stdout, stderr, out_dir]
      end

      code, stdout, stderr, out = run_cli.call(JSON.generate({"scenario" => "arithmetic_and_locals_refinement"}))
      assert_equal 0, code, "stdout=#{stdout}\nstderr=#{stderr}"
      summary = JSON.parse(stdout)
      assert_equal "arithmetic_and_locals_refinement", summary["scenario"]
      assert_equal "checked", summary["status"]
      assert_equal "proved", summary["certificate"]
      assert_equal "unknown", summary["full_cruby_c_codebase_unmodeled_subsystems"]
      assert_equal "unknown", summary["c_compiler_tcb_gcc_clang"]
      assert_equal "unknown", summary["gc_compaction_and_native_thread_gvl"]
      report = JSON.parse(File.read(File.join(out, "report.json"), encoding: "UTF-8"))
      assert_equal "checked", report["status"]
      assert_equal "proved", report.dig("certificate", "status")
      assert_equal report, JSON.parse(File.read(File.join(out, "result.json"), encoding: "UTF-8"))
      assert_equal report, JSON.parse(File.read(File.join(out, "deep_cruby_cvm_result.json"), encoding: "UTF-8"))
      assert File.file?(File.join(out, report.dig("certificate", "file")))
      assert_always_unknown(report)

      code_refuted, stdout_refuted, stderr_refuted, out_refuted =
        run_cli.call(JSON.generate({"scenario" => "stack_underflow_trap_witness"}))
      assert_equal 1, code_refuted, "stdout=#{stdout_refuted}\nstderr=#{stderr_refuted}"
      refuted_summary = JSON.parse(stdout_refuted)
      assert_equal "refuted", refuted_summary["status"]
      assert_equal "proved", refuted_summary["certificate"]
      refuted_report = JSON.parse(File.read(File.join(out_refuted, "report.json"), encoding: "UTF-8"))
      assert_equal "refuted", refuted_report["status"]
      assert_equal "proved", refuted_report.dig("certificate", "status")

      code_unknown, stdout_unknown, stderr_unknown, out_unknown =
        run_cli.call(JSON.generate({"scenario" => "unmodeled_gc_compaction_fail_closed"}))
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
