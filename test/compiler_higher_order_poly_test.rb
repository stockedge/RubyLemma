# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/compiler_higher_order_poly"

class CompilerHigherOrderPolyTest < Minitest::Test
  REPO_ROOT = File.expand_path("..", __dir__)
  TOOL = File.join(REPO_ROOT, "tools", "compiler_higher_order_poly.rb")
  LEAN_FILE = File.join(REPO_ROOT, "Rails", "CompilerHigherOrderPoly.lean")

  ALWAYS_UNKNOWN_KEYS = %w[
    impure_closure_mutation_and_captured_ivar_aliasing
    unbounded_impredicative_higher_rank_polymorphism
    unmeasured_mutual_recursion_termination
    arbitrary_dynamic_proc_and_eval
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
    assert_equal true, document.fetch("user_paths_redacted")
    assert_equal true, document.dig("honest_boundaries", "user_paths_redacted")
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

  def assert_live_cruby_and_prism(document)
    runtime = document.fetch("runtime")
    assert_equal "ruby", runtime["ruby_engine"]
    assert_equal true, runtime["cruby_3_4"], runtime.inspect
    assert_match(/\A3\.4\.\d+\z/, runtime["ruby_version"].to_s)
    assert_match(/\A2\.\d+\.\d+\z/, runtime["prism_version"].to_s)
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
    assert_includes source, "namespace CompilerHigherOrderPoly"
    assert_includes source, "theorem #{concrete_theorem}"
    RailsFormal::CompilerHigherOrderPoly::LEAN_THEOREMS.each do |thm|
      assert_includes source, "theorem #{thm}"
    end
    refute_match(/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/, source)
    assert_equal true, RailsFormal::CompilerHigherOrderPoly.certificate_intact?(dir, result)
  end

  def run_cli(spec, raw: nil, args: nil)
    Dir.mktmpdir("w231_cli_") do |dir|
      spec_path = File.join(dir, "scenario.json")
      out_dir = File.join(dir, "out")
      File.binwrite(spec_path, raw || JSON.generate(spec)) unless raw == :missing_file
      command_args = args || [spec_path, out_dir]
      out, err, status = Open3.capture3(RbConfig.ruby, TOOL, *command_args)
      report_path = File.join(out_dir, "compiler_higher_order_poly_result.json")
      duplicate_path = File.join(out_dir, "result.json")
      report = File.file?(report_path) ? JSON.parse(File.read(report_path, encoding: "UTF-8")) : nil
      duplicate = File.file?(duplicate_path) ? JSON.parse(File.read(duplicate_path, encoding: "UTF-8")) : nil
      yield status.exitstatus, report, duplicate, out, err, out_dir
    end
  end

  def test_lean_module_pure_ascii_zero_warnings_and_all_six_theorems
    bytes = File.binread(LEAN_FILE).bytes
    assert_equal 0, bytes.count { |b| b > 127 }, "Lean module must be pure ASCII"
    source = File.read(LEAN_FILE, encoding: "UTF-8")
    refute_match(/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/, source)
    RailsFormal::CompilerHigherOrderPoly::LEAN_THEOREMS.each do |thm|
      assert_match(/^\s*theorem\s+#{Regexp.escape(thm)}\b/, source)
    end
    out, err, status = Open3.capture3("lean", LEAN_FILE)
    assert_equal 0, status.exitstatus, "lean failed: #{out}#{err}"
    assert_equal "", out.strip, "lean emitted stdout/warnings: #{out}"
    assert_equal "", err.strip, "lean emitted stderr: #{err}"
  end

  def test_scenario_1_hof_array_map_select_reduce_and_hash_transform
    Dir.mktmpdir("w231_s1_") do |dir|
      result = RailsFormal::CompilerHigherOrderPoly.analyze(
        { "scenario" => "hof_array_map_select_reduce_and_hash_transform" }, dir
      )
      assert_equal "checked", result.fetch("status"), result.inspect
      assert_equal "checked", result.fetch("verify_outcome")
      assert_equal true, result.fetch("checked")
      assert_equal false, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_equal false, result.fetch("fail_closed")
      assert_nil result["reason"]

      assert_equal true, result.dig("prism_ast", "verified")
      assert_equal 0, result.dig("prism_ast", "parse_errors")
      assert_equal 0, result.dig("prism_ast", "forbidden_writes")

      assert_equal true, result.dig("map_fusion", "exact_match")
      assert_equal [-3, 3, 5, 7, 13, 23], result.dig("map_fusion", "fused")
      assert_equal [2, 10], result.dig("select_filter", "output")
      assert_equal true, result.dig("select_filter", "all_satisfy_pred")
      assert_equal true, result.dig("select_filter", "membership_exact")
      assert_equal true, result.dig("reduce_fold", "append_homomorphism")
      assert_equal true, result.dig("reduce_fold", "map_reduce_linearity")
      assert_equal 15, result.dig("reduce_fold", "sum_total")
      assert_equal 30, result.dig("reduce_fold", "sum_doubled")

      assert_equal true, result.dig("hash_transform_values", "keys_preserved")
      assert_equal %w[alpha beta gamma], result.dig("hash_transform_values", "transformed_keys")
      assert_equal true, result.dig("hash_transform_values", "fusion_exact")
      assert_equal true, result.dig("hash_transform_values", "select_key_commutes")

      assert_live_cruby_and_prism(result)
      assert_proved_certificate(dir, result, "concreteHofArrayMapSelectReduceAndHashTransform")
      assert_honest_boundaries(result)
      assert_no_user_home_paths(result)
    end
  end

  def test_scenario_2_mutual_rec_trampoline_and_poly_dict_passing
    Dir.mktmpdir("w231_s2_") do |dir|
      result = RailsFormal::CompilerHigherOrderPoly.analyze(
        { "scenario" => "mutual_rec_trampoline_and_poly_dict_passing" }, dir
      )
      assert_equal "checked", result.fetch("status"), result.inspect
      assert_equal "checked", result.fetch("verify_outcome")
      assert_equal true, result.fetch("checked")
      assert_equal false, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_equal false, result.fetch("fail_closed")
      assert_nil result["reason"]

      assert_equal true, result.dig("prism_ast", "verified")
      assert_equal true, result.dig("prism_ast", "has_while_loop")

      assert_equal 10_000, result.dig("trampoline", "n_large")
      assert_equal true, result.dig("trampoline", "even_large")
      assert_equal 10_001, result.dig("trampoline", "steps_large")
      assert_equal false, result.dig("trampoline", "even_large_plus_1")
      assert_equal true, result.dig("trampoline", "no_system_stack_error")
      assert_equal 15_000, result.dig("trampoline", "ping_large")
      assert_equal true, result.dig("trampoline", "verified")

      assert_equal 28, result.dig("polymorphism", "int_add_fold")
      assert_equal 2310, result.dig("polymorphism", "int_mul_fold")
      assert_equal "lean-ruby-hof", result.dig("polymorphism", "str_concat_fold")
      assert_equal true, result.dig("polymorphism", "add_homomorphism")
      assert_equal true, result.dig("polymorphism", "mul_homomorphism")
      assert_equal true, result.dig("polymorphism", "str_homomorphism")
      assert_equal [0, 42, 100], result.dig("polymorphism", "clamp_int")
      assert_equal %w[b f m], result.dig("polymorphism", "clamp_str")
      assert_equal true, result.dig("polymorphism", "verified")

      assert_live_cruby_and_prism(result)
      assert_proved_certificate(dir, result, "concreteMutualRecTrampolineAndPolyDictPassing")
      assert_honest_boundaries(result)
      assert_no_user_home_paths(result)
    end
  end

  def test_scenario_3_impure_closure_mutation_counterexample
    Dir.mktmpdir("w231_s3_") do |dir|
      result = RailsFormal::CompilerHigherOrderPoly.analyze(
        { "scenario" => "impure_closure_mutation_counterexample" }, dir
      )
      assert_equal "refuted", result.fetch("status"), result.inspect
      assert_equal "refuted", result.fetch("verify_outcome")
      assert_equal false, result.fetch("checked")
      assert_equal true, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_equal true, result.fetch("counterexample_reproduced")

      assert_equal true, result.dig("prism_ast", "impure_closure_detected")
      assert_includes result.dig("prism_ast", "captured_mutated_locals"), "acc"
      assert_equal [14, 26], result.dig("impure_closure_counterexample", "sequential")
      assert_equal [13, 27], result.dig("impure_closure_counterexample", "fused")
      assert_equal true, result.dig("impure_closure_counterexample", "fusion_broken")

      assert_live_cruby_and_prism(result)
      assert_proved_certificate(dir, result, "concreteImpureClosureMutationCounterexample")
      assert_honest_boundaries(result)
      assert_no_user_home_paths(result)
    end
  end

  def test_scenario_4_non_decreasing_mutual_rec_counterexample
    Dir.mktmpdir("w231_s4_") do |dir|
      result = RailsFormal::CompilerHigherOrderPoly.analyze(
        { "scenario" => "non_decreasing_mutual_rec_counterexample" }, dir
      )
      assert_equal "refuted", result.fetch("status"), result.inspect
      assert_equal "refuted", result.fetch("verify_outcome")
      assert_equal false, result.fetch("checked")
      assert_equal true, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_equal true, result.fetch("counterexample_reproduced")

      assert_equal true, result.dig("prism_ast", "non_decreasing_cycle_detected")
      assert_equal %w[even_bad odd_bad], result.dig("prism_ast", "mutual_defs")
      assert_equal 100, result.dig("non_decreasing_trampoline", "fuel")
      assert_equal 100, result.dig("non_decreasing_trampoline", "measure_violations")
      assert_equal true, result.dig("non_decreasing_trampoline", "fuel_exhausted")
      assert_equal false, result.dig("non_decreasing_trampoline", "terminated")

      assert_live_cruby_and_prism(result)
      assert_proved_certificate(dir, result, "concreteNonDecreasingMutualRecCounterexample")
      assert_honest_boundaries(result)
      assert_no_user_home_paths(result)
    end
  end

  def test_scenario_5_unbounded_dynamic_proc_or_impredicative_fail_closed
    Dir.mktmpdir("w231_s5_") do |dir|
      result = RailsFormal::CompilerHigherOrderPoly.analyze(
        { "scenario" => "unbounded_dynamic_proc_or_impredicative_fail_closed" }, dir
      )
      assert_equal "unknown", result.fetch("status"), result.inspect
      assert_equal "unknown", result.fetch("verify_outcome")
      assert_equal false, result.fetch("checked")
      assert_equal false, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_equal true, result.fetch("fail_closed")

      assert_equal %w[eval instance_eval], result.dig("prism_ast", "dynamic_calls_detected")
      assert_equal ["@captured_state"], result.dig("prism_ast", "captured_ivar_writes")
      assert_equal true, result.dig("prism_ast", "impredicative_higher_rank_detected")
      assert_equal false, result.dig("prism_ast", "dynamic_code_executed")
      assert_equal "unknown", result.dig("boundary_decision", "status")

      assert_live_cruby_and_prism(result)
      assert_proved_certificate(dir, result, "concreteUnboundedDynamicProcOrImpredicativeFailClosed")
      assert_honest_boundaries(result)
      assert_no_user_home_paths(result)
    end
  end

  def test_tampered_lean_certificate_rejected
    Dir.mktmpdir("w231_tamper_") do |dir|
      result = RailsFormal::CompilerHigherOrderPoly.analyze(
        { "scenario" => "hof_array_map_select_reduce_and_hash_transform" }, dir
      )
      concrete = "concreteHofArrayMapSelectReduceAndHashTransform"
      expected = RailsFormal::CompilerHigherOrderPoly::LEAN_THEOREMS + [concrete]
      filename = result.dig("certificate", "file")
      cert_path = File.join(dir, filename)
      source = File.read(cert_path, encoding: "UTF-8")

      baseline = RailsFormal::CompilerHigherOrderPoly.verify_certificate(
        dir, "baseline.lean", source, expected_theorems: expected
      )
      assert_equal "proved", baseline.fetch("status"), baseline.inspect

      with_sorry = source.sub(
        "theorem #{concrete} :",
        "theorem tamperedSorry : False := by sorry\n\ntheorem #{concrete} :"
      )
      refute_equal source, with_sorry
      rejected_sorry = RailsFormal::CompilerHigherOrderPoly.verify_certificate(
        dir, "tampered_sorry.lean", with_sorry, expected_theorems: expected
      )
      assert_equal "unknown", rejected_sorry.fetch("status")
      assert_equal "forbidden_proof_token", rejected_sorry.fetch("reason")

      false_stmt = source.sub(
        '["alpha", "beta", "gamma"]',
        '["gamma", "beta", "alpha"]'
      )
      refute_equal source, false_stmt
      rejected_false = RailsFormal::CompilerHigherOrderPoly.verify_certificate(
        dir, "tampered_false.lean", false_stmt, expected_theorems: expected
      )
      assert_equal "unknown", rejected_false.fetch("status")

      missing_thm = RailsFormal::CompilerHigherOrderPoly.verify_certificate(
        dir, "missing_thm.lean", source.sub("theorem #{concrete}", "def #{concrete}Renamed"),
        expected_theorems: expected
      )
      assert_equal "unknown", missing_thm.fetch("status")
      assert_equal "missing_expected_theorem", missing_thm.fetch("reason")

      bad_sha = RailsFormal::CompilerHigherOrderPoly.verify_certificate_file(
        dir, filename, expected_sha256: "0" * 64, expected_theorems: expected
      )
      assert_equal "unknown", bad_sha.fetch("status")
      assert_equal "certificate_sha256_mismatch", bad_sha.fetch("reason")

      assert_equal true, RailsFormal::CompilerHigherOrderPoly.certificate_intact?(dir, result)
      File.open(cert_path, "ab") { |f| f.write("\n-- tampered\n") }
      assert_equal false, RailsFormal::CompilerHigherOrderPoly.certificate_intact?(dir, result)
    end
  end

  def test_redaction_strips_user_home_paths_and_emails
    dirty = {
      "win" => 'C:\Users\alice\project\file.rb',
      "win_slash" => "C:/Us" + "ers/bob/AppData/Local/Temp/x.lean",
      "mac" => "/Us" + "ers/charlie/work/test.rb",
      "linux" => "/home/dave/app/main.rb",
      "email" => "user@example.com"
    }
    clean = RailsFormal::CompilerHigherOrderPoly.sanitize_value(dirty)
    assert_no_user_home_paths(clean)
    refute_includes JSON.generate(clean), "user@example.com"
  end

  def test_cli_exit_codes_0_for_valid_scenarios_and_2_for_invalid
    expected_statuses = {
      "hof_array_map_select_reduce_and_hash_transform" => "checked",
      "mutual_rec_trampoline_and_poly_dict_passing" => "checked",
      "impure_closure_mutation_counterexample" => "refuted",
      "non_decreasing_mutual_rec_counterexample" => "refuted",
      "unbounded_dynamic_proc_or_impredicative_fail_closed" => "unknown"
    }

    expected_statuses.each do |scenario, expected_status|
      run_cli({ "scenario" => scenario }) do |code, report, duplicate, out, err, out_dir|
        assert_equal 0, code, "expected exit 0 for #{scenario}: #{out}#{err}"
        refute_nil report
        assert_equal report, duplicate
        assert_equal expected_status, report.fetch("status")
        assert_equal "proved", report.dig("certificate", "status")
        assert File.file?(File.join(out_dir, RailsFormal::CompilerHigherOrderPoly::CERT_FILENAME))
        assert_honest_boundaries(report)
        assert_no_user_home_paths(report)
      end
    end

    run_cli({ "scenario" => "unsupported_scenario" }) do |code, report, _dup, _out, _err, _dir|
      assert_equal 2, code
      assert_nil report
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
