# frozen_string_literal: true

require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/java_deep_verification"
require_relative "../lib/rails_formal/gen_audit"

class JavaDeepVerificationTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  TOOL = File.join(ROOT, "tools", "java_deep_verification.rb")
  LEAN_FILE = File.join(ROOT, "Rails", "JavaDeepVerification.lean")

  ALLOWED_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
  EMAIL_PATTERN = /[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}/
  BEARER_PATTERN = /\bBearer\s+[A-Za-z0-9._-]+/i
  USER_PATH_PATTERN = /[A-Za-z]:[\\\/]+Users[\\\/]+[^\\\/\s"'`]+/i

  EXPECTED_BOUNDARIES = {
    "hotspot_jit_c2_compiler_tcb" => "unknown",
    "arbitrary_java_reflection_classloading" => "unknown",
    "opaque_jni_native_library" => "unknown",
    "whole_program_unconditional_decision" => "unknown",
    "normative_approved" => false,
    "human_understanding_evaluation" => "not_run"
  }.freeze

  SCENARIO_EXPECTATIONS = {
    "jvm_javac_javap_bytecode_refinement" => {
      status: "checked",
      exit_code: 0,
      checked: true,
      refuted: false,
      concrete_theorem: "concreteJvmJavacJavapBytecodeRefinement"
    },
    "java_ordered_locks_and_atomic_conservation" => {
      status: "checked",
      exit_code: 0,
      checked: true,
      refuted: false,
      concrete_theorem: "concreteJavaOrderedLocksAndAtomicConservation"
    },
    "java_int32_overflow_and_div_zero_counterexample" => {
      status: "refuted",
      exit_code: 1,
      checked: false,
      refuted: true,
      concrete_theorem: "concreteJavaInt32OverflowAndDivZeroCounterexample"
    },
    "java_synchronized_lock_cycle_deadlock_counterexample" => {
      status: "refuted",
      exit_code: 1,
      checked: false,
      refuted: true,
      concrete_theorem: "concreteJavaSynchronizedLockCycleDeadlockCounterexample"
    },
    "java_reflection_and_opaque_jni_fail_closed" => {
      status: "unknown",
      exit_code: 1,
      checked: false,
      refuted: false,
      concrete_theorem: "concreteJavaReflectionAndOpaqueJniFailClosed"
    }
  }.freeze

  def self.scenario_results
    @scenario_results ||= begin
      Dir.mktmpdir("w227_java_suite_") do |tmp|
        SCENARIO_EXPECTATIONS.keys.to_h do |scenario|
          spec_path = File.join(tmp, "#{scenario}.json")
          out_dir = File.join(tmp, "out_#{scenario}")
          File.binwrite(spec_path, JSON.generate("scenario" => scenario))
          stdout, stderr, status = Open3.capture3(RbConfig.ruby, TOOL, spec_path, out_dir)
          report_path = File.join(out_dir, "report.json")
          raw = File.binread(report_path).force_encoding("UTF-8")
          cert_path = File.join(out_dir, RailsFormal::JavaDeepVerification::CERT_FILENAME)
          cert_source = File.exist?(cert_path) ? File.read(cert_path, encoding: "UTF-8") : ""
          [scenario, {
            exit_code: status.exitstatus,
            stdout: stdout.to_s.dup.force_encoding("UTF-8").scrub,
            stderr: stderr.to_s.dup.force_encoding("UTF-8").scrub,
            raw: raw,
            report: JSON.parse(raw),
            certificate_source: cert_source
          }]
        end
      end
    end
  end

  def scenario_results
    self.class.scenario_results
  end

  def test_lean_module_pure_ascii_zero_warnings_and_standard_axioms_only
    bytes = File.binread(LEAN_FILE).bytes
    assert_equal 0, bytes.count { |b| b > 127 }, "Lean module must be pure ASCII"

    source = File.binread(LEAN_FILE).force_encoding("UTF-8")
    forbidden = /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/
    refute_match forbidden, source, "forbidden Lean token found"

    RailsFormal::JavaDeepVerification::LEAN_THEOREMS.each do |thm|
      assert_match(/^\s*theorem\s+#{Regexp.escape(thm)}\b/, source, "missing theorem #{thm}")
    end

    stdout, stderr, status = Open3.capture3("lean", LEAN_FILE)
    assert_equal 0, status.exitstatus, "lean exited non-zero: #{stdout} #{stderr}"
    assert_equal "", stdout.to_s.strip, "lean emitted warnings/stdout: #{stdout}"
    assert_equal "", stderr.to_s.strip, "lean emitted stderr: #{stderr}"

    Dir.mktmpdir("w227_axioms_") do |dir|
      probe = File.join(dir, "axioms_check.lean")
      prints = RailsFormal::JavaDeepVerification::LEAN_THEOREMS.map do |thm|
        "#print axioms JavaDeepVerification.#{thm}"
      end.join("\n")
      File.binwrite(probe, "#{source.rstrip}\n\n#{prints}\n")
      ax_out, ax_err, ax_st = Open3.capture3("lean", probe)
      assert_equal 0, ax_st.exitstatus, "axiom probe failed: #{ax_out} #{ax_err}"
      RailsFormal::JavaDeepVerification::LEAN_THEOREMS.each do |thm|
        assert_includes ax_out, "'JavaDeepVerification.#{thm}'"
      end
      ax_out.scan(/depends on axioms:\s*\[([^\]]*)\]/m).each do |match|
        axioms = match[0].split(",").map(&:strip).reject(&:empty?)
        extra = axioms - ALLOWED_AXIOMS
        assert_empty extra, "unexpected non-standard axioms: #{extra.inspect}"
      end
    end
  end

  def test_all_five_scenarios_execute_on_live_openjdk_21
    results = scenario_results
    assert_equal SCENARIO_EXPECTATIONS.keys.sort, results.keys.sort

    SCENARIO_EXPECTATIONS.each do |scenario, expected|
      entry = results.fetch(scenario)
      report = entry[:report]

      assert_equal expected[:exit_code], entry[:exit_code], "#{scenario} CLI exit code"
      assert_equal "W227", report["work_id"]
      assert_equal scenario, report["scenario"]
      assert_equal expected[:status], report["status"], "#{scenario} status"
      assert_equal expected[:checked], report["checked"], "#{scenario} checked"
      assert_equal expected[:refuted], report["refuted"], "#{scenario} refuted"
      assert_equal true, report["proved"], "#{scenario} proved"

      runtime = report.fetch("runtime")
      assert_equal true, runtime["available"], "#{scenario} JDK available"
      assert_equal true, runtime["openjdk_21"], "#{scenario} OpenJDK 21 detected"
      assert_includes runtime["javac_version"].to_s, "21."
      assert_includes runtime["java_version"].to_s, "21."

      EXPECTED_BOUNDARIES.each do |k, v|
        assert_equal v, report[k], "#{scenario} top-level boundary #{k}"
        assert_equal v, report.dig("boundaries", k), "#{scenario} nested boundary #{k}"
      end

      cert = report.fetch("certificate")
      assert_equal "proved", cert["status"], "#{scenario} cert status: #{cert['diagnostic']}"
      assert_equal RailsFormal::JavaDeepVerification::CERT_FILENAME, cert["file"]
      assert_equal expected[:concrete_theorem], cert["concrete_theorem"]
      assert_equal 64, cert["sha256"].to_s.length
      assert_nil cert["diagnostic"], "#{scenario} proved cert must not have diagnostic"
      assert entry[:certificate_source].ascii_only?, "#{scenario} cert must be pure ASCII"
      assert_includes entry[:certificate_source], "theorem #{expected[:concrete_theorem]}"
      RailsFormal::JavaDeepVerification::LEAN_THEOREMS.each do |thm|
        assert_includes entry[:certificate_source], "theorem #{thm}"
      end

      parsed_stdout = JSON.parse(entry[:stdout])
      assert_equal report["status"], parsed_stdout["status"]
    end

    # Scenario 1: javac + javap -c + java 21 refinement
    s1 = results.fetch("jvm_javac_javap_bytecode_refinement")[:report]
    assert_equal 0, s1["javac_exit_code"]
    assert_equal 0, s1["javap_exit_code"]
    assert_equal 0, s1["java_exit_code"]
    assert_equal 19, s1["javap_parsed_instruction_count"]
    assert_equal true, s1["javap_all_modeled"]
    assert_empty s1["javap_unmodeled_opcodes"]
    assert_equal true, s1["required_jvm_opcodes_present"]
    assert_equal true, s1["matches_canonical_lean_bytecode"]
    assert_equal true, s1["all_live_cases_matched"]
    assert_equal 6, s1["live_execution_cases"].length
    wrap_case = s1["live_execution_cases"].find { |c| c["x"] == 2_147_483_647 && c["y"] == 1 }
    refute_nil wrap_case
    assert_equal(-2_147_483_641, wrap_case["java_output"])
    assert_equal true, wrap_case["matched"]

    # Scenario 2: ordered ReentrantLock + AtomicLong balance conservation
    s2 = results.fetch("java_ordered_locks_and_atomic_conservation")[:report]
    assert_equal 0, s2["javac_exit_code"]
    assert_equal 0, s2["java_exit_code"]
    assert_equal true, s2["threads_completed_without_deadlock"]
    assert_equal 1500, s2["initial_total"]
    assert_equal 900, s2["final_acct_a"]
    assert_equal 600, s2["final_acct_b"]
    assert_equal 1500, s2["final_total"]
    assert_equal 0, s2["invariant_violations"]
    assert_equal true, s2["balance_conserved"]
    assert_equal true, s2["javap_reentrant_lock_verified"]
    assert_equal true, s2["javap_atomic_long_verified"]

    # Scenario 3: int32 overflow wraparound + Math.addExact + div/rem by zero
    s3 = results.fetch("java_int32_overflow_and_div_zero_counterexample")[:report]
    assert_equal(-2_147_483_648, s3["int32_max_plus_one_wrapped"])
    assert_equal true, s3["wrapped_is_negative"]
    assert_equal "ArithmeticException", s3["math_add_exact_exception"]
    assert_equal 300, s3["math_add_exact_safe_100_plus_200"]
    assert_equal(-3, s3["trunc_div_neg7_by_2"])
    assert_equal(-1, s3["trunc_rem_neg7_by_2"])
    assert_equal "ArithmeticException", s3["div_17_by_0_exception"]
    assert_equal "ArithmeticException", s3["rem_17_by_0_exception"]
    assert_equal true, s3.dig("javap_opcodes_verified", "iadd")
    assert_equal true, s3.dig("javap_opcodes_verified", "idiv")
    assert_equal true, s3.dig("javap_opcodes_verified", "irem")

    # Scenario 4: lock-order inversion wait-cycle deadlock witness (clean, non-hanging)
    s4 = results.fetch("java_synchronized_lock_cycle_deadlock_counterexample")[:report]
    assert_equal true, s4["clean_non_hanging_witness"]
    assert_equal true, s4["wait_cycle_detected"]
    assert_equal "lockA", s4.dig("wait_cycle_witness", "thread_1", "holds")
    assert_equal "lockB", s4.dig("wait_cycle_witness", "thread_1", "waits")
    assert_equal true, s4.dig("wait_cycle_witness", "thread_1", "trylock_timed_out")
    assert_equal "lockB", s4.dig("wait_cycle_witness", "thread_2", "holds")
    assert_equal "lockA", s4.dig("wait_cycle_witness", "thread_2", "waits")
    assert_equal true, s4.dig("wait_cycle_witness", "thread_2", "trylock_timed_out")
    assert_equal true, s4["javap_trylock_verified"]

    # Scenario 5: dynamic reflection & opaque JNI fail-closed
    s5 = results.fetch("java_reflection_and_opaque_jni_fail_closed")[:report]
    assert_equal true, s5["fail_closed"]
    assert_equal "unknown", s5["lean_verdict"]
    assert_equal false, s5["normative_approved"]
    assert_equal true, s5.dig("detected_boundaries", "uses_class_for_name")
    assert_equal true, s5.dig("detected_boundaries", "uses_method_invoke")
    assert_equal true, s5.dig("detected_boundaries", "has_opaque_jni_native_without_source")
    assert_equal true, s5["javap_class_for_name_detected"]
    assert_equal true, s5["javap_method_invoke_detected"]
    assert_equal true, s5["javap_native_jni_detected"]
    assert_equal "6", s5["live_reflection_probe_result"]
  end

  def test_tampered_lean_certificate_and_tampered_java_source_are_rejected
    cert_source = scenario_results.fetch("jvm_javac_javap_bytecode_refinement")[:certificate_source]
    tampered = cert_source.sub("Except.ok (52 : Int)", "Except.ok (999 : Int)")
    refute_equal cert_source, tampered

    Dir.mktmpdir("w227_tamper_") do |dir|
      res = RailsFormal::GenAudit.verify(dir, "tampered_java_cert.lean", tampered)
      assert_equal "unknown", res["status"]
      refute_equal "proved", res["status"]

      forbidden_src = "#{cert_source}\ntheorem bad : True := by sorry\n"
      forb_res = RailsFormal::JavaDeepVerification.verify_certificate(
        dir, "forbidden_java_cert.lean", forbidden_src, "bad"
      )
      assert_equal "unknown", forb_res["status"]
      assert_equal "forbidden_token_in_certificate", forb_res["reason"]

      tampered_java = RailsFormal::JavaDeepVerification::JAVA_SOURCE_ARITH_BRANCH.sub(
        "return scaled + 7;", "return scaled + 9;"
      )
      refute_equal RailsFormal::JavaDeepVerification::JAVA_SOURCE_ARITH_BRANCH, tampered_java
      out_dir = File.join(dir, "tampered_java_out")
      tampered_report = RailsFormal::JavaDeepVerification.run(
        { "scenario" => "jvm_javac_javap_bytecode_refinement", "java_source" => tampered_java },
        out_dir
      )
      assert_equal "unknown", tampered_report["status"]
      assert_equal false, tampered_report["checked"]
      assert_equal false, tampered_report["matches_canonical_lean_bytecode"]
      assert_equal false, tampered_report["all_live_cases_matched"]
      assert_equal true, tampered_report["fail_closed"]
    end
  end

  def test_zero_pii_or_user_home_paths_in_reports_stdout_stderr_and_certs
    home = Dir.home.to_s
    home_forward = home.tr("\\", "/")
    home_escaped = home.gsub("\\", "\\\\")

    scenario_results.each do |scenario, entry|
      refute entry[:report].key?("output_dir"), "#{scenario} must not emit output_dir path"
      [entry[:raw], entry[:stdout], entry[:stderr], entry[:certificate_source]].each do |text|
        refute_match EMAIL_PATTERN, text, "#{scenario} email leaked"
        refute_match BEARER_PATTERN, text, "#{scenario} bearer token leaked"
        refute_match USER_PATH_PATTERN, text, "#{scenario} Windows Users path leaked"
        refute_includes text, home, "#{scenario} home path leaked" unless home.empty?
        refute_includes text, home_forward, "#{scenario} forward home path leaked" unless home_forward.empty?
        refute_includes text, home_escaped, "#{scenario} escaped home path leaked" unless home_escaped.empty?
      end
    end
  end

  def test_cli_exit_codes_0_1_and_2
    ruby = RbConfig.ruby
    Dir.mktmpdir("w227_cli_codes_") do |dir|
      # Exit 2: wrong arg count
      stdout, _stderr, status = Open3.capture3(ruby, TOOL)
      assert_equal 2, status.exitstatus
      assert_equal "", stdout.strip

      # Exit 2: missing file
      _out_m, _err_m, status_m = Open3.capture3(ruby, TOOL, File.join(dir, "missing.json"), File.join(dir, "out_m"))
      assert_equal 2, status_m.exitstatus

      # Exit 2: invalid JSON
      bad_json = File.join(dir, "bad.json")
      File.binwrite(bad_json, "{not valid json")
      _out_b, _err_b, status_b = Open3.capture3(ruby, TOOL, bad_json, File.join(dir, "out_b"))
      assert_equal 2, status_b.exitstatus

      # Exit 2: unsupported scenario
      unsup = File.join(dir, "unsup.json")
      File.binwrite(unsup, JSON.generate("scenario" => "nonexistent_java_scenario"))
      _out_u, _err_u, status_u = Open3.capture3(ruby, TOOL, unsup, File.join(dir, "out_u"))
      assert_equal 2, status_u.exitstatus

      # Exit 0 (checked) and Exit 1 (refuted / unknown) already verified in scenario_results
      assert_equal 0, scenario_results.fetch("jvm_javac_javap_bytecode_refinement")[:exit_code]
      assert_equal 0, scenario_results.fetch("java_ordered_locks_and_atomic_conservation")[:exit_code]
      assert_equal 1, scenario_results.fetch("java_int32_overflow_and_div_zero_counterexample")[:exit_code]
      assert_equal 1, scenario_results.fetch("java_synchronized_lock_cycle_deadlock_counterexample")[:exit_code]
      assert_equal 1, scenario_results.fetch("java_reflection_and_opaque_jni_fail_closed")[:exit_code]
    end
  end
end
