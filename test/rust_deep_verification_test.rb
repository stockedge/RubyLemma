# frozen_string_literal: true

require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "stringio"
require "tmpdir"
require_relative "../lib/rails_formal/rust_deep_verification"
require_relative "../lib/rails_formal/gen_audit"

class RustDeepVerificationTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  TOOL = File.join(ROOT, "tools", "rust_deep_verification.rb")
  LEAN_FILE = File.join(ROOT, "Rails", "RustDeepVerification.lean")

  ALLOWED_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
  EMAIL_PATTERN = /[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}/
  BEARER_PATTERN = /\bBearer\s+[A-Za-z0-9._-]+/i
  USER_PATH_PATTERN = /[A-Za-z]:[\\\/]+Users[\\\/]+[^\\\/\s"'`]+/i
  POSIX_HOME_PATTERN = /\/(?:Users|home)\/[^\/\s"'`]+/

  EXPECTED_BOUNDARIES = {
    "user_paths_redacted" => true,
    "normative_approved" => false,
    "human_understanding_evaluation" => "not_run",
    "rustc_llvm_backend_tcb" => "unknown",
    "arbitrary_unsafe_rust_and_ffi" => "unknown",
    "whole_program_unconditional_decision" => "unknown"
  }.freeze

  SCENARIO_EXPECTATIONS = {
    "rust_safe_checked_option_result_and_arc_mutex" => {
      status: "checked",
      exit_code: 0,
      checked: true,
      refuted: false,
      concrete_theorem: "concreteRustSafeCheckedOptionResultAndArcMutex"
    },
    "rust_borrow_checker_rejects_e0382_and_e0499" => {
      status: "checked",
      exit_code: 0,
      checked: true,
      refuted: false,
      concrete_theorem: "concreteRustBorrowCheckerRejectsE0382AndE0499"
    },
    "rust_i32_wrapping_overflow_and_div_zero_counterexample" => {
      status: "refuted",
      exit_code: 1,
      checked: false,
      refuted: true,
      concrete_theorem: "concreteRustI32WrappingOverflowAndDivZeroCounterexample"
    },
    "rust_mutex_lock_cycle_deadlock_counterexample" => {
      status: "refuted",
      exit_code: 1,
      checked: false,
      refuted: true,
      concrete_theorem: "concreteRustMutexLockCycleDeadlockCounterexample"
    },
    "rust_unsafe_raw_ptr_and_opaque_ffi_fail_closed" => {
      status: "unknown",
      exit_code: 1,
      checked: false,
      refuted: false,
      concrete_theorem: "concreteRustUnsafeRawPtrAndOpaqueFfiFailClosed"
    }
  }.freeze

  def self.scenario_results
    @scenario_results ||= begin
      Dir.mktmpdir("w240_rust_suite_") do |tmp|
        SCENARIO_EXPECTATIONS.keys.to_h do |scenario|
          spec_path = File.join(tmp, "#{scenario}.json")
          out_dir = File.join(tmp, "out_#{scenario}")
          File.binwrite(spec_path, JSON.generate("scenario" => scenario))
          stdout, stderr, status = Open3.capture3(RbConfig.ruby, TOOL, spec_path, out_dir)
          report_path = File.join(out_dir, "report.json")
          raw = File.binread(report_path).force_encoding("UTF-8")
          cert_path = File.join(out_dir, RailsFormal::RustDeepVerification::CERT_FILENAME)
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

    RailsFormal::RustDeepVerification::LEAN_THEOREMS.each do |thm|
      assert_match(/^\s*theorem\s+#{Regexp.escape(thm)}\b/, source, "missing theorem #{thm}")
    end

    stdout, stderr, status = Open3.capture3("lean", LEAN_FILE)
    assert_equal 0, status.exitstatus, "lean exited non-zero: #{stdout} #{stderr}"
    assert_equal "", stdout.to_s.strip, "lean emitted warnings/stdout: #{stdout}"
    assert_equal "", stderr.to_s.strip, "lean emitted stderr: #{stderr}"

    Dir.mktmpdir("w240_axioms_") do |dir|
      probe = File.join(dir, "axioms_check.lean")
      prints = RailsFormal::RustDeepVerification::LEAN_THEOREMS.map do |thm|
        "#print axioms RustDeepVerification.#{thm}"
      end.join("\n")
      File.binwrite(probe, "#{source.rstrip}\n\n#{prints}\n")
      ax_out, ax_err, ax_st = Open3.capture3("lean", probe)
      assert_equal 0, ax_st.exitstatus, "axiom probe failed: #{ax_out} #{ax_err}"
      RailsFormal::RustDeepVerification::LEAN_THEOREMS.each do |thm|
        assert_includes ax_out, "'RustDeepVerification.#{thm}'"
      end
      ax_out.scan(/depends on axioms:\s*\[([^\]]*)\]/m).each do |match|
        axioms = match[0].split(",").map(&:strip).reject(&:empty?)
        extra = axioms - ALLOWED_AXIOMS
        assert_empty extra, "unexpected non-standard axioms: #{extra.inspect}"
      end
    end
  end

  def test_all_five_scenarios_execute_on_live_rustc_1_96
    results = scenario_results
    assert_equal SCENARIO_EXPECTATIONS.keys.sort, results.keys.sort

    SCENARIO_EXPECTATIONS.each do |scenario, expected|
      entry = results.fetch(scenario)
      report = entry[:report]

      assert_equal expected[:exit_code], entry[:exit_code], "#{scenario} CLI exit code"
      assert_equal "W240", report["work_id"]
      assert_equal scenario, report["scenario"]
      assert_equal expected[:status], report["status"], "#{scenario} status"
      assert_equal expected[:checked], report["checked"], "#{scenario} checked"
      assert_equal expected[:refuted], report["refuted"], "#{scenario} refuted"
      assert_equal true, report["proved"], "#{scenario} proved"

      runtime = report.fetch("runtime")
      assert_equal true, runtime["available"], "#{scenario} rustc available"
      assert_includes runtime["rustc_version"].to_s, "rustc 1.96."
      assert_equal true, runtime["rust_1_96"], "#{scenario} Rust 1.96 detected"

      EXPECTED_BOUNDARIES.each do |k, v|
        assert_equal v, report[k], "#{scenario} top-level boundary #{k}"
        assert_equal v, report.dig("boundaries", k), "#{scenario} nested boundary #{k}"
      end

      cert = report.fetch("certificate")
      assert_equal "proved", cert["status"], "#{scenario} cert status: #{cert['diagnostic']}"
      assert_equal RailsFormal::RustDeepVerification::CERT_FILENAME, cert["file"]
      assert_equal expected[:concrete_theorem], cert["concrete_theorem"]
      assert_equal 64, cert["sha256"].to_s.length
      assert_nil cert["diagnostic"], "#{scenario} proved cert must not have diagnostic"
      assert entry[:certificate_source].ascii_only?, "#{scenario} cert must be pure ASCII"
      assert_includes entry[:certificate_source], "theorem #{expected[:concrete_theorem]}"
      RailsFormal::RustDeepVerification::LEAN_THEOREMS.each do |thm|
        assert_includes entry[:certificate_source], "theorem #{thm}"
      end

      parsed_stdout = JSON.parse(entry[:stdout])
      assert_equal report["status"], parsed_stdout["status"]
    end

    # Scenario 1: checked_add/sub + Option/Result match + slice + 8-thread Arc<Mutex<Ledger>>
    s1 = results.fetch("rust_safe_checked_option_result_and_arc_mutex")[:report]
    assert_equal 0, s1["rustc_exit_code"]
    assert_equal 0, s1["run_exit_code"]
    assert_equal true, s1["checked_arithmetic_verified"]
    assert_equal true, s1["option_result_match_verified"]
    assert_equal true, s1["slice_bounds_check_verified"]
    assert_equal true, s1["arc_mutex_conservation_verified"]
    assert_equal 8, s1["thread_count"]
    assert_equal 50, s1["transfers_per_thread"]
    assert_equal 1500, s1["expected_total"]
    assert_equal 1500, s1["observed_total"]
    assert_equal 800, s1["final_acct_a"]
    assert_equal 700, s1["final_acct_b"]
    assert_equal 0, s1["invariant_violations"]

    # Scenario 2: real rustc borrow checker rejects E0382, E0499, E0502 & accepts sequential mut
    s2 = results.fetch("rust_borrow_checker_rejects_e0382_and_e0499")[:report]
    assert_equal true, s2["e0382_rejected"]
    assert_equal true, s2["e0499_rejected"]
    assert_equal true, s2["e0502_rejected"]
    assert_equal true, s2["sequential_mut_positive_control_passed"]
    assert_includes s2.dig("probes", "use_after_move_e0382", "error_codes"), "E0382"
    assert_includes s2.dig("probes", "double_mut_borrow_e0499", "error_codes"), "E0499"
    assert_includes s2.dig("probes", "shared_and_mut_borrow_e0502", "error_codes"), "E0502"
    assert_equal "22", s2.dig("probes", "sequential_mut_borrow_ok", "sequential_mut_result")

    # Scenario 3: i32::MAX.wrapping_add(1) overflow & checked_div(10, 0)
    s3 = results.fetch("rust_i32_wrapping_overflow_and_div_zero_counterexample")[:report]
    assert_equal 0, s3["rustc_exit_code"]
    assert_equal 0, s3["run_exit_code"]
    assert_equal(-2_147_483_648, s3["wrapped_max_plus_one"])
    assert_equal true, s3["wrapped_is_negative"]
    assert_equal "none", s3["checked_add_max_plus_one"]
    assert_equal 300, s3["checked_add_100_200"]
    assert_equal "none", s3["checked_div_10_0"]
    assert_equal "none", s3["checked_div_min_neg1"]
    assert_equal(-3, s3["checked_div_neg7_2"])

    # Scenario 4: Arc<Mutex> lock-cycle deadlock witness (try_lock, clean non-hanging)
    s4 = results.fetch("rust_mutex_lock_cycle_deadlock_counterexample")[:report]
    assert_equal 0, s4["rustc_exit_code"]
    assert_equal 0, s4["run_exit_code"]
    assert_equal true, s4["clean_non_hanging_witness"]
    assert_equal true, s4["wait_cycle_detected"]
    assert_equal "lockA", s4.dig("wait_cycle_witness", "thread_1", "holds")
    assert_equal "lockB", s4.dig("wait_cycle_witness", "thread_1", "waits")
    assert_equal true, s4.dig("wait_cycle_witness", "thread_1", "try_lock_would_block")
    assert_equal "lockB", s4.dig("wait_cycle_witness", "thread_2", "holds")
    assert_equal "lockA", s4.dig("wait_cycle_witness", "thread_2", "waits")
    assert_equal true, s4.dig("wait_cycle_witness", "thread_2", "try_lock_would_block")

    # Scenario 5: unsafe raw pointer deref & extern "C" FFI fail-closed
    s5 = results.fetch("rust_unsafe_raw_ptr_and_opaque_ffi_fail_closed")[:report]
    assert_equal true, s5["fail_closed"]
    assert_equal "unknown", s5["lean_verdict"]
    assert_equal false, s5["normative_approved"]
    assert_equal true, s5["rustc_metadata_compiled"]
    assert_equal true, s5.dig("detected_boundaries", "has_unsafe_block")
    assert_equal true, s5.dig("detected_boundaries", "has_raw_ptr_deref")
    assert_equal true, s5.dig("detected_boundaries", "has_opaque_c_abi_ffi")
  end

  def test_tampered_lean_certificate_and_tampered_rust_source_are_rejected
    cert_source = scenario_results.fetch("rust_safe_checked_option_result_and_arc_mutex")[:certificate_source]
    tampered = cert_source.sub("checkedAddI32 100 200 = some (300 : Int)", "checkedAddI32 100 200 = some (999 : Int)")
    refute_equal cert_source, tampered

    Dir.mktmpdir("w240_tamper_") do |dir|
      res = RailsFormal::GenAudit.verify(dir, "tampered_rust_cert.lean", tampered)
      assert_equal "unknown", res["status"]
      refute_equal "proved", res["status"]

      forbidden_src = "#{cert_source}\ntheorem bad : True := by sorry\n"
      forb_res = RailsFormal::RustDeepVerification.verify_certificate(
        dir, "forbidden_rust_cert.lean", forbidden_src, "bad"
      )
      assert_equal "unknown", forb_res["status"]
      assert_equal "forbidden_token_in_certificate", forb_res["reason"]

      missing_res = RailsFormal::RustDeepVerification.verify_certificate(
        dir, "missing_thm_cert.lean", "import Std\ntheorem unrelated : True := True.intro\n", "expectedThm"
      )
      assert_equal "unknown", missing_res["status"]
      assert_equal "missing_expected_theorem", missing_res["reason"]

      tampered_rust = RailsFormal::RustDeepVerification::RUST_SOURCE_SAFE_ALL.sub(
        "guard.acct_b += delta;", "guard.acct_b += delta + 1;"
      )
      refute_equal RailsFormal::RustDeepVerification::RUST_SOURCE_SAFE_ALL, tampered_rust
      out_dir = File.join(dir, "tampered_rust_out")
      tampered_report = RailsFormal::RustDeepVerification.analyze(
        { "scenario" => "rust_safe_checked_option_result_and_arc_mutex", "rust_source" => tampered_rust },
        out_dir
      )
      assert_equal "unknown", tampered_report["status"]
      assert_equal false, tampered_report["checked"]
      assert_equal false, tampered_report["arc_mutex_conservation_verified"]
      assert_equal true, tampered_report["fail_closed"]
    end
  end

  def test_zero_pii_or_user_home_paths_in_reports_stdout_stderr_and_certs
    home = Dir.home.to_s
    home_forward = home.tr("\\", "/")
    home_escaped = home.gsub("\\", "\\\\")

    scenario_results.each do |scenario, entry|
      refute entry[:report].key?("output_dir"), "#{scenario} must not emit output_dir path"
      refute entry[:report].dig("runtime")&.key?("rustc_path"), "#{scenario} must not emit rustc_path"
      [entry[:raw], entry[:stdout], entry[:stderr], entry[:certificate_source]].each do |text|
        refute_match EMAIL_PATTERN, text, "#{scenario} email leaked"
        refute_match BEARER_PATTERN, text, "#{scenario} bearer token leaked"
        refute_match USER_PATH_PATTERN, text, "#{scenario} Windows Users path leaked"
        refute_match POSIX_HOME_PATTERN, text, "#{scenario} POSIX home path leaked"
        refute_includes text, home, "#{scenario} home path leaked" unless home.empty?
        refute_includes text, home_forward, "#{scenario} forward home path leaked" unless home_forward.empty?
        refute_includes text, home_escaped, "#{scenario} escaped home path leaked" unless home_escaped.empty?
      end
    end
  end

  def test_cli_exit_codes_0_1_and_2
    ruby = RbConfig.ruby
    Dir.mktmpdir("w240_cli_codes_") do |dir|
      # Exit 2: wrong arg count via subprocess
      stdout, _stderr, status = Open3.capture3(ruby, TOOL)
      assert_equal 2, status.exitstatus
      assert_equal "", stdout.strip

      # Exit 2: missing file via RailsFormal::RustDeepVerification.cli
      out_io = StringIO.new
      err_io = StringIO.new
      rc_missing = RailsFormal::RustDeepVerification.cli(
        [File.join(dir, "missing.json"), File.join(dir, "out_m")],
        stdout: out_io, stderr: err_io
      )
      assert_equal 2, rc_missing
      assert_equal "invalid", JSON.parse(err_io.string)["status"]

      # Exit 2: invalid JSON
      bad_json = File.join(dir, "bad.json")
      File.binwrite(bad_json, "{not valid json")
      _out_b, _err_b, status_b = Open3.capture3(ruby, TOOL, bad_json, File.join(dir, "out_b"))
      assert_equal 2, status_b.exitstatus

      # Exit 2: unsupported scenario
      unsup = File.join(dir, "unsup.json")
      File.binwrite(unsup, JSON.generate("scenario" => "nonexistent_rust_scenario"))
      _out_u, _err_u, status_u = Open3.capture3(ruby, TOOL, unsup, File.join(dir, "out_u"))
      assert_equal 2, status_u.exitstatus

      # Exit 0 (checked) and Exit 1 (refuted / unknown) verified via live runs
      assert_equal 0, scenario_results.fetch("rust_safe_checked_option_result_and_arc_mutex")[:exit_code]
      assert_equal 0, scenario_results.fetch("rust_borrow_checker_rejects_e0382_and_e0499")[:exit_code]
      assert_equal 1, scenario_results.fetch("rust_i32_wrapping_overflow_and_div_zero_counterexample")[:exit_code]
      assert_equal 1, scenario_results.fetch("rust_mutex_lock_cycle_deadlock_counterexample")[:exit_code]
      assert_equal 1, scenario_results.fetch("rust_unsafe_raw_ptr_and_opaque_ffi_fail_closed")[:exit_code]
    end
  end

  def test_rustc_discovery_fallback_without_cargo_on_path_and_redaction
    original_path = ENV["PATH"]
    begin
      ENV["PATH"] = ""
      found = RailsFormal::RustDeepVerification.locate_rustc
      refute_nil found, "locate_rustc must fall back to ~/.cargo/bin when PATH is empty"
      toolchain = RailsFormal::RustDeepVerification.detect_rust_toolchain(found)
      assert_equal true, toolchain["available"]
      assert_includes toolchain["rustc_version"], "rustc 1.96."
      refute toolchain.key?("rustc_path")
      refute_includes JSON.generate(toolchain), Dir.home unless Dir.home.empty?
    ensure
      ENV["PATH"] = original_path
    end

    sample = 'C:\Users\alice\.cargo\bin\rustc.exe /home/bob/app alice@example.com Bearer secretToken123'
    redacted = RailsFormal::RustDeepVerification.redact(sample)
    refute_match USER_PATH_PATTERN, redacted
    refute_match POSIX_HOME_PATTERN, redacted
    refute_match EMAIL_PATTERN, redacted
    refute_match BEARER_PATTERN, redacted
  end
end
