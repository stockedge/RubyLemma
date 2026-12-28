# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "gen_audit"

module RailsFormal
  # W240: Rust 1.96.1 Deep Verification Stack.
  #
  # Compiles and executes real Rust 1.96.1 (`rustc`) binaries inside ephemeral
  # temporary directories (cleaned up in `ensure`) across five live scenarios,
  # cross-checking each scenario with a machine-checked Lean 4 certificate
  # verified through `RailsFormal::GenAudit.verify`:
  #
  #   1. rust_safe_checked_option_result_and_arc_mutex -> status: "checked", cert: "proved"
  #   2. rust_borrow_checker_rejects_e0382_and_e0499 -> status: "checked", cert: "proved"
  #   3. rust_i32_wrapping_overflow_and_div_zero_counterexample -> status: "refuted", cert: "proved"
  #   4. rust_mutex_lock_cycle_deadlock_counterexample -> status: "refuted", cert: "proved"
  #   5. rust_unsafe_raw_ptr_and_opaque_ffi_fail_closed -> status: "unknown", cert: "proved"
  #
  # Privacy and honesty invariants:
  #   - Locates `rustc` cleanly on Windows and Linux without ever emitting
  #     user-home paths or PII into any report JSON, stdout, stderr, or cert.
  #   - Always preserves honest boundaries (`user_paths_redacted: true`,
  #     `normative_approved: false`, `human_understanding_evaluation: "not_run"`,
  #     `rustc_llvm_backend_tcb: "unknown"`,
  #     `arbitrary_unsafe_rust_and_ffi: "unknown"`,
  #     `whole_program_unconditional_decision: "unknown"`).
  module RustDeepVerification
    SCHEMA_VERSION = 1
    KIND = "rails_formal_rust_deep_verification"
    WORK_ID = "W240"
    CERT_FILENAME = "rust_deep_verification_certificate.lean"

    SCENARIOS = %w[
      rust_safe_checked_option_result_and_arc_mutex
      rust_borrow_checker_rejects_e0382_and_e0499
      rust_i32_wrapping_overflow_and_div_zero_counterexample
      rust_mutex_lock_cycle_deadlock_counterexample
      rust_unsafe_raw_ptr_and_opaque_ffi_fail_closed
    ].freeze

    LEAN_THEOREMS = %w[
      ownership_use_after_move_and_mut_alias_rejected
      rust_i32_wrapping_overflow_vs_checked_add_exact
      rust_option_result_exhaustive_match_sound
      rust_arc_mutex_ordered_conservation_vs_deadlock_cycle
      rust_safe_slice_bounds_check_prevents_oob
      rust_unsafe_raw_ptr_or_opaque_ffi_fails_closed
    ].freeze

    CONCRETE_THEOREMS = {
      "rust_safe_checked_option_result_and_arc_mutex" => "concreteRustSafeCheckedOptionResultAndArcMutex",
      "rust_borrow_checker_rejects_e0382_and_e0499" => "concreteRustBorrowCheckerRejectsE0382AndE0499",
      "rust_i32_wrapping_overflow_and_div_zero_counterexample" => "concreteRustI32WrappingOverflowAndDivZeroCounterexample",
      "rust_mutex_lock_cycle_deadlock_counterexample" => "concreteRustMutexLockCycleDeadlockCounterexample",
      "rust_unsafe_raw_ptr_and_opaque_ffi_fail_closed" => "concreteRustUnsafeRawPtrAndOpaqueFfiFailClosed"
    }.freeze

    HONEST_BOUNDARIES = {
      "user_paths_redacted" => true,
      "normative_approved" => false,
      "human_understanding_evaluation" => "not_run",
      "rustc_llvm_backend_tcb" => "unknown",
      "arbitrary_unsafe_rust_and_ffi" => "unknown",
      "whole_program_unconditional_decision" => "unknown"
    }.freeze

    FORBIDDEN_CERTIFICATE_TOKENS =
      /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/.freeze

    I32_MIN = -2_147_483_648
    I32_MAX = 2_147_483_647

    RUST_SOURCE_SAFE_ALL = <<~RUST.freeze
      use std::sync::{Arc, Mutex};
      use std::thread;

      struct Ledger {
          acct_a: i64,
          acct_b: i64,
          violations: usize,
      }

      fn match_option_checked_add(oa: Option<i32>, ob: Option<i32>) -> Result<i32, &'static str> {
          let a = oa.ok_or("missing_lhs")?;
          let b = ob.ok_or("missing_rhs")?;
          match a.checked_add(b) {
              Some(sum) => Ok(sum),
              None => Err("i32_overflow"),
          }
      }

      fn main() {
          let add_ok = 100_i32.checked_add(200);
          let sub_ok = 500_i32.checked_sub(125);
          let add_ovf = i32::MAX.checked_add(1);
          let sub_ovf = i32::MIN.checked_sub(1);
          println!("checked_add_100_200={}", add_ok.map(|v| v.to_string()).unwrap_or_else(|| "none".to_string()));
          println!("checked_sub_500_125={}", sub_ok.map(|v| v.to_string()).unwrap_or_else(|| "none".to_string()));
          println!("checked_add_max_1={}", add_ovf.map(|v| v.to_string()).unwrap_or_else(|| "none".to_string()));
          println!("checked_sub_min_1={}", sub_ovf.map(|v| v.to_string()).unwrap_or_else(|| "none".to_string()));

          let r_ok = match_option_checked_add(Some(40), Some(2));
          let r_lhs = match_option_checked_add(None, Some(2));
          let r_rhs = match_option_checked_add(Some(40), None);
          let r_ovf = match_option_checked_add(Some(i32::MAX), Some(1));
          println!("match_ok={:?}", r_ok);
          println!("match_missing_lhs={:?}", r_lhs);
          println!("match_missing_rhs={:?}", r_rhs);
          println!("match_overflow={:?}", r_ovf);

          let data = [10_i32, 20, 30, 40, 50];
          let in_bounds = data.get(2).copied();
          let out_bounds = data.get(9).copied();
          let sub_ok_len = data.get(1..4).map(|s| s.len());
          let sub_bad_range = data.get(3..1).map(|s| s.len());
          let sub_oob_range = data.get(2..9).map(|s| s.len());
          println!("slice_get_2={}", in_bounds.map(|v| v.to_string()).unwrap_or_else(|| "none".to_string()));
          println!("slice_get_9={}", out_bounds.map(|v| v.to_string()).unwrap_or_else(|| "none".to_string()));
          println!("slice_range_1_4_len={}", sub_ok_len.map(|v| v.to_string()).unwrap_or_else(|| "none".to_string()));
          println!("slice_range_3_1={}", sub_bad_range.map(|v| v.to_string()).unwrap_or_else(|| "none".to_string()));
          println!("slice_range_2_9={}", sub_oob_range.map(|v| v.to_string()).unwrap_or_else(|| "none".to_string()));

          let initial_total: i64 = 1500;
          let ledger = Arc::new(Mutex::new(Ledger {
              acct_a: 1000,
              acct_b: 500,
              violations: 0,
          }));

          let mut handles = Vec::with_capacity(8);
          for tid in 0..8_usize {
              let shared = Arc::clone(&ledger);
              let delta: i64 = if tid % 2 == 0 { 3 } else { -2 };
              handles.push(thread::spawn(move || {
                  for _ in 0..50 {
                      let mut guard = shared.lock().expect("mutex not poisoned");
                      guard.acct_a -= delta;
                      guard.acct_b += delta;
                      if guard.acct_a + guard.acct_b != initial_total {
                          guard.violations += 1;
                      }
                  }
              }));
          }

          for h in handles {
              h.join().expect("worker thread joined cleanly");
          }

          let final_guard = ledger.lock().expect("final lock");
          let observed_total = final_guard.acct_a + final_guard.acct_b;
          println!("thread_count=8");
          println!("transfers_per_thread=50");
          println!("expected_total={}", initial_total);
          println!("observed_total={}", observed_total);
          println!("final_acct_a={}", final_guard.acct_a);
          println!("final_acct_b={}", final_guard.acct_b);
          println!("invariant_violations={}", final_guard.violations);
      }
    RUST

    RUST_SOURCE_E0382_USE_AFTER_MOVE = <<~RUST.freeze
      fn main() {
          let owned = String::from("ledger_entry");
          let moved_to = owned;
          println!("{} {}", owned, moved_to);
      }
    RUST

    RUST_SOURCE_E0499_DOUBLE_MUT_BORROW = <<~RUST.freeze
      fn main() {
          let mut balance = 100_i32;
          let r1 = &mut balance;
          let r2 = &mut balance;
          *r1 += 10;
          *r2 += 20;
          println!("{}", balance);
      }
    RUST

    RUST_SOURCE_E0502_SHARED_AND_MUT_BORROW = <<~RUST.freeze
      fn main() {
          let mut balance = 100_i32;
          let shared_ref = &balance;
          let mut_ref = &mut balance;
          *mut_ref += 5;
          println!("{}", shared_ref);
      }
    RUST

    RUST_SOURCE_SEQUENTIAL_MUT_BORROW_OK = <<~RUST.freeze
      fn main() {
          let mut balance = 10_i32;
          {
              let r1 = &mut balance;
              *r1 += 5;
          }
          {
              let r2 = &mut balance;
              *r2 += 7;
          }
          println!("sequential_mut_result={}", balance);
      }
    RUST

    RUST_SOURCE_OVERFLOW_AND_DIV_ZERO = <<~RUST.freeze
      fn main() {
          let wrapped = i32::MAX.wrapping_add(1);
          let checked_ovf = i32::MAX.checked_add(1);
          let checked_safe = 100_i32.checked_add(200);
          let div_zero = 10_i32.checked_div(0);
          let div_min_neg1 = i32::MIN.checked_div(-1);
          let div_trunc = (-7_i32).checked_div(2);

          println!("wrapped_max_plus_one={}", wrapped);
          println!("wrapped_is_negative={}", wrapped < 0);
          println!("checked_add_max_plus_one={}", checked_ovf.map(|v| v.to_string()).unwrap_or_else(|| "none".to_string()));
          println!("checked_add_100_200={}", checked_safe.map(|v| v.to_string()).unwrap_or_else(|| "none".to_string()));
          println!("checked_div_10_0={}", div_zero.map(|v| v.to_string()).unwrap_or_else(|| "none".to_string()));
          println!("checked_div_min_neg1={}", div_min_neg1.map(|v| v.to_string()).unwrap_or_else(|| "none".to_string()));
          println!("checked_div_neg7_2={}", div_trunc.map(|v| v.to_string()).unwrap_or_else(|| "none".to_string()));
      }
    RUST

    RUST_SOURCE_MUTEX_LOCK_CYCLE = <<~RUST.freeze
      use std::sync::{Arc, Barrier, Mutex, TryLockError};
      use std::thread;

      fn main() {
          let lock_a = Arc::new(Mutex::new(1_i32));
          let lock_b = Arc::new(Mutex::new(2_i32));
          let first_held = Arc::new(Barrier::new(2));
          let try_done = Arc::new(Barrier::new(2));

          let t1 = {
              let a = Arc::clone(&lock_a);
              let b = Arc::clone(&lock_b);
              let b1 = Arc::clone(&first_held);
              let b2 = Arc::clone(&try_done);
              thread::spawn(move || {
                  let _guard_a = a.lock().expect("lock_a acquired");
                  b1.wait();
                  let would_block = matches!(b.try_lock(), Err(TryLockError::WouldBlock));
                  b2.wait();
                  would_block
              })
          };

          let t2 = {
              let a = Arc::clone(&lock_a);
              let b = Arc::clone(&lock_b);
              let b1 = Arc::clone(&first_held);
              let b2 = Arc::clone(&try_done);
              thread::spawn(move || {
                  let _guard_b = b.lock().expect("lock_b acquired");
                  b1.wait();
                  let would_block = matches!(a.try_lock(), Err(TryLockError::WouldBlock));
                  b2.wait();
                  would_block
              })
          };

          let t1_blocked = t1.join().expect("t1 joined cleanly");
          let t2_blocked = t2.join().expect("t2 joined cleanly");
          let cycle = t1_blocked && t2_blocked;

          println!("clean_exit=true");
          println!("t1_holds=lockA");
          println!("t1_waits=lockB");
          println!("t2_holds=lockB");
          println!("t2_waits=lockA");
          println!("t1_would_block={}", t1_blocked);
          println!("t2_would_block={}", t2_blocked);
          println!("wait_cycle_detected={}", cycle);
      }
    RUST

    RUST_SOURCE_UNSAFE_AND_FFI = <<~RUST.freeze
      extern "C" {
          fn opaque_c_abi_transfer(x: i32) -> i32;
      }

      pub fn raw_ptr_and_ffi_boundary(ptr: *const i32) -> i32 {
          unsafe {
              let v = *ptr;
              opaque_c_abi_transfer(v)
          }
      }
    RUST

    module_function

    def analyze(spec, output_dir = nil)
      document = parse_spec(spec)
      raise ArgumentError, "spec must be a JSON object" unless document.is_a?(Hash)

      scenario = document["scenario"] || document[:scenario]
      unless scenario.is_a?(String) && SCENARIOS.include?(scenario)
        raise ArgumentError, "unsupported_scenario"
      end

      created_tmp = output_dir.nil?
      dir = output_dir || Dir.mktmpdir("w240_rust_out_")
      FileUtils.mkdir_p(dir)

      rustc_bin = locate_rustc
      toolchain = detect_rust_toolchain(rustc_bin)
      unless toolchain["available"]
        report = build_blocked_report(scenario, toolchain, "rustc_toolchain_missing")
        write_report(dir, report) unless created_tmp
        return report
      end

      scenario_data =
        case scenario
        when "rust_safe_checked_option_result_and_arc_mutex"
          run_safe_checked_option_result_and_arc_mutex(document, rustc_bin)
        when "rust_borrow_checker_rejects_e0382_and_e0499"
          run_borrow_checker_rejects_e0382_and_e0499(document, rustc_bin)
        when "rust_i32_wrapping_overflow_and_div_zero_counterexample"
          run_i32_wrapping_overflow_and_div_zero_counterexample(document, rustc_bin)
        when "rust_mutex_lock_cycle_deadlock_counterexample"
          run_mutex_lock_cycle_deadlock_counterexample(document, rustc_bin)
        when "rust_unsafe_raw_ptr_and_opaque_ffi_fail_closed"
          run_unsafe_raw_ptr_and_opaque_ffi_fail_closed(document, rustc_bin)
        else
          raise ArgumentError, "unsupported_scenario"
        end

      base_report = {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "work_id" => WORK_ID,
        "scenario" => scenario,
        "runtime" => toolchain,
        "lean_theorems" => LEAN_THEOREMS.dup,
        "boundaries" => HONEST_BOUNDARIES.dup
      }.merge(HONEST_BOUNDARIES).merge(scenario_data)

      concrete_theorem = CONCRETE_THEOREMS.fetch(scenario)
      cert_source = certificate_lean(scenario, base_report)
      certificate = verify_certificate(dir, CERT_FILENAME, cert_source, concrete_theorem)
      base_report["certificate"] = certificate

      finalize_report!(base_report)
      sanitized = sanitize_value(base_report)
      write_report(dir, sanitized) unless created_tmp
      sanitized
    ensure
      FileUtils.rm_rf(dir) if created_tmp && dir && File.directory?(dir)
    end

    def run(spec, output_dir = nil)
      analyze(spec, output_dir)
    end

    def verify(spec, output_dir = nil)
      analyze(spec, output_dir)
    end

    def cli(argv, stdout: $stdout, stderr: $stderr)
      args = Array(argv)
      if args.length != 2
        stderr.puts "usage: ruby tools/rust_deep_verification.rb <scenario_json> <output_dir>"
        return 2
      end

      scenario_path, output_dir = args
      unless File.file?(scenario_path)
        stderr.puts JSON.generate(
          HONEST_BOUNDARIES.merge("status" => "invalid", "reason" => "scenario_json_not_found")
        )
        return 2
      end

      begin
        spec = JSON.parse(File.binread(scenario_path))
        raise ArgumentError, "spec must be a JSON object" unless spec.is_a?(Hash)
      rescue StandardError
        stderr.puts JSON.generate(
          HONEST_BOUNDARIES.merge("status" => "invalid", "reason" => "invalid_scenario_json")
        )
        return 2
      end

      begin
        report = analyze(spec, output_dir)
      rescue ArgumentError => e
        stderr.puts JSON.generate(
          HONEST_BOUNDARIES.merge("status" => "invalid", "reason" => redact(e.message))
        )
        return 2
      rescue StandardError => e
        stderr.puts JSON.generate(
          HONEST_BOUNDARIES.merge("status" => "unknown", "reason" => "tool_error_#{e.class.name}")
        )
        return 1
      end

      stdout.puts JSON.generate(report)
      certificate_proved = report.dig("certificate", "status") == "proved"
      report["status"] == "checked" && report["checked"] == true && certificate_proved ? 0 : 1
    end

    def parse_spec(spec)
      return spec unless spec.is_a?(String)

      text = File.file?(spec) ? File.binread(spec) : spec
      JSON.parse(text)
    end

    def write_report(output_dir, report)
      FileUtils.mkdir_p(output_dir)
      json = JSON.pretty_generate(report)
      File.binwrite(File.join(output_dir, "report.json"), json)
      File.binwrite(File.join(output_dir, "rust_deep_verification_result.json"), json)
    end

    def build_blocked_report(scenario, toolchain, reason)
      sanitize_value(
        {
          "schema_version" => SCHEMA_VERSION,
          "kind" => KIND,
          "work_id" => WORK_ID,
          "scenario" => scenario,
          "status" => "blocked",
          "model_status" => "blocked",
          "checked" => false,
          "refuted" => false,
          "counterexample" => false,
          "proved" => false,
          "fail_closed" => true,
          "reason" => reason,
          "runtime" => toolchain,
          "lean_theorems" => LEAN_THEOREMS.dup,
          "boundaries" => HONEST_BOUNDARIES.dup,
          "certificate" => {
            "file" => CERT_FILENAME,
            "status" => "blocked",
            "reason" => reason
          }
        }.merge(HONEST_BOUNDARIES)
      )
    end

    def finalize_report!(report)
      model_status = report["status"]
      cert_status = report.dig("certificate", "status")

      report["model_status"] = model_status
      if report["scenario"] == "rust_unsafe_raw_ptr_and_opaque_ffi_fail_closed"
        report["status"] = "unknown"
        report["fail_closed"] = true
      elsif model_status == "unknown"
        report["status"] = "unknown"
      elsif cert_status == "proved"
        report["status"] = model_status
      elsif cert_status == "blocked"
        report["status"] = "blocked"
      else
        report["status"] = "unknown"
      end

      report["checked"] = (report["status"] == "checked")
      report["refuted"] = (report["status"] == "refuted")
      report["counterexample"] = report["refuted"]
      report["proved"] = (cert_status == "proved")
      report["boundaries"] = HONEST_BOUNDARIES.dup
      HONEST_BOUNDARIES.each { |k, v| report[k] = v }
    end

    # ------------------------------------------------------------------
    # Cross-platform `rustc` discovery (Windows + Linux, zero path leaks)
    # ------------------------------------------------------------------

    def windows_host?
      RbConfig::CONFIG["host_os"].to_s.match?(/mswin|mingw|cygwin/i)
    end

    def locate_rustc
      names = windows_host? ? ["rustc.exe", "rustc"] : ["rustc"]
      ENV.fetch("PATH", "").split(File::PATH_SEPARATOR).each do |entry|
        next if entry.nil? || entry.empty?

        names.each do |name|
          candidate = File.join(entry, name)
          return candidate if File.file?(candidate) && File.executable?(candidate)
        end
      end

      home = begin
        Dir.home
      rescue ArgumentError
        ""
      end
      unless home.empty?
        cargo_bin = File.join(home, ".cargo", "bin")
        names.each do |name|
          candidate = File.join(cargo_bin, name)
          return candidate if File.file?(candidate) && File.executable?(candidate)
        end
      end

      nil
    end

    def detect_rust_toolchain(rustc_bin)
      return {
        "available" => false,
        "rustc_version" => "unavailable",
        "rust_1_96" => false,
        "target_host" => redact(RbConfig::CONFIG["host_os"].to_s)
      } unless rustc_bin

      out, err, st = capture_cmd(rustc_bin, "--version")
      version_line = first_nonempty_line(out, err)
      available = st&.success? == true && !version_line.empty?
      {
        "available" => available,
        "rustc_version" => redact(version_line),
        "rust_1_96" => version_line.include?("1.96."),
        "target_host" => redact(RbConfig::CONFIG["host_os"].to_s)
      }
    end

    def capture_cmd(*cmd, chdir: nil)
      opts = {}
      opts[:chdir] = chdir if chdir
      out, err, status = Open3.capture3(*cmd, **opts)
      [out.to_s.dup.force_encoding("UTF-8").scrub,
       err.to_s.dup.force_encoding("UTF-8").scrub,
       status]
    rescue Errno::ENOENT, SystemCallError => e
      ["", e.message, nil]
    end

    def first_nonempty_line(*texts)
      texts.join("\n").lines.map(&:strip).find { |l| !l.empty? }.to_s
    end

    def compile_and_run_rust(rustc_bin, stem, source)
      Dir.mktmpdir("w240_rust_probe_") do |dir|
        src_name = "#{stem}.rs"
        bin_name = windows_host? ? "#{stem}.exe" : stem
        src_path = File.join(dir, src_name)
        bin_path = File.join(dir, bin_name)
        File.binwrite(src_path, source)

        c_out, c_err, c_st = capture_cmd(
          rustc_bin, "--edition=2021", "--error-format=short", src_name, "-o", bin_name,
          chdir: dir
        )
        unless c_st&.success?
          return yield(
            "compiled" => false,
            "rustc_exit_code" => c_st ? c_st.exitstatus : -1,
            "rustc_stdout" => redact(c_out.strip),
            "rustc_stderr" => redact(c_err.strip),
            "source_sha256" => Digest::SHA256.hexdigest(source)
          )
        end

        r_out, r_err, r_st = capture_cmd(bin_path, chdir: dir)
        yield(
          "compiled" => true,
          "rustc_exit_code" => c_st.exitstatus,
          "rustc_stdout" => redact(c_out.strip),
          "rustc_stderr" => redact(c_err.strip),
          "run_exit_code" => r_st ? r_st.exitstatus : -1,
          "run_stdout" => redact(r_out),
          "run_stderr" => redact(r_err.strip),
          "source_sha256" => Digest::SHA256.hexdigest(source),
          "binary_sha256" => File.file?(bin_path) ? Digest::SHA256.hexdigest(File.binread(bin_path)) : nil
        )
      end
    end

    def check_rust_metadata(rustc_bin, stem, source, crate_type: "bin")
      Dir.mktmpdir("w240_rust_check_") do |dir|
        src_name = "#{stem}.rs"
        File.binwrite(File.join(dir, src_name), source)

        cmd = [
          rustc_bin,
          "--edition=2021",
          "--crate-type=#{crate_type}",
          "--emit=metadata",
          "--error-format=short",
          "--out-dir", ".",
          src_name
        ]
        c_out, c_err, c_st = capture_cmd(*cmd, chdir: dir)
        combined = "#{c_out}\n#{c_err}".strip
        error_codes = combined.scan(/error\[(E\d{4})\]/).flatten.uniq.sort
        {
          "compiled" => c_st&.success? == true,
          "rustc_exit_code" => c_st ? c_st.exitstatus : -1,
          "error_codes" => error_codes,
          "diagnostic" => redact(combined)[0, 1200],
          "source_sha256" => Digest::SHA256.hexdigest(source)
        }
      end
    end

    def parse_kv_lines(stdout)
      stdout.to_s.lines.each_with_object({}) do |line, acc|
        stripped = line.strip
        next unless stripped.include?("=")

        key, value = stripped.split("=", 2)
        acc[key.strip] = value.strip
      end
    end

    # ------------------------------------------------------------------
    # Scenario 1: checked_add/sub + Option/Result match + slice + Arc<Mutex>
    # ------------------------------------------------------------------

    def run_safe_checked_option_result_and_arc_mutex(spec, rustc_bin)
      source = spec["rust_source"] || RUST_SOURCE_SAFE_ALL
      compile_and_run_rust(rustc_bin, "safe_ledger", source) do |exec|
        unless exec["compiled"] && exec["run_exit_code"] == 0
          return {
            "status" => "unknown",
            "checked" => false,
            "refuted" => false,
            "fail_closed" => true,
            "reason" => "rustc_compile_or_run_failed",
            "compile" => exec
          }
        end

        kv = parse_kv_lines(exec["run_stdout"])
        checked_ok =
          kv["checked_add_100_200"] == "300" &&
          kv["checked_sub_500_125"] == "375" &&
          kv["checked_add_max_1"] == "none" &&
          kv["checked_sub_min_1"] == "none"

        match_ok =
          kv["match_ok"] == "Ok(42)" &&
          kv["match_missing_lhs"] == 'Err("missing_lhs")' &&
          kv["match_missing_rhs"] == 'Err("missing_rhs")' &&
          kv["match_overflow"] == 'Err("i32_overflow")'

        slice_ok =
          kv["slice_get_2"] == "30" &&
          kv["slice_get_9"] == "none" &&
          kv["slice_range_1_4_len"] == "3" &&
          kv["slice_range_3_1"] == "none" &&
          kv["slice_range_2_9"] == "none"

        thread_count = Integer(kv.fetch("thread_count", "0"))
        transfers_per_thread = Integer(kv.fetch("transfers_per_thread", "0"))
        expected_total = Integer(kv.fetch("expected_total", "0"))
        observed_total = Integer(kv.fetch("observed_total", "-1"))
        final_a = Integer(kv.fetch("final_acct_a", "0"))
        final_b = Integer(kv.fetch("final_acct_b", "0"))
        violations = Integer(kv.fetch("invariant_violations", "-1"))

        mutex_ok =
          thread_count == 8 &&
          transfers_per_thread == 50 &&
          expected_total == 1500 &&
          observed_total == 1500 &&
          final_a == 800 &&
          final_b == 700 &&
          violations == 0

        all_ok = checked_ok && match_ok && slice_ok && mutex_ok

        {
          "status" => all_ok ? "checked" : "unknown",
          "checked" => all_ok,
          "refuted" => false,
          "fail_closed" => !all_ok,
          "rustc_exit_code" => exec["rustc_exit_code"],
          "run_exit_code" => exec["run_exit_code"],
          "source_sha256" => exec["source_sha256"],
          "binary_sha256" => exec["binary_sha256"],
          "checked_arithmetic_verified" => checked_ok,
          "option_result_match_verified" => match_ok,
          "slice_bounds_check_verified" => slice_ok,
          "arc_mutex_conservation_verified" => mutex_ok,
          "thread_count" => thread_count,
          "transfers_per_thread" => transfers_per_thread,
          "expected_total" => expected_total,
          "observed_total" => observed_total,
          "final_acct_a" => final_a,
          "final_acct_b" => final_b,
          "invariant_violations" => violations,
          "observations" => kv
        }
      end
    end

    # ------------------------------------------------------------------
    # Scenario 2: Real `rustc` borrow checker rejects E0382 & E0499 (& E0502)
    # ------------------------------------------------------------------

    def run_borrow_checker_rejects_e0382_and_e0499(_spec, rustc_bin)
      e0382 = check_rust_metadata(rustc_bin, "e0382_use_after_move", RUST_SOURCE_E0382_USE_AFTER_MOVE)
      e0499 = check_rust_metadata(rustc_bin, "e0499_double_mut_borrow", RUST_SOURCE_E0499_DOUBLE_MUT_BORROW)
      e0502 = check_rust_metadata(rustc_bin, "e0502_shared_and_mut_borrow", RUST_SOURCE_E0502_SHARED_AND_MUT_BORROW)

      seq_ok = compile_and_run_rust(rustc_bin, "sequential_mut_ok", RUST_SOURCE_SEQUENTIAL_MUT_BORROW_OK) do |exec|
        kv = exec["compiled"] ? parse_kv_lines(exec["run_stdout"]) : {}
        {
          "compiled" => exec["compiled"],
          "run_exit_code" => exec["run_exit_code"],
          "sequential_mut_result" => kv["sequential_mut_result"]
        }
      end

      e0382_rejected = !e0382["compiled"] && e0382["error_codes"].include?("E0382")
      e0499_rejected = !e0499["compiled"] && e0499["error_codes"].include?("E0499")
      e0502_rejected = !e0502["compiled"] && e0502["error_codes"].include?("E0502")
      positive_control_ok = seq_ok["compiled"] && seq_ok["run_exit_code"] == 0 && seq_ok["sequential_mut_result"] == "22"

      all_ok = e0382_rejected && e0499_rejected && e0502_rejected && positive_control_ok

      {
        "status" => all_ok ? "checked" : "unknown",
        "checked" => all_ok,
        "refuted" => false,
        "fail_closed" => !all_ok,
        "e0382_rejected" => e0382_rejected,
        "e0499_rejected" => e0499_rejected,
        "e0502_rejected" => e0502_rejected,
        "sequential_mut_positive_control_passed" => positive_control_ok,
        "probes" => {
          "use_after_move_e0382" => e0382,
          "double_mut_borrow_e0499" => e0499,
          "shared_and_mut_borrow_e0502" => e0502,
          "sequential_mut_borrow_ok" => seq_ok
        }
      }
    end

    # ------------------------------------------------------------------
    # Scenario 3: i32::MAX.wrapping_add(1) overflow & checked_div(10, 0)
    # ------------------------------------------------------------------

    def run_i32_wrapping_overflow_and_div_zero_counterexample(_spec, rustc_bin)
      compile_and_run_rust(rustc_bin, "i32_overflow_div_zero", RUST_SOURCE_OVERFLOW_AND_DIV_ZERO) do |exec|
        unless exec["compiled"] && exec["run_exit_code"] == 0
          return {
            "status" => "unknown",
            "checked" => false,
            "refuted" => false,
            "fail_closed" => true,
            "reason" => "rustc_compile_or_run_failed",
            "compile" => exec
          }
        end

        kv = parse_kv_lines(exec["run_stdout"])
        wrapped = Integer(kv.fetch("wrapped_max_plus_one", "0"))
        wrapped_negative = (kv["wrapped_is_negative"] == "true")
        checked_ovf = kv["checked_add_max_plus_one"]
        checked_safe = Integer(kv.fetch("checked_add_100_200", "0"))
        div_zero = kv["checked_div_10_0"]
        div_min_neg1 = kv["checked_div_min_neg1"]
        div_trunc = Integer(kv.fetch("checked_div_neg7_2", "0"))

        reproduced =
          wrapped == I32_MIN &&
          wrapped_negative &&
          checked_ovf == "none" &&
          checked_safe == 300 &&
          div_zero == "none" &&
          div_min_neg1 == "none" &&
          div_trunc == -3

        {
          "status" => reproduced ? "refuted" : "unknown",
          "checked" => false,
          "refuted" => reproduced,
          "counterexample" => reproduced,
          "fail_closed" => !reproduced,
          "refuted_claim" => "rust_i32_wrapping_add_never_wraps_negative_and_division_never_fails",
          "rustc_exit_code" => exec["rustc_exit_code"],
          "run_exit_code" => exec["run_exit_code"],
          "source_sha256" => exec["source_sha256"],
          "binary_sha256" => exec["binary_sha256"],
          "wrapped_max_plus_one" => wrapped,
          "wrapped_is_negative" => wrapped_negative,
          "checked_add_max_plus_one" => checked_ovf,
          "checked_add_100_200" => checked_safe,
          "checked_div_10_0" => div_zero,
          "checked_div_min_neg1" => div_min_neg1,
          "checked_div_neg7_2" => div_trunc
        }
      end
    end

    # ------------------------------------------------------------------
    # Scenario 4: Arc<Mutex> lock-cycle deadlock witness (try_lock, no hang)
    # ------------------------------------------------------------------

    def run_mutex_lock_cycle_deadlock_counterexample(_spec, rustc_bin)
      compile_and_run_rust(rustc_bin, "mutex_lock_cycle", RUST_SOURCE_MUTEX_LOCK_CYCLE) do |exec|
        unless exec["compiled"] && exec["run_exit_code"] == 0
          return {
            "status" => "unknown",
            "checked" => false,
            "refuted" => false,
            "fail_closed" => true,
            "reason" => "rustc_compile_or_run_failed",
            "compile" => exec
          }
        end

        kv = parse_kv_lines(exec["run_stdout"])
        clean_exit = (kv["clean_exit"] == "true")
        t1_holds = kv["t1_holds"].to_s
        t1_waits = kv["t1_waits"].to_s
        t2_holds = kv["t2_holds"].to_s
        t2_waits = kv["t2_waits"].to_s
        t1_would_block = (kv["t1_would_block"] == "true")
        t2_would_block = (kv["t2_would_block"] == "true")
        wait_cycle = (kv["wait_cycle_detected"] == "true") &&
                     (t1_holds == t2_waits) &&
                     (t2_holds == t1_waits) &&
                     (t1_holds != t2_holds)

        reproduced = clean_exit && t1_would_block && t2_would_block && wait_cycle

        {
          "status" => reproduced ? "refuted" : "unknown",
          "checked" => false,
          "refuted" => reproduced,
          "counterexample" => reproduced,
          "fail_closed" => !reproduced,
          "refuted_claim" => "inverted_two_thread_arc_mutex_acquisition_is_deadlock_free",
          "rustc_exit_code" => exec["rustc_exit_code"],
          "run_exit_code" => exec["run_exit_code"],
          "source_sha256" => exec["source_sha256"],
          "binary_sha256" => exec["binary_sha256"],
          "clean_non_hanging_witness" => clean_exit,
          "wait_cycle_detected" => wait_cycle,
          "wait_cycle_witness" => {
            "thread_1" => { "holds" => t1_holds, "waits" => t1_waits, "try_lock_would_block" => t1_would_block },
            "thread_2" => { "holds" => t2_holds, "waits" => t2_waits, "try_lock_would_block" => t2_would_block }
          }
        }
      end
    end

    # ------------------------------------------------------------------
    # Scenario 5: Static unsafe raw pointer + extern "C" FFI fail-closed
    # ------------------------------------------------------------------

    def run_unsafe_raw_ptr_and_opaque_ffi_fail_closed(spec, rustc_bin)
      source = spec["rust_source"] || RUST_SOURCE_UNSAFE_AND_FFI
      has_unsafe_block = source.match?(/\bunsafe\s*\{/)
      has_raw_ptr_type = source.match?(/\*(?:const|mut)\b/)
      has_raw_ptr_deref = has_unsafe_block && (has_raw_ptr_type || source.match?(/\*\s*[A-Za-z_][A-Za-z0-9_]*/))
      has_extern_c_ffi = source.match?(/\bextern\s+"C"/)

      meta = check_rust_metadata(rustc_bin, "unsafe_ffi_boundary", source, crate_type: "lib")

      {
        "status" => "unknown",
        "checked" => false,
        "refuted" => false,
        "counterexample" => false,
        "fail_closed" => true,
        "lean_verdict" => "unknown",
        "reason" => "unsafe_raw_pointer_or_opaque_extern_c_ffi_boundary",
        "source_sha256" => meta["source_sha256"],
        "rustc_metadata_compiled" => meta["compiled"],
        "rustc_exit_code" => meta["rustc_exit_code"],
        "detected_boundaries" => {
          "has_unsafe_block" => has_unsafe_block,
          "has_raw_ptr_deref" => has_raw_ptr_deref,
          "has_opaque_c_abi_ffi" => has_extern_c_ffi
        }
      }
    end

    # ------------------------------------------------------------------
    # Lean 4 certificate generation & verification via GenAudit.verify
    # ------------------------------------------------------------------

    def base_lean
      @base_lean ||= File.read(
        File.expand_path("../../Rails/RustDeepVerification.lean", __dir__),
        encoding: "UTF-8"
      )
    end

    def certificate_lean(scenario, report)
      body =
        case scenario
        when "rust_safe_checked_option_result_and_arc_mutex"
          lean_cert_safe_all(report)
        when "rust_borrow_checker_rejects_e0382_and_e0499"
          lean_cert_borrow_checker(report)
        when "rust_i32_wrapping_overflow_and_div_zero_counterexample"
          lean_cert_overflow_div_zero(report)
        when "rust_mutex_lock_cycle_deadlock_counterexample"
          lean_cert_mutex_lock_cycle(report)
        when "rust_unsafe_raw_ptr_and_opaque_ffi_fail_closed"
          lean_cert_unsafe_ffi_fail_closed(report)
        else
          raise ArgumentError, "unsupported_scenario"
        end
      "#{base_lean.rstrip}\n\nopen RustDeepVerification\n\n#{body.rstrip}\n"
    end

    def lean_cert_safe_all(report)
      expected_total = Integer(report["expected_total"] || 1500)
      final_a = Integer(report["final_acct_a"] || 800)
      final_b = Integer(report["final_acct_b"] || 700)
      <<~LEAN
        def observedInitialLedger : MutexLedger :=
          { acctA := (1000 : Int), acctB := (500 : Int) }

        def observedThreadNetTransfers : List Int :=
          [(150 : Int), (-100 : Int), (150 : Int), (-100 : Int),
           (150 : Int), (-100 : Int), (150 : Int), (-100 : Int)]

        def observedSlice : List Int :=
          [(10 : Int), (20 : Int), (30 : Int), (40 : Int), (50 : Int)]

        theorem concreteRustSafeCheckedOptionResultAndArcMutex :
            checkedAddI32 100 200 = some (300 : Int) /\\
            checkedSubI32 500 125 = some (375 : Int) /\\
            matchOptionCheckedAdd (some 40) (some 2) = RustResult.ok (42 : Int) /\\
            matchOptionCheckedAdd none (some 2) = RustResult.err "missing_lhs" /\\
            matchOptionCheckedAdd (some i32Max) (some 1) = RustResult.err "i32_overflow" /\\
            sliceGet observedSlice 2 = SliceAccessResult.ok (30 : Int) /\\
            sliceGet observedSlice 9 = SliceAccessResult.outOfBounds /\\
            sliceRange observedSlice 3 1 = SliceAccessResult.outOfBounds /\\
            (applyTransfers observedInitialLedger observedThreadNetTransfers).acctA = #{lean_int(final_a)} /\\
            (applyTransfers observedInitialLedger observedThreadNetTransfers).acctB = #{lean_int(final_b)} /\\
            ledgerSum (applyTransfers observedInitialLedger observedThreadNetTransfers) =
              #{lean_int(expected_total)} := by
          have h2 := rust_i32_wrapping_overflow_vs_checked_add_exact
          have h3 := rust_option_result_exhaustive_match_sound
          have h4 := rust_arc_mutex_ordered_conservation_vs_deadlock_cycle
          have h5 := rust_safe_slice_bounds_check_prevents_oob observedSlice
          have hadd : checkedAddI32 100 200 = some (300 : Int) :=
            (h2.2.2.2.2.2.2.2.1 100 200 (And.intro (by decide) (by decide))).1
          have hcons : ledgerSum (applyTransfers observedInitialLedger observedThreadNetTransfers) =
              ledgerSum observedInitialLedger :=
            h4.1 observedInitialLedger observedThreadNetTransfers
          have hoob : sliceGet observedSlice 9 = SliceAccessResult.outOfBounds :=
            h5.1 9 (by decide)
          have hbadRange : sliceRange observedSlice 3 1 = SliceAccessResult.outOfBounds :=
            h5.2.2.1 3 1 (Or.inl (by decide))
          refine And.intro hadd ?_
          refine And.intro (by decide) ?_
          refine And.intro h3.2.2.2.2.2.2.1 ?_
          refine And.intro (h3.2.2.1 (some 2)) ?_
          refine And.intro h3.2.2.2.2.2.2.2 ?_
          refine And.intro (by decide) ?_
          refine And.intro hoob ?_
          refine And.intro hbadRange ?_
          refine And.intro (by decide) ?_
          refine And.intro (by decide) ?_
          exact hcons
      LEAN
    end

    def lean_cert_borrow_checker(_report)
      <<~LEAN
        theorem concreteRustBorrowCheckerRejectsE0382AndE0499 :
            runBorrowProgram PlaceState.owned [BorrowOp.doMove, BorrowOp.doRead] =
              Except.error BorrowError.useAfterMove /\\
            runBorrowProgram PlaceState.owned [BorrowOp.doMutBorrow, BorrowOp.doMutBorrow] =
              Except.error BorrowError.mutAliasViolation /\\
            acquireMutBorrow (PlaceState.sharedBorrowed 1) =
              Except.error BorrowError.mutAliasViolation /\\
            runBorrowProgram PlaceState.owned
              [BorrowOp.doMutBorrow, BorrowOp.doReleaseMut, BorrowOp.doMutBorrow, BorrowOp.doReleaseMut] =
              Except.ok PlaceState.owned := by
          have h := ownership_use_after_move_and_mut_alias_rejected
          exact And.intro h.2.2.2.2.2.1
            (And.intro h.2.2.2.2.2.2.1
              (And.intro (h.2.2.2.2.2.2.2.1 1) h.2.2.2.2.2.2.2.2.2))
      LEAN
    end

    def lean_cert_overflow_div_zero(_report)
      <<~LEAN
        theorem concreteRustI32WrappingOverflowAndDivZeroCounterexample :
            wrappingAddI32 i32Max 1 = (-2147483648 : Int) /\\
            wrappingAddI32 i32Max 1 < (0 : Int) /\\
            checkedAddI32 i32Max 1 = none /\\
            checkedDivI32 10 0 = none /\\
            checkedDivI32 i32Min (-1) = none := by
          have h := rust_i32_wrapping_overflow_vs_checked_add_exact
          exact And.intro h.1
            (And.intro h.2.1
              (And.intro h.2.2.1
                (And.intro h.2.2.2.1 h.2.2.2.2.1)))
      LEAN
    end

    def lean_cert_mutex_lock_cycle(_report)
      <<~LEAN
        theorem concreteRustMutexLockCycleDeadlockCounterexample :
            hasMutexWaitCycle (reachMutexContention invertedLockCyclePlan) = true /\\
            classifyMutexLockPlan invertedLockCyclePlan = MutexLockVerdict.refuted := by
          have h := rust_arc_mutex_ordered_conservation_vs_deadlock_cycle
          exact And.intro h.2.2.1 h.2.2.2
      LEAN
    end

    def lean_cert_unsafe_ffi_fail_closed(report)
      det = report["detected_boundaries"] || {}
      raw_ptr = det["has_raw_ptr_deref"] == true
      ffi = det["has_opaque_c_abi_ffi"] == true
      tcb = !(raw_ptr || ffi)
      proof_disj =
        if raw_ptr
          "Or.inl rfl"
        elsif ffi
          "Or.inr (Or.inl rfl)"
        else
          "Or.inr (Or.inr rfl)"
        end
      <<~LEAN
        def observedRustScopeQuery : RustScopeQuery :=
          { hasRawPtrDeref := #{raw_ptr},
            hasOpaqueCAbiFfi := #{ffi},
            requiresCompilerBackendTcb := #{tcb} }

        theorem concreteRustUnsafeRawPtrAndOpaqueFfiFailClosed :
            (classifyRustScope observedRustScopeQuery).verdict = RustVerifyVerdict.unknown /\\
            (classifyRustScope observedRustScopeQuery).normativeApproved = false := by
          have h := rust_unsafe_raw_ptr_or_opaque_ffi_fails_closed
            observedRustScopeQuery (#{proof_disj})
          exact And.intro h.1 h.2.1
      LEAN
    end

    def lean_int(value)
      "(#{Integer(value)} : Int)"
    end

    def verify_certificate(dir, filename, source, concrete_theorem)
      FileUtils.mkdir_p(dir)
      if source.match?(FORBIDDEN_CERTIFICATE_TOKENS)
        return {
          "file" => filename,
          "sha256" => Digest::SHA256.hexdigest(source),
          "status" => "unknown",
          "concrete_theorem" => concrete_theorem,
          "reason" => "forbidden_token_in_certificate"
        }
      end

      expected_theorems = LEAN_THEOREMS + [concrete_theorem]
      missing = expected_theorems.reject do |name|
        source.match?(/^\s*theorem\s+#{Regexp.escape(name)}\b/)
      end
      unless missing.empty?
        return {
          "file" => filename,
          "sha256" => Digest::SHA256.hexdigest(source),
          "status" => "unknown",
          "concrete_theorem" => concrete_theorem,
          "reason" => "missing_expected_theorem",
          "missing_theorems" => missing
        }
      end

      result = GenAudit.verify(dir, filename, source)
      result["concrete_theorem"] = concrete_theorem
      result["diagnostic"] = redact(result["diagnostic"]) if result.key?("diagnostic")
      result
    end

    # ------------------------------------------------------------------
    # PII & user-home path redaction
    # ------------------------------------------------------------------

    def redact(text)
      str = text.to_s.dup.force_encoding("UTF-8").scrub
      home = begin
        Dir.home.to_s
      rescue ArgumentError
        ""
      end
      unless home.empty?
        [home, home.tr("\\", "/"), home.gsub("\\", "\\\\")].uniq.each do |pattern|
          str = str.gsub(pattern, "<HOME>")
        end
      end
      str = str.gsub(/[A-Za-z]:[\\\/]+Users[\\\/]+[^\\\/\s"'`]+/i, "<HOME>")
      str = str.gsub(/\/(?:Users|home)\/[^\/\s"'`]+/, "<HOME>")
      str = str.gsub(/[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}/, "<EMAIL>")
      str = str.gsub(/\bBearer\s+[A-Za-z0-9._-]+/i, "Bearer <REDACTED>")
      str
    end

    def sanitize_value(value)
      case value
      when Hash
        value.each_with_object({}) { |(k, v), acc| acc[k.to_s] = sanitize_value(v) }
      when Array
        value.map { |v| sanitize_value(v) }
      when String
        redact(value)
      else
        value
      end
    end
  end
end
