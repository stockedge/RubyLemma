# frozen_string_literal: true

require_relative "common"

module ML50IR
  # External checker adapters for #105.  Each check records the exact command,
  # observed version, exit status, output hash and trust class.  The gate never
  # promotes unknown/timeout/unavailable/violated to verified.
  class ExternalRunner
    C_DIR = File.join(ROOT, "test", "fixtures", "ml50ir", "c")
    RUST_DIR = File.join(ROOT, "test", "fixtures", "ml50ir", "rust")

    attr_reader :checks, :toolchain

    def initialize
      @checks = []
      @toolchain = ML50IR.toolchain
    end

    def record(id:, tool:, version:, command:, trust:, verdict:, timeout_ms:, stdout: "", stderr: "",
               assumptions: [], detail: nil)
      @checks << {
        "id" => id,
        "tool" => tool,
        "version" => version,
        "command" => command,
        "trust" => trust,
        "verdict" => verdict,
        "timeout_ms" => timeout_ms,
        "output_sha256" => ML50IR.sha256("#{stdout}\n#{stderr}"),
        "assumptions" => assumptions,
        "detail" => detail
      }.compact
    end

    def run_all
      z3_checks
      c_checks
      rust_checks
      lean_checks
      blocked_checks
      synthetic_checks
      self
    end

    def verdict_of(id)
      @checks.find { |check| check["id"] == id }&.fetch("verdict", nil)
    end

    def gate(required)
      present = required.map { |id| [id, verdict_of(id)] }
      return "verified" if present.all? { |_id, verdict| verdict == "verified" }

      %w[timeout unknown unavailable violated error].each do |kind|
        return kind if present.any? { |_id, verdict| verdict == kind }
      end
      "error"
    end

    def evidence
      {
        "schema_version" => 1,
        "toolchain" => @toolchain,
        "checks" => @checks,
        "gates" => {
          "memory_safe_c" => gate(%w[c.safe.asan lean.memory_theorems z3.range_guard_valid]),
          "memory_uaf_detection" => gate(%w[c.uaf.asan]),
          "memory_uninit_native" => gate(%w[c.uninit.native_detector]),
          "refinement_ruby" => gate(%w[lean.refinement_theorems]),
          "refinement_c" => gate(%w[c.safe.asan lean.refinement_theorems z3.range_guard_valid]),
          "refinement_aeneas" => gate(%w[aeneas.charon.available]),
          "logic_native_prolog" => gate(%w[swipl.available]),
          "logic_native_haskell" => gate(%w[ghc.available]),
          "hardware_vendor_simulator" => gate(%w[iverilog.available verilator.available yosys.available]),
          "timeout_propagation" => gate(%w[synthetic.timeout]),
          "unknown_propagation" => gate(%w[synthetic.unknown])
        }
      }
    end

    private

    def z3_checks
      z3 = @toolchain.dig("wsl_z3", "available") ? @toolchain.dig("wsl_z3", "version_line").to_s : nil
      unless @toolchain.dig("wsl_z3", "available")
        %w[z3.range_guard_valid z3.false_claim_sat z3.unknown_propagation].each do |id|
          record(id: id, tool: "z3", version: "absent", command: "wsl -e z3 --version",
                 trust: "smtSolver", verdict: "unavailable", timeout_ms: 0,
                 detail: "z3 is not installed in WSL")
        end
        return
      end

      queries = {
        "z3.range_guard_valid" => <<~SMT,
          (set-logic QF_LIA)
          (declare-const i Int)
          (declare-const len Int)
          (assert (and (>= i 0) (< i len) (= len 4)))
          (assert (not (< i 4)))
          (check-sat)
        SMT
        "z3.false_claim_sat" => <<~SMT,
          (set-logic QF_LIA)
          (declare-const i Int)
          (declare-const len Int)
          (assert (= i 5))
          (assert (= len 4))
          (assert (>= i len))
          (check-sat)
        SMT
        "z3.unknown_propagation" => <<~SMT
          (set-logic QF_NIA)
          (set-option :rlimit 1)
          (declare-const x Int)
          (assert (= (* x x) 2))
          (check-sat)
        SMT
      }

      queries.each do |id, query|
        dir = File.join(ROOT, "tmp", "ml50ir-z3-#{Process.pid}-#{rand(1_000_000)}")
        FileUtils.mkdir_p(dir)
        smt_path = File.join(dir, "query.smt2")
        File.write(smt_path, query)
        result = ML50IR.wsl_bash("z3 -T:5000 -smt2 #{ML50IR.wsl_path(smt_path)}", timeout: 15)
        first = result.stdout.lines.map(&:strip).find { |line| %w[sat unsat unknown].include?(line) }
        verdict = if result.timed_out then "timeout"
                  elsif first == "unsat" then "verified"
                  elsif first == "sat" then "violated"
                  elsif first == "unknown" then "unknown"
                  else "error"
                  end
        record(id: id, tool: "z3", version: z3, command: "z3 -T:5000 -smt2 query.smt2",
               trust: "smtSolver", verdict: verdict, timeout_ms: 5000,
               stdout: result.stdout, stderr: result.stderr,
               assumptions: ["SMT-LIB encoding is trusted", "solver soundness is trusted"],
               detail: "solver answer: #{first || 'none'}")
      ensure
        FileUtils.rm_rf(dir) if dir
      end
    end

    def c_checks
      unless ML50IR.wsl_available?
        %w[c.safe.asan c.uaf.asan c.oob.asan c.double_free.asan c.uninit.native_detector].each do |id|
          record(id: id, tool: "gcc-asan", version: "absent", command: "wsl -e gcc --version",
                 trust: "dynamicSanitizer", verdict: "unavailable", timeout_ms: 0,
                 detail: "WSL is not available")
        end
        return
      end
      gcc_version = @toolchain.dig("wsl_gcc", "version_line").to_s
      {
        "c.safe.asan" => ["safe.c", "safe", 0],
        "c.uaf.asan" => ["uaf.c", "AddressSanitizer: heap-use-after-free", 1],
        "c.oob.asan" => ["oob.c", "AddressSanitizer: heap-buffer-overflow", 1],
        "c.double_free.asan" => ["double_free.c", "attempting double-free", 1]
      }.each do |id, (file, marker, expected_exit)|
        fixture = File.join(C_DIR, file)
        dir = File.join(ROOT, "tmp", "ml50ir-c-#{Process.pid}-#{rand(1_000_000)}")
        FileUtils.mkdir_p(dir)
        compile = ML50IR.wsl_bash(
          "cd #{ML50IR.wsl_path(dir)} && gcc -fsanitize=address,undefined -fno-omit-frame-pointer -g -O0 #{ML50IR.wsl_path(fixture)} -o probe",
          timeout: 120
        )
        if compile.success?
          run = ML50IR.wsl_bash("cd #{ML50IR.wsl_path(dir)} && ASAN_OPTIONS=detect_leaks=0:abort_on_error=1 ./probe", timeout: 30)
          detected = run.stderr.include?(marker)
          verdict = if run.timed_out then "timeout"
                    elsif expected_exit.zero? && run.success? then "verified"
                    elsif expected_exit != 0 && detected then "verified"
                    elsif run.exitstatus == expected_exit then "violated"
                    else "unknown"
                    end
          record(id: id, tool: "gcc-asan", version: gcc_version,
                 command: "gcc -fsanitize=address,undefined ... && ./probe",
                 trust: "dynamicSanitizer", verdict: verdict, timeout_ms: 120_000,
                 stdout: run.stdout, stderr: run.stderr,
                 assumptions: ["sanitizer instrumentation is trusted", "dynamic run is one input"],
                 detail: "expected marker #{marker.inspect}; exit #{run.exitstatus}")
        else
          record(id: id, tool: "gcc-asan", version: gcc_version, command: "gcc -fsanitize=address,undefined ...",
                 trust: "dynamicSanitizer", verdict: "error", timeout_ms: 120_000,
                 stdout: compile.stdout, stderr: compile.stderr,
                 detail: "compile failed")
        end
      ensure
        FileUtils.rm_rf(dir) if dir
      end

      # Uninitialised reads need MemorySanitizer or Valgrind.  Neither is
      # installed here; do not silently claim ASan detects them.
      valgrind = @toolchain.dig("wsl_valgrind", "available")
      record(id: "c.uninit.native_detector", tool: "msan/valgrind", version: valgrind ? "valgrind" : "absent",
             command: valgrind ? "valgrind --track-origins=yes ./probe" : "command -v valgrind, clang",
             trust: "dynamicSanitizer", verdict: "unavailable", timeout_ms: 0,
             detail: "no MemorySanitizer/Valgrind available; uninitialised-read detection is only in the neutral IR")
    end

    def rust_checks
      rustc = @toolchain.dig("rustc", "available") ? @toolchain.dig("rustc", "version_line").to_s : nil
      unless rustc
        %w[rust.safe.compile rust.borrow_rejection].each do |id|
          record(id: id, tool: "rustc", version: "absent", command: "rustc --version",
                 trust: "nativeCompiler", verdict: "unavailable", timeout_ms: 0,
                 detail: "rustc is not on PATH")
        end
        return
      end

      dir = File.join(ROOT, "tmp", "ml50ir-rust-#{Process.pid}-#{rand(1_000_000)}")
      FileUtils.mkdir_p(dir)

      safe = File.join(RUST_DIR, "safe_borrow.rs")
      exe = File.join(dir, "safe_borrow.exe")
      compile = ML50IR.run(["rustc", "--edition", "2021", safe, "-o", exe], timeout: 120, chdir: dir)
      run = compile.success? ? ML50IR.run([exe], timeout: 30, chdir: dir) : nil
      record(id: "rust.safe.compile", tool: "rustc", version: rustc,
             command: "rustc --edition 2021 safe_borrow.rs -o safe_borrow && ./safe_borrow",
             trust: "nativeCompiler", verdict: compile.success? && run&.success? ? "verified" : "error",
             timeout_ms: 120_000, stdout: run&.stdout.to_s, stderr: "#{compile.stderr}\n#{run&.stderr}",
             assumptions: ["rustc type/borrow checking is trusted", "runtime is one input"],
             detail: "safe borrow program compiles and runs")

      bad = File.join(RUST_DIR, "use_after_move.rs")
      rejected = ML50IR.run(["rustc", "--edition", "2021", bad, "-o", File.join(dir, "bad.exe")],
                            timeout: 120, chdir: dir)
      code = rejected.stderr[/error\[E\d+\]/]
      verdict = if rejected.timed_out then "timeout"
                elsif !rejected.success? && code then "verified"
                elsif rejected.success? then "violated"
                else "unknown"
                end
      record(id: "rust.borrow_rejection", tool: "rustc", version: rustc,
             command: "rustc --edition 2021 use_after_move.rs",
             trust: "nativeCompiler", verdict: verdict, timeout_ms: 120_000,
             stdout: rejected.stdout, stderr: rejected.stderr,
             assumptions: ["rustc borrow checker is trusted", "unsafe code is outside this probe"],
             detail: "expected borrow error code, observed #{code || 'none'}")
    ensure
      FileUtils.rm_rf(dir) if dir
    end

    def lean_checks
      lean = @toolchain.dig("lean", "available") ? @toolchain.dig("lean", "version_line").to_s : nil
      unless lean
        record(id: "lean.memory_theorems", tool: "lean", version: "absent", command: "lean --version",
               trust: "leanKernel", verdict: "unavailable", timeout_ms: 0, detail: "lean is not on PATH")
        record(id: "lean.refinement_theorems", tool: "lean", version: "absent", command: "lean --version",
               trust: "leanKernel", verdict: "unavailable", timeout_ms: 0, detail: "lean is not on PATH")
        return
      end

      {
        "lean.memory_theorems" => %w[
          ML50IR.Memory.read_ok_implies_initialized
          ML50IR.Memory.move_twice_fails
          ML50IR.Memory.realloc_unsupported
        ],
        "lean.refinement_theorems" => %w[
          ML50IR.Refinement.readback_compile
          ML50IR.Refinement.compile_sound
          ML50IR.Refinement.guarded_ok_implies_guards
          ML50IR.Refinement.c_rejects_option
        ]
      }.each do |id, theorems|
        dir = File.join(ROOT, "tmp", "ml50ir-lean-#{Process.pid}-#{rand(1_000_000)}")
        FileUtils.mkdir_p(dir)
        source = +"import ML50IR.Refinement\nimport ML50IR.Memory\n"
        theorems.each { |theorem| source << "#check #{theorem}\n" }
        path = File.join(dir, "check.lean")
        File.write(path, source)
        result = ML50IR.run(["lake", "env", "lean", path], timeout: 180, chdir: ROOT)
        record(id: id, tool: "lean", version: lean, command: "lake env lean check.lean",
               trust: "leanKernel", verdict: result.success? ? "verified" : (result.timed_out ? "timeout" : "error"),
               timeout_ms: 180_000, stdout: result.stdout, stderr: result.stderr,
               assumptions: ["Lean kernel", "imported module definitions"], detail: "checked #{theorems.length} theorems")
      ensure
        FileUtils.rm_rf(dir) if dir
      end
    end

    def blocked_checks
      {
        "aeneas.charon.available" => "aeneas",
        "swipl.available" => "swipl",
        "ghc.available" => "ghc",
        "iverilog.available" => "iverilog",
        "verilator.available" => "verilator",
        "yosys.available" => "yosys",
        "k.available" => "k",
        "llvm.available" => "llvm"
      }.each do |id, tool|
        info = @toolchain[tool] || { "available" => false }
        record(id: id, tool: tool,
               version: info["version_line"].to_s,
               command: info["command"].is_a?(Array) ? info["command"].join(" ") : "probe",
               trust: "externalProofTool",
               verdict: info["available"] ? "unknown" : "unavailable",
               timeout_ms: 0,
               detail: info["available"] ? "present but not integrated in this bounded runner" : "toolchain absent")
      end
    end

    def synthetic_checks
      started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
      result = ML50IR.run([RbConfig.ruby, "-e", "sleep 5"], timeout: 1)
      duration = Process.clock_gettime(Process::CLOCK_MONOTONIC) - started
      record(id: "synthetic.timeout", tool: "ruby-sleep", version: RUBY_VERSION,
             command: "ruby -e 'sleep 5' (1s adapter timeout)",
             trust: "unchecked", verdict: result.timed_out ? "timeout" : "error",
             timeout_ms: 1000, stdout: result.stdout, stderr: result.stderr,
             detail: "adapter wall-clock timeout; synthetic check, not a solver verdict (duration #{duration.round(3)}s)")

      record(id: "synthetic.unknown", tool: "synthetic-verifier", version: "0",
             command: "synthetic adapter returns unknown",
             trust: "unchecked", verdict: "unknown", timeout_ms: 0,
             detail: "synthetic propagation check; not a claim about a real tool")
    end
  end
end
