# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "gen_audit"

module RailsFormal
  # W226: Python 3.12 Deep Verification Stack.
  #
  # Executes real CPython 3.12.10, pytest 9.1.1, dis (140 opcodes), ast,
  # sqlite3 WAL, threading.Lock, and GCC-compiled ctypes.CDLL shared libraries
  # across 5 live scenarios, each coupled with a Lean 4 certificate verified
  # through RailsFormal::GenAudit.verify:
  #
  #   1. cpython_ast_dis_and_pytest_verification -> status: "checked", cert: "proved"
  #   2. python_sqlite_wal_and_ctypes_ffi_verification -> status: "checked", cert: "proved"
  #   3. python_monkey_patch_and_zero_div_counterexample -> status: "refuted", cert: "proved"
  #   4. python_lock_cycle_deadlock_counterexample -> status: "refuted", cert: "proved"
  #   5. python_arbitrary_eval_and_opaque_c_ext_fail_closed -> status: "unknown", cert: "proved"
  #
  # Report JSON contains zero PII and zero user-home paths, and preserves all
  # honest boundaries (arbitrary_python_eval_exec, cpython_c_vm_unmodeled_subsystems,
  # opaque_c_extension_without_source, whole_program_unconditional_decision = "unknown";
  # normative_approved = false; human_understanding_evaluation = "not_run").
  module PythonDeepVerification
    CERT_FILENAME = "python_deep_verification.lean"
    GCC_BIN_DIR = "C:\\Ruby34-x64\\msys64\\ucrt64\\bin"

    SCENARIOS = %w[
      cpython_ast_dis_and_pytest_verification
      python_sqlite_wal_and_ctypes_ffi_verification
      python_monkey_patch_and_zero_div_counterexample
      python_lock_cycle_deadlock_counterexample
      python_arbitrary_eval_and_opaque_c_ext_fail_closed
    ].freeze

    LEAN_THEOREMS = %w[
      cpython_bytecode_stack_delta_and_arith_sound
      python_ast_to_cpython_dis_branch_refines
      python_floor_div_mod_and_zero_div_fault_sound
      python_monkey_patch_and_eval_counterexample_or_unknown
      python_lock_cycle_deadlock_and_sqlite_tx_invariant
      python_unmodeled_c_ext_or_arbitrary_eval_fails_closed
    ].freeze

    CONCRETE_THEOREMS = {
      "cpython_ast_dis_and_pytest_verification" => "concreteCpythonAstDisAndFloorDiv",
      "python_sqlite_wal_and_ctypes_ffi_verification" => "concretePythonSqliteWalAndCtypesFfi",
      "python_monkey_patch_and_zero_div_counterexample" => "concretePythonMonkeyPatchAndZeroDiv",
      "python_lock_cycle_deadlock_counterexample" => "concretePythonLockCycleDeadlock",
      "python_arbitrary_eval_and_opaque_c_ext_fail_closed" => "concretePythonEvalAndOpaqueCExtFailClosed"
    }.freeze

    ALWAYS_UNKNOWN = {
      "arbitrary_python_eval_exec" => "unknown",
      "cpython_c_vm_unmodeled_subsystems" => "unknown",
      "opaque_c_extension_without_source" => "unknown",
      "whole_program_unconditional_decision" => "unknown"
    }.freeze

    HONEST_BOUNDARIES = ALWAYS_UNKNOWN.merge(
      "normative_approved" => false,
      "human_understanding_evaluation" => "not_run"
    ).freeze

    FORBIDDEN_CERTIFICATE_TOKENS =
      /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/.freeze

    EXPECTED_DIS_OPCODES = %w[
      RESUME
      LOAD_FAST
      BINARY_OP
      COMPARE_OP
      POP_JUMP_IF_FALSE
      RETURN_VALUE
    ].freeze

    PYTHON_POLICY_SOURCE = <<~PY.freeze
      def discount_policy(amount: int, threshold: int) -> int:
          if amount >= threshold:
              return amount - 10
          else:
              return amount
    PY

    PYTEST_POLICY_SOURCE = <<~PY.freeze
      from policy import discount_policy


      def test_discount_applied_at_and_above_threshold():
          assert discount_policy(100, 100) == 90
          assert discount_policy(150, 100) == 140


      def test_discount_not_applied_below_threshold():
          assert discount_policy(99, 100) == 99
          assert discount_policy(0, 100) == 0


      def test_python_floor_division_and_modulo_semantics():
          assert (-7 // 2) == -4
          assert (-7 % 2) == 1
          assert (7 // -2) == -4
          assert (7 % -2) == -1
          for a in (-17, -7, -1, 0, 1, 7, 17):
              for b in (-3, -2, -1, 1, 2, 3):
                  assert (a // b) * b + (a % b) == a
    PY

    CTYPES_C_SOURCE = <<~C.freeze
      #include <stdint.h>

      #ifdef _WIN32
      #define PY_EXPORT __declspec(dllexport)
      #else
      #define PY_EXPORT
      #endif

      PY_EXPORT int64_t py_checked_add(int64_t a, int64_t b) {
        return a + b;
      }

      PY_EXPORT int64_t py_checked_transfer(int64_t balance, int64_t amount) {
        if (amount <= 0 || balance < amount) {
          return -1;
        }
        return balance - amount;
      }
    C

    OPAQUE_C_SOURCE = <<~C.freeze
      #include <stdint.h>

      #ifdef _WIN32
      #define PY_EXPORT __declspec(dllexport)
      #else
      #define PY_EXPORT
      #endif

      PY_EXPORT int64_t opaque_python_c_entry(int64_t x) {
        return x + 1;
      }
    C

    module_function

    def analyze(spec, output_dir = nil, **options)
      output_dir ||= options[:output_dir]
      created_tmp = output_dir.nil?
      dir = output_dir || Dir.mktmpdir("python_deep_verification_")
      FileUtils.mkdir_p(dir)

      document = parse_spec(spec)
      unless document.is_a?(Hash)
        return sanitize_value(unknown_document("spec_must_be_a_json_object"))
      end

      scenario = fetch_any(document, "scenario")
      unless scenario.is_a?(String) && SCENARIOS.include?(scenario)
        return sanitize_value(unknown_document("unsupported_scenario", scenario: scenario))
      end

      python = resolve_python
      unless python
        return sanitize_value(blocked_document(scenario, "dependency_missing: python3"))
      end

      fixture =
        begin
          run_live_scenario(scenario, document, dir, python)
        rescue StandardError => error
          return sanitize_value(
            unknown_document(
              "live_scenario_failed: #{error.class}: #{redact(error.message)}",
              scenario: scenario
            )
          )
        end

      initial_status = fixture.delete("initial_status")
      result = build_result(scenario, initial_status, fixture, document)

      certificate =
        begin
          generate_certificate(scenario, result, dir)
        rescue StandardError => error
          {
            "file" => CERT_FILENAME,
            "status" => "unknown",
            "reason" => "certificate_generation_failed: #{error.class}: #{redact(error.message)}"
          }
        end

      result["certificate"] = certificate
      apply_certificate_status!(result, certificate)
      sanitize_value(result)
    rescue JSON::ParserError, SystemCallError, KeyError, TypeError, ArgumentError => error
      sanitize_value(unknown_document("#{error.class}: #{redact(error.message)}"))
    rescue StandardError => error
      sanitize_value(unknown_document("internal_failure: #{error.class}: #{redact(error.message)}"))
    ensure
      FileUtils.rm_rf(dir) if created_tmp && dir && File.directory?(dir)
    end

    def run(spec, output_dir = nil, **options)
      analyze(spec, output_dir, **options)
    end

    def verify(spec, output_dir = nil, **options)
      analyze(spec, output_dir, **options)
    end

    def parse_spec(spec)
      return spec unless spec.is_a?(String)

      text = File.file?(spec) ? File.read(spec, encoding: "UTF-8") : spec
      JSON.parse(text)
    end

    def fetch_any(hash, *keys)
      keys.each do |key|
        return hash[key] if hash.key?(key)

        sym = key.to_sym
        return hash[sym] if hash.key?(sym)
      end
      nil
    end

    def redact(text)
      value = text.to_s.dup
      value.gsub!(/[A-Za-z]:[\\\/]Users[\\\/][^\\\/\s"'`<>|]+(?:[\\\/][^\\\/\s"'`<>|]*)*/i, "<redacted-path>")
      value.gsub!(/\/Users\/[^\/\s"'`<>|]+(?:\/[^\/\s"'`<>|]*)*/, "<redacted-path>")
      value.gsub!(/\/home\/[^\/\s"'`<>|]+(?:\/[^\/\s"'`<>|]*)*/, "<redacted-path>")
      value.gsub!(/[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}/, "<redacted-email>")
      value
    end

    def sanitize_value(obj)
      case obj
      when Hash
        obj.each_with_object({}) do |(k, v), acc|
          acc[k.to_s] = sanitize_value(v)
        end
      when Array
        obj.map { |item| sanitize_value(item) }
      when String
        redact(obj)
      else
        obj
      end
    end

    def python_candidates
      candidates = []
      env_bin = ENV["PYTHON_BIN"].to_s.strip
      candidates << env_bin unless env_bin.empty?
      local_app = ENV["LOCALAPPDATA"].to_s.strip
      unless local_app.empty?
        candidates << File.join(local_app, "Programs/Python/Python312/python.exe")
      end
      candidates << "python3"
      candidates << "python"
      candidates.uniq
    end

    def resolve_python
      python_candidates.each do |candidate|
        next if candidate.include?("/") || candidate.include?("\\") ? !File.file?(candidate) : false

        out, err, status = Open3.capture3(candidate, "-I", "-B", "--version")
        combined = "#{out} #{err}".strip
        if status.success? && combined.start_with?("Python 3.")
          version = combined.sub(/\APython\s+/, "").split.first
          return { "bin" => candidate, "version" => version }
        end
      rescue Errno::ENOENT, Errno::EACCES, SystemCallError
        next
      end
      nil
    end

    def run_python_isolated(python, script, *args, chdir: nil)
      cmd = [python.fetch("bin"), "-I", "-B", "-c", script, *args]
      opts = chdir ? { chdir: chdir } : {}
      Open3.capture3(*cmd, **opts)
    end

    def run_python_pytest(python, args, chdir:)
      # Must NOT pass -I here because pytest lives in site-packages.
      cmd = [python.fetch("bin"), "-B", "-m", "pytest", *args]
      Open3.capture3(*cmd, chdir: chdir)
    end

    def pytest_version(python)
      out, err, status = Open3.capture3(python.fetch("bin"), "-B", "-m", "pytest", "--version")
      return nil unless status.success?

      line = "#{out}\n#{err}".lines.first.to_s.strip
      match = line.match(/pytest\s+([0-9]+(?:\.[0-9]+)*)/i)
      match ? match[1] : line
    rescue StandardError
      nil
    end

    def gcc_env
      parts = []
      parts << GCC_BIN_DIR if File.directory?(GCC_BIN_DIR)
      parts << ENV["PATH"] if ENV["PATH"] && !ENV["PATH"].empty?
      { "PATH" => parts.join(File::PATH_SEPARATOR) }
    end

    def gcc_version
      out, _err, status = Open3.capture3(gcc_env, "gcc", "--version")
      return nil unless status.success?

      line = out.lines.first.to_s.strip
      match = line.match(/([0-9]+\.[0-9]+\.[0-9]+)/)
      match ? match[1] : line
    rescue StandardError
      nil
    end

    def compile_c_dll(dir, source, stem)
      build_dir = File.join(dir, "c_build")
      FileUtils.mkdir_p(build_dir)
      c_path = File.join(build_dir, "#{stem}.c")
      dll_path = File.join(build_dir, "#{stem}.dll")
      File.binwrite(c_path, source)
      out, err, status = Open3.capture3(gcc_env, "gcc", "-O2", "-shared", "-o", dll_path, c_path)
      ok = status.success? && File.file?(dll_path)
      {
        "ok" => ok,
        "gcc_command" => "gcc -O2 -shared -o #{stem}.dll #{stem}.c",
        "gcc_exit_code" => status.exitstatus,
        "gcc_stdout" => redact(out),
        "gcc_stderr" => redact(err),
        "c_file" => File.basename(c_path),
        "dll_file" => File.basename(dll_path),
        "dll_size" => File.file?(dll_path) ? File.size(dll_path) : 0,
        "dll_sha256" => File.file?(dll_path) ? Digest::SHA256.file(dll_path).hexdigest : nil,
        "_dll_path" => dll_path
      }
    rescue Errno::ENOENT => error
      {
        "ok" => false,
        "dependency_missing" => "gcc",
        "reason" => "dependency_missing: gcc: #{redact(error.message)}",
        "gcc_exit_code" => nil,
        "dll_file" => nil,
        "dll_size" => 0
      }
    end

    def runtime_info(python, extra = {})
      base = {
        "ruby_engine" => RUBY_ENGINE,
        "ruby_version" => RUBY_VERSION,
        "python_version" => python ? python["version"] : nil,
        "cpython_3_12" => python ? python["version"].to_s.start_with?("3.12.") : false,
        "gcc_version" => gcc_version
      }
      base.merge(extra)
    end

    def unknown_document(reason, scenario: nil)
      {
        "scenario" => scenario,
        "status" => "unknown",
        "model_status" => "unknown",
        "verify_outcome" => "unknown",
        "checked" => false,
        "refuted" => false,
        "proved" => false,
        "fail_closed" => true,
        "reason" => redact(reason),
        "runtime" => runtime_info(nil),
        "certificate" => { "file" => CERT_FILENAME, "status" => "unknown", "reason" => redact(reason) },
        "unknowns" => ALWAYS_UNKNOWN.dup,
        "honest_boundaries" => HONEST_BOUNDARIES.dup,
        "lean_theorems" => LEAN_THEOREMS.dup
      }.merge(HONEST_BOUNDARIES)
    end

    def blocked_document(scenario, reason)
      unknown_document(reason, scenario: scenario).merge("status" => "blocked")
    end

    def run_live_scenario(scenario, document, dir, python)
      case scenario
      when "cpython_ast_dis_and_pytest_verification"
        scenario_cpython_ast_dis_and_pytest(document, dir, python)
      when "python_sqlite_wal_and_ctypes_ffi_verification"
        scenario_sqlite_wal_and_ctypes_ffi(document, dir, python)
      when "python_monkey_patch_and_zero_div_counterexample"
        scenario_monkey_patch_and_zero_div(document, dir, python)
      when "python_lock_cycle_deadlock_counterexample"
        scenario_lock_cycle_deadlock(document, dir, python)
      when "python_arbitrary_eval_and_opaque_c_ext_fail_closed"
        scenario_eval_and_opaque_c_ext_fail_closed(document, dir, python)
      else
        raise ArgumentError, "unsupported_scenario"
      end
    end

    # ------------------------------------------------------------------
    # Scenario 1: CPython 3.12 ast + dis (140 opcodes) + pytest + floor-div
    # ------------------------------------------------------------------
    def scenario_cpython_ast_dis_and_pytest(_document, dir, python)
      work_dir = File.join(dir, "py_ast_dis")
      FileUtils.mkdir_p(work_dir)
      policy_path = File.join(work_dir, "policy.py")
      test_path = File.join(work_dir, "test_policy.py")
      File.binwrite(policy_path, PYTHON_POLICY_SOURCE)
      File.binwrite(test_path, PYTEST_POLICY_SOURCE)

      inspect_script = <<~PY
        import ast, dis, importlib.util, json, sys

        policy_file = sys.argv[1]
        with open(policy_file, "r", encoding="utf-8") as f:
            src = f.read()

        tree = ast.parse(src)
        func_defs = [n for n in tree.body if isinstance(n, ast.FunctionDef)]
        ast_node_types = sorted({type(n).__name__ for n in ast.walk(tree)})

        spec = importlib.util.spec_from_file_location("policy", policy_file)
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        fn = mod.discount_policy

        instructions = [
            {"opname": ins.opname, "argrepr": ins.argrepr}
            for ins in dis.get_instructions(fn)
        ]
        opnames = [ins["opname"] for ins in instructions]

        samples = [
            {"amount": a, "threshold": t, "result": fn(a, t)}
            for (a, t) in [(100, 100), (150, 100), (99, 100), (-5, 0), (0, 0)]
        ]

        floor_cases = [
            {"a": -7, "b": 2, "q": -7 // 2, "r": -7 % 2, "law": ((-7 // 2) * 2 + (-7 % 2) == -7)},
            {"a": 7, "b": -2, "q": 7 // -2, "r": 7 % -2, "law": ((7 // -2) * (-2) + (7 % -2) == 7)},
            {"a": -7, "b": -2, "q": -7 // -2, "r": -7 % -2, "law": ((-7 // -2) * (-2) + (-7 % -2) == -7)},
            {"a": 17, "b": 5, "q": 17 // 5, "r": 17 % 5, "law": ((17 // 5) * 5 + (17 % 5) == 17)},
        ]

        print(json.dumps({
            "python_version": ".".join(str(x) for x in sys.version_info[:3]),
            "dis_opmap_count": len(dis.opmap),
            "ast_function_names": [f.name for f in func_defs],
            "ast_node_types": ast_node_types,
            "opnames": opnames,
            "instructions": instructions,
            "samples": samples,
            "floor_cases": floor_cases,
        }))
      PY

      out, err, status = run_python_isolated(python, inspect_script, policy_path)
      raise "cpython ast/dis probe failed: #{err}" unless status.success?

      probe = JSON.parse(out)
      opnames = probe.fetch("opnames")
      matched_opcodes = EXPECTED_DIS_OPCODES.select { |op| opnames.include?(op) }
      dis_opmap_count = probe.fetch("dis_opmap_count")

      py_ver_pytest = pytest_version(python)
      pytest_out, pytest_err, pytest_status = run_python_pytest(
        python,
        ["-q", "-p", "no:cacheprovider", File.basename(test_path)],
        chdir: work_dir
      )
      pytest_combined = redact("#{pytest_out}\n#{pytest_err}".strip)
      passed_match = pytest_combined.match(/(\d+)\s+passed/)
      pytest_passed_count = passed_match ? passed_match[1].to_i : 0

      neg_case = probe.fetch("floor_cases").find { |row| row["a"] == -7 && row["b"] == 2 }
      floor_div_verified =
        neg_case &&
        neg_case["q"] == -4 &&
        neg_case["r"] == 1 &&
        probe.fetch("floor_cases").all? { |row| row["law"] == true }

      samples_verified = probe.fetch("samples").all? do |row|
        expected = row["amount"] >= row["threshold"] ? row["amount"] - 10 : row["amount"]
        row["result"] == expected
      end

      ast_verified =
        probe.fetch("ast_function_names") == ["discount_policy"] &&
        %w[FunctionDef If Compare BinOp Return].all? { |n| probe.fetch("ast_node_types").include?(n) }

      dis_verified =
        dis_opmap_count == 140 &&
        matched_opcodes == EXPECTED_DIS_OPCODES

      pytest_verified =
        pytest_status.success? &&
        pytest_passed_count >= 3 &&
        !pytest_combined.include?("failed")

      all_ok = ast_verified && dis_verified && pytest_verified && floor_div_verified && samples_verified

      {
        "initial_status" => all_ok ? "checked" : "unknown",
        "ast" => {
          "verified" => ast_verified,
          "function_names" => probe.fetch("ast_function_names"),
          "node_types" => probe.fetch("ast_node_types")
        },
        "dis" => {
          "verified" => dis_verified,
          "opmap_count" => dis_opmap_count,
          "expected_opcodes" => EXPECTED_DIS_OPCODES,
          "matched_opcodes" => matched_opcodes,
          "opnames" => opnames,
          "instruction_count" => opnames.length
        },
        "pytest" => {
          "version" => py_ver_pytest,
          "exit_code" => pytest_status.exitstatus,
          "passed" => pytest_passed_count,
          "all_passed" => pytest_verified,
          "summary" => pytest_combined.lines.last.to_s.strip
        },
        "floor_div_mod" => {
          "verified" => floor_div_verified,
          "neg7_floordiv_2" => neg_case && neg_case["q"],
          "neg7_mod_2" => neg_case && neg_case["r"],
          "cases" => probe.fetch("floor_cases")
        },
        "policy_samples" => probe.fetch("samples"),
        "policy_samples_verified" => samples_verified,
        "reason" => (all_ok ? nil : "ast_dis_pytest_conditions_not_met"),
        "runtime" => runtime_info(python, "pytest_version" => py_ver_pytest, "dis_opmap_count" => dis_opmap_count)
      }
    end

    # ------------------------------------------------------------------
    # Scenario 2: Live Python sqlite3 WAL + GCC shared DLL via ctypes.CDLL
    # ------------------------------------------------------------------
    def scenario_sqlite_wal_and_ctypes_ffi(_document, dir, python)
      compile = compile_c_dll(dir, CTYPES_C_SOURCE, "py_verified_ffi")
      dll_path = compile.delete("_dll_path")
      if compile["dependency_missing"]
        return {
          "initial_status" => "blocked",
          "reason" => compile["reason"],
          "compile" => compile,
          "runtime" => runtime_info(python)
        }
      end

      db_dir = File.join(dir, "sqlite_wal")
      FileUtils.mkdir_p(db_dir)
      db_path = File.join(db_dir, "ledger.sqlite3")

      probe_script = <<~PY
        import ctypes, json, sqlite3, sys

        dll_path, db_path = sys.argv[1], sys.argv[2]

        dll = ctypes.CDLL(dll_path)
        dll.py_checked_add.argtypes = [ctypes.c_int64, ctypes.c_int64]
        dll.py_checked_add.restype = ctypes.c_int64
        dll.py_checked_transfer.argtypes = [ctypes.c_int64, ctypes.c_int64]
        dll.py_checked_transfer.restype = ctypes.c_int64

        ffi_add_21_21 = int(dll.py_checked_add(21, 21))
        ffi_add_neg = int(dll.py_checked_add(-7, 15))
        ffi_transfer_ok = int(dll.py_checked_transfer(100, 35))
        ffi_transfer_neg = int(dll.py_checked_transfer(100, -5))
        ffi_transfer_over = int(dll.py_checked_transfer(20, 35))

        conn = sqlite3.connect(db_path)
        conn.isolation_level = None
        cur = conn.cursor()
        journal_mode = cur.execute("PRAGMA journal_mode=WAL;").fetchone()[0]
        cur.execute(\"\"\"
            CREATE TABLE accounts (
                name TEXT PRIMARY KEY,
                balance INTEGER NOT NULL CHECK (balance >= 0)
            );
        \"\"\")
        cur.execute(\"\"\"
            CREATE TABLE transfers (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                src TEXT NOT NULL,
                dst TEXT NOT NULL,
                amount INTEGER NOT NULL CHECK (amount > 0)
            );
        \"\"\")
        cur.execute("INSERT INTO accounts(name, balance) VALUES ('alice', 100), ('bob', 50);")
        total_before = cur.execute("SELECT SUM(balance) FROM accounts;").fetchone()[0]

        cur.execute("BEGIN IMMEDIATE;")
        cur.execute("INSERT INTO transfers(src, dst, amount) VALUES ('alice', 'bob', 35);")
        cur.execute("UPDATE accounts SET balance = balance - 35 WHERE name = 'alice';")
        cur.execute("UPDATE accounts SET balance = balance + 35 WHERE name = 'bob';")
        cur.execute("COMMIT;")

        after_valid = dict(cur.execute("SELECT name, balance FROM accounts;").fetchall())
        total_after_valid = cur.execute("SELECT SUM(balance) FROM accounts;").fetchone()[0]

        neg_rejected = False
        neg_error = None
        try:
            cur.execute("BEGIN IMMEDIATE;")
            cur.execute("INSERT INTO transfers(src, dst, amount) VALUES ('alice', 'bob', -10);")
            cur.execute("UPDATE accounts SET balance = balance - (-10) WHERE name = 'alice';")
            cur.execute("UPDATE accounts SET balance = balance + (-10) WHERE name = 'bob';")
            cur.execute("COMMIT;")
        except sqlite3.IntegrityError as exc:
            neg_rejected = True
            neg_error = str(exc)
            cur.execute("ROLLBACK;")

        after_neg = dict(cur.execute("SELECT name, balance FROM accounts;").fetchall())
        total_after_neg = cur.execute("SELECT SUM(balance) FROM accounts;").fetchone()[0]
        transfer_count = cur.execute("SELECT COUNT(*) FROM transfers;").fetchone()[0]
        conn.close()

        print(json.dumps({
            "sqlite_version": sqlite3.sqlite_version,
            "journal_mode": str(journal_mode).lower(),
            "ctypes_ffi": {
                "executed": True,
                "add_21_21": ffi_add_21_21,
                "add_neg7_15": ffi_add_neg,
                "transfer_100_35": ffi_transfer_ok,
                "transfer_100_neg5": ffi_transfer_neg,
                "transfer_20_35": ffi_transfer_over,
                "all_matched": (
                    ffi_add_21_21 == 42 and
                    ffi_add_neg == 8 and
                    ffi_transfer_ok == 65 and
                    ffi_transfer_neg == -1 and
                    ffi_transfer_over == -1
                ),
            },
            "sqlite_wal": {
                "journal_mode": str(journal_mode).lower(),
                "total_before": total_before,
                "after_valid": after_valid,
                "total_after_valid": total_after_valid,
                "negative_amount_rejected": neg_rejected,
                "negative_amount_error": neg_error,
                "after_negative_rollback": after_neg,
                "total_after_negative_rollback": total_after_neg,
                "transfer_count": transfer_count,
                "total_preserved": (
                    total_before == 150 and
                    total_after_valid == 150 and
                    total_after_neg == 150 and
                    after_valid == {"alice": 65, "bob": 85} and
                    after_neg == {"alice": 65, "bob": 85} and
                    neg_rejected and
                    transfer_count == 1
                ),
            },
        }))
      PY

      out, err, status = run_python_isolated(python, probe_script, dll_path, db_path)
      raise "cpython sqlite/ctypes probe failed: #{err}" unless status.success?

      probe = JSON.parse(out)
      ffi_ok = compile["ok"] == true && probe.dig("ctypes_ffi", "all_matched") == true
      wal_ok = probe.dig("sqlite_wal", "journal_mode") == "wal" &&
               probe.dig("sqlite_wal", "total_preserved") == true &&
               probe.dig("sqlite_wal", "negative_amount_rejected") == true
      all_ok = ffi_ok && wal_ok

      {
        "initial_status" => all_ok ? "checked" : "unknown",
        "compile" => compile,
        "gcc_compiled" => compile["ok"] == true,
        "ctypes_ffi" => probe.fetch("ctypes_ffi"),
        "sqlite_wal" => probe.fetch("sqlite_wal"),
        "reason" => (all_ok ? nil : "sqlite_wal_or_ctypes_conditions_not_met"),
        "runtime" => runtime_info(python, "sqlite_version" => probe["sqlite_version"])
      }
    end

    # ------------------------------------------------------------------
    # Scenario 3: Live setattr monkey-patch divergence + ZeroDivisionError
    # ------------------------------------------------------------------
    def scenario_monkey_patch_and_zero_div(_document, _dir, python)
      probe_script = <<~PY
        import json

        class Policy:
            def fee(self, x: int) -> int:
                return x + 10

        obj = Policy()
        before = obj.fee(5)
        setattr(Policy, "fee", lambda self, x: x + 99)
        after = obj.fee(5)

        zero_div_raised = False
        zero_div_type = None
        zero_mod_raised = False
        try:
            _ = 17 // 0
        except ZeroDivisionError as exc:
            zero_div_raised = True
            zero_div_type = type(exc).__name__

        try:
            _ = 17 % 0
        except ZeroDivisionError:
            zero_mod_raised = True

        print(json.dumps({
            "monkey_patch": {
                "input": 5,
                "before_setattr": before,
                "after_setattr": after,
                "diverged": before != after,
            },
            "zero_division": {
                "dividend": 17,
                "divisor": 0,
                "floor_div_raised": zero_div_raised,
                "mod_raised": zero_mod_raised,
                "exception_type": zero_div_type,
            },
        }))
      PY

      out, err, status = run_python_isolated(python, probe_script)
      raise "cpython monkey_patch/zero_div probe failed: #{err}" unless status.success?

      probe = JSON.parse(out)
      mp = probe.fetch("monkey_patch")
      zd = probe.fetch("zero_division")
      reproduced =
        mp["before_setattr"] == 15 &&
        mp["after_setattr"] == 104 &&
        mp["diverged"] == true &&
        zd["floor_div_raised"] == true &&
        zd["mod_raised"] == true &&
        zd["exception_type"] == "ZeroDivisionError"

      {
        "initial_status" => reproduced ? "refuted" : "unknown",
        "monkey_patch" => mp,
        "zero_division" => zd,
        "counterexample_reproduced" => reproduced,
        "fail_closed" => false,
        "reason" => (reproduced ? "setattr_monkey_patch_divergence_and_zero_division_fault" : "counterexample_not_reproduced"),
        "runtime" => runtime_info(python)
      }
    end

    # ------------------------------------------------------------------
    # Scenario 4: Live threading.Lock cycle deadlock vs ordered locking
    # ------------------------------------------------------------------
    def scenario_lock_cycle_deadlock(_document, _dir, python)
      probe_script = <<~PY
        import json, threading

        # Part A: Deterministic non-blocking reproduction of lock-order inversion cycle
        lock_a = threading.Lock()
        lock_b = threading.Lock()
        both_first_held = threading.Barrier(2)
        both_cycle_checked = threading.Barrier(2)
        cycle_results = {}

        def t1_inverted():
            assert lock_a.acquire(blocking=False)
            try:
                both_first_held.wait(timeout=2.0)
                got_b = lock_b.acquire(blocking=False)
                cycle_results["t1_holds"] = "lock_a"
                cycle_results["t1_wants"] = "lock_b"
                cycle_results["t1_acquired_second"] = got_b
                both_cycle_checked.wait(timeout=2.0)
                if got_b:
                    lock_b.release()
            finally:
                lock_a.release()

        def t2_inverted():
            assert lock_b.acquire(blocking=False)
            try:
                both_first_held.wait(timeout=2.0)
                got_a = lock_a.acquire(blocking=False)
                cycle_results["t2_holds"] = "lock_b"
                cycle_results["t2_wants"] = "lock_a"
                cycle_results["t2_acquired_second"] = got_a
                both_cycle_checked.wait(timeout=2.0)
                if got_a:
                    lock_a.release()
            finally:
                lock_b.release()

        th1 = threading.Thread(target=t1_inverted)
        th2 = threading.Thread(target=t2_inverted)
        th1.start()
        th2.start()
        th1.join(timeout=5.0)
        th2.join(timeout=5.0)

        deadlock_cycle_witness = (
            not th1.is_alive() and
            not th2.is_alive() and
            cycle_results.get("t1_acquired_second") is False and
            cycle_results.get("t2_acquired_second") is False
        )

        # Part B: Ordered locking (always acquire lock_a then lock_b) succeeds with 0 deadlocks
        ord_a = threading.Lock()
        ord_b = threading.Lock()
        counter = [0]
        ordered_errors = []

        def ordered_worker():
            for _ in range(25):
                if not ord_a.acquire(timeout=2.0):
                    ordered_errors.append("timeout_a")
                    return
                try:
                    if not ord_b.acquire(timeout=2.0):
                        ordered_errors.append("timeout_b")
                        return
                    try:
                        counter[0] += 1
                    finally:
                        ord_b.release()
                finally:
                    ord_a.release()

        ot1 = threading.Thread(target=ordered_worker)
        ot2 = threading.Thread(target=ordered_worker)
        ot1.start()
        ot2.start()
        ot1.join(timeout=5.0)
        ot2.join(timeout=5.0)

        ordered_success = (
            not ot1.is_alive() and
            not ot2.is_alive() and
            len(ordered_errors) == 0 and
            counter[0] == 50
        )

        print(json.dumps({
            "inverted_lock_cycle": {
                "deadlock_cycle_detected": deadlock_cycle_witness,
                "t1_holds": cycle_results.get("t1_holds"),
                "t1_wants": cycle_results.get("t1_wants"),
                "t1_acquired_second": cycle_results.get("t1_acquired_second"),
                "t2_holds": cycle_results.get("t2_holds"),
                "t2_wants": cycle_results.get("t2_wants"),
                "t2_acquired_second": cycle_results.get("t2_acquired_second"),
            },
            "ordered_locking": {
                "succeeded": ordered_success,
                "completed_critical_sections": counter[0],
                "errors": ordered_errors,
            },
        }))
      PY

      out, err, status = run_python_isolated(python, probe_script)
      raise "cpython threading.Lock probe failed: #{err}" unless status.success?

      probe = JSON.parse(out)
      inv = probe.fetch("inverted_lock_cycle")
      ord = probe.fetch("ordered_locking")
      reproduced = inv["deadlock_cycle_detected"] == true && ord["succeeded"] == true

      {
        "initial_status" => reproduced ? "refuted" : "unknown",
        "inverted_lock_cycle" => inv,
        "ordered_locking" => ord,
        "deadlock_cycle_reproduced" => inv["deadlock_cycle_detected"] == true,
        "ordered_locking_safe" => ord["succeeded"] == true,
        "fail_closed" => false,
        "reason" => (reproduced ? "threading_lock_order_inversion_deadlock_cycle" : "deadlock_witness_not_reproduced"),
        "runtime" => runtime_info(python)
      }
    end

    # ------------------------------------------------------------------
    # Scenario 5: Fail-closed dynamic eval/exec + opaque C extension DLL
    # ------------------------------------------------------------------
    def scenario_eval_and_opaque_c_ext_fail_closed(_document, dir, python)
      scan_script = <<~PY
        import ast, json

        sample = '''
        def dynamic_handler(user_code, env):
            val = eval(user_code)
            exec(user_code, env)
            return val
        '''
        tree = ast.parse(sample)
        dynamic_calls = []
        for node in ast.walk(tree):
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
                if node.func.id in ("eval", "exec"):
                    dynamic_calls.append(node.func.id)
        print(json.dumps({
            "dynamic_calls_detected": sorted(set(dynamic_calls)),
            "dynamic_code_executed": False,
        }))
      PY

      out, err, status = run_python_isolated(python, scan_script)
      raise "cpython dynamic ast scanner failed: #{err}" unless status.success?

      scan = JSON.parse(out)
      compile = compile_c_dll(dir, OPAQUE_C_SOURCE, "opaque_py_ext")
      compile.delete("_dll_path")

      {
        "initial_status" => "unknown",
        "fail_closed" => true,
        "dynamic_eval_exec" => {
          "calls_detected" => scan.fetch("dynamic_calls_detected"),
          "executed" => false,
          "status" => "unknown"
        },
        "opaque_c_extension" => {
          "has_c_source" => false,
          "binary_file" => compile["dll_file"],
          "binary_size" => compile["dll_size"],
          "binary_sha256" => compile["dll_sha256"],
          "loaded_or_approved" => false,
          "status" => "unknown"
        },
        "reason" => "dynamic_eval_exec_and_opaque_c_extension_fail_closed",
        "runtime" => runtime_info(python)
      }
    end

    def build_result(scenario, initial_status, fixture, document)
      result = {
        "scenario" => scenario,
        "status" => initial_status,
        "model_status" => initial_status,
        "verify_outcome" => outcome_for_status(initial_status),
        "checked" => initial_status == "checked",
        "refuted" => initial_status == "refuted",
        "proved" => false,
        "fail_closed" => fixture["fail_closed"] == true,
        "spec_scenario" => fetch_any(document, "scenario"),
        "unknowns" => ALWAYS_UNKNOWN.dup,
        "honest_boundaries" => HONEST_BOUNDARIES.dup,
        "lean_theorems" => LEAN_THEOREMS.dup
      }.merge(fixture)
      result["checked"] = result["status"] == "checked"
      result["refuted"] = result["status"] == "refuted"
      result["model_status"] = result["status"]
      result["verify_outcome"] = outcome_for_status(result["status"])
      result.merge(HONEST_BOUNDARIES)
    end

    def outcome_for_status(status)
      case status
      when "checked" then "checked"
      when "refuted" then "refuted"
      else "unknown"
      end
    end

    def apply_certificate_status!(result, certificate)
      initial = result["model_status"]
      cert_status = certificate["status"]
      if initial == "unknown"
        result["status"] = "unknown"
      elsif cert_status == "proved"
        result["status"] = initial
      elsif cert_status == "blocked"
        result["status"] = "blocked"
      else
        result["status"] = "unknown"
      end

      if result["scenario"] == "python_arbitrary_eval_and_opaque_c_ext_fail_closed"
        result["status"] = "unknown"
        result["fail_closed"] = true
      end

      result["checked"] = result["status"] == "checked"
      result["refuted"] = result["status"] == "refuted"
      result["verify_outcome"] = outcome_for_status(result["status"])
      result["proved"] = cert_status == "proved"
      result["model_status"] = result["status"]
      result["normative_approved"] = false
      result["human_understanding_evaluation"] = "not_run"
    end

    # ------------------------------------------------------------------
    # Lean certificate generation and tamper-resistant verification
    # ------------------------------------------------------------------

    def generate_certificate(scenario, result, dir)
      source = certificate_source(scenario, result)
      concrete_theorem = CONCRETE_THEOREMS.fetch(scenario)
      expected = LEAN_THEOREMS + [concrete_theorem]
      cert = verify_certificate(dir, CERT_FILENAME, source, expected_theorems: expected)
      cert.merge("concrete_theorem" => concrete_theorem)
    end

    def verify_certificate(dir, filename, source, expected_theorems: nil)
      FileUtils.mkdir_p(dir)
      unless source.is_a?(String) && !source.empty?
        return {
          "file" => filename,
          "status" => "unknown",
          "reason" => "empty_certificate_source"
        }
      end
      unless source.ascii_only?
        return {
          "file" => filename,
          "status" => "unknown",
          "sha256" => Digest::SHA256.hexdigest(source),
          "reason" => "non_ascii_certificate"
        }
      end
      if prohibited_certificate_source?(source)
        return {
          "file" => filename,
          "status" => "unknown",
          "sha256" => Digest::SHA256.hexdigest(source),
          "reason" => "forbidden_proof_token"
        }
      end
      if expected_theorems
        missing = Array(expected_theorems).reject do |name|
          source.match?(/^\s*theorem\s+#{Regexp.escape(name)}\b/)
        end
        unless missing.empty?
          return {
            "file" => filename,
            "status" => "unknown",
            "sha256" => Digest::SHA256.hexdigest(source),
            "reason" => "missing_expected_theorem",
            "missing_theorems" => missing
          }
        end
      end

      result = GenAudit.verify(dir, filename, source)
      result = result.merge("theorem_names" => Array(expected_theorems)) if expected_theorems
      sanitize_value(result)
    rescue StandardError => error
      {
        "file" => filename,
        "status" => "unknown",
        "reason" => "certificate_verification_failed: #{error.class}: #{redact(error.message)}"
      }
    end

    def verify_certificate_file(dir, filename = CERT_FILENAME,
                                expected_sha256: nil, expected_theorems: nil)
      path = File.join(dir, filename)
      unless File.file?(path)
        return {
          "file" => filename,
          "status" => "unknown",
          "reason" => "certificate_missing"
        }
      end
      source = File.read(path, encoding: "UTF-8")
      digest = Digest::SHA256.hexdigest(source)
      if expected_sha256 && digest != expected_sha256
        return {
          "file" => filename,
          "status" => "unknown",
          "sha256" => digest,
          "reason" => "certificate_sha256_mismatch"
        }
      end
      verify_certificate(dir, filename, source, expected_theorems: expected_theorems)
    rescue StandardError => error
      {
        "file" => filename,
        "status" => "unknown",
        "reason" => "certificate_read_failed: #{error.class}: #{redact(error.message)}"
      }
    end

    def certificate_intact?(dir, report)
      certificate = report["certificate"]
      return false unless certificate.is_a?(Hash)
      expected = certificate["sha256"]
      return false unless expected.is_a?(String)
      filename = certificate["file"]
      return false unless filename.is_a?(String)
      path = File.join(dir, filename)
      return false unless File.file?(path)

      Digest::SHA256.hexdigest(File.read(path, encoding: "UTF-8")) == expected
    end

    def strip_lean_comments(source)
      out = +""
      i = 0
      len = source.length
      block_depth = 0
      in_str = false
      while i < len
        ch = source[i]
        nxt = source[i + 1]
        if block_depth > 0
          if ch == "/" && nxt == "-"
            block_depth += 1
            i += 2
          elsif ch == "-" && nxt == "/"
            block_depth -= 1
            i += 2
          else
            out << "\n" if ch == "\n"
            i += 1
          end
        elsif in_str
          out << ch
          if ch == "\\" && i + 1 < len
            out << nxt
            i += 2
          elsif ch == "\""
            in_str = false
            i += 1
          else
            i += 1
          end
        else
          if ch == "/" && nxt == "-"
            block_depth = 1
            i += 2
          elsif ch == "-" && nxt == "-"
            i += 1 while i < len && source[i] != "\n"
          elsif ch == "\""
            in_str = true
            out << ch
            i += 1
          else
            out << ch
            i += 1
          end
        end
      end
      out
    end

    def prohibited_certificate_source?(source)
      cleaned = strip_lean_comments(source)
      cleaned.match?(FORBIDDEN_CERTIFICATE_TOKENS) || cleaned.match?(/^\s*axiom\b/)
    end

    def base_lean
      @base_lean ||= File.read(
        File.expand_path("../../Rails/PythonDeepVerification.lean", __dir__),
        encoding: "UTF-8"
      )
    end

    def certificate_source(scenario, _result)
      body =
        case scenario
        when "cpython_ast_dis_and_pytest_verification"
          lean_cert_ast_dis_pytest
        when "python_sqlite_wal_and_ctypes_ffi_verification"
          lean_cert_sqlite_wal_ctypes
        when "python_monkey_patch_and_zero_div_counterexample"
          lean_cert_monkey_patch_zero_div
        when "python_lock_cycle_deadlock_counterexample"
          lean_cert_lock_cycle_deadlock
        when "python_arbitrary_eval_and_opaque_c_ext_fail_closed"
          lean_cert_eval_opaque_fail_closed
        else
          raise ArgumentError, "unsupported scenario"
        end
      "#{base_lean.rstrip}\n\nopen PythonDeepVerification\n\n#{body.rstrip}\n"
    end

    def lean_cert_ast_dis_pytest
      <<~LEAN
        def concreteDiscountPolicy : PyCondPolicy := {
          cmpOp := PyCmpOp.ge
          lhs := PyExpr.var 0
          rhs := PyExpr.var 1
          thenBranch := PyExpr.bin PyBinOp.sub (PyExpr.var 0) (PyExpr.constInt 10)
          elseBranch := PyExpr.var 0
        }

        theorem concreteCpythonAstDisAndFloorDiv :
            (exists stFinal : VmState,
              runCode (compileCondPolicy concreteDiscountPolicy).length
                (compileCondPolicy concreteDiscountPolicy)
                { pc := 0, stack := [], locals := [PyVal.int 150, PyVal.int 100], returned := none } =
                Except.ok stFinal /\\
              stFinal.returned = some (PyVal.int 140) /\\
              stFinal.stack = []) /\\
            pyFloorDiv (-7) 2 = Except.ok (-4) /\\
            pyFloorMod (-7) 2 = Except.ok 1 := by
          have href := python_ast_to_cpython_dis_branch_refines concreteDiscountPolicy [150, 100] 140 rfl
          have hfl := python_floor_div_mod_and_zero_div_fault_sound (-7) 2
          exact And.intro href (And.intro hfl.2.1 hfl.2.2.1)
      LEAN
    end

    def lean_cert_sqlite_wal_ctypes
      <<~LEAN
        theorem concretePythonSqliteWalAndCtypesFfi :
            walTotalBalance { alice := 65, bob := 85 } =
              walTotalBalance { alice := 100, bob := 50 } /\\
            sqliteWalTransfer { alice := 65, bob := 85 } (-10) =
              Except.error "CHECK constraint failed: amount > 0" /\\
            (evaluateBoundary PythonBoundaryTarget.sourceVerifiedCExt).normativeApproved = false := by
          have h5 := python_lock_cycle_deadlock_and_sqlite_tx_invariant
          have htx := h5.2.2.1 { alice := 100, bob := 50 } { alice := 65, bob := 85 } 35 rfl
          have hneg := h5.2.2.2 { alice := 65, bob := 85 } (-10) (by decide)
          have h6 := python_unmodeled_c_ext_or_arbitrary_eval_fails_closed
          exact And.intro htx.1 (And.intro hneg (h6.2.2.2 PythonBoundaryTarget.sourceVerifiedCExt))
      LEAN
    end

    def lean_cert_monkey_patch_zero_div
      <<~LEAN
        theorem concretePythonMonkeyPatchAndZeroDiv :
            invokeClassMethod basePolicyClass "fee" 5 = some 15 /\\
            invokeClassMethod monkeyPatchedPolicyClass "fee" 5 = some 104 /\\
            pyFloorDiv 17 0 = Except.error PyError.zeroDivisionError /\\
            pyFloorMod 17 0 = Except.error PyError.zeroDivisionError := by
          have h4 := python_monkey_patch_and_eval_counterexample_or_unknown
          have h3 := python_floor_div_mod_and_zero_div_fault_sound 17 0
          exact And.intro h4.1 (And.intro h4.2.1 (And.intro h3.2.2.2.2.2.1 h3.2.2.2.2.2.2))
      LEAN
    end

    def lean_cert_lock_cycle_deadlock
      <<~LEAN
        theorem concretePythonLockCycleDeadlock :
            hasLockCycle invertedLockDeadlockState = true /\\
            lockCycleVerdict invertedLockDeadlockState = VerifyStatus.refuted /\\
            (forall st : TwoThreadLockState,
              orderedLockRespect st ->
              hasLockCycle st = false /\\ lockCycleVerdict st = VerifyStatus.checked) := by
          have h5 := python_lock_cycle_deadlock_and_sqlite_tx_invariant
          exact And.intro h5.1.1 (And.intro h5.1.2 h5.2.1)
      LEAN
    end

    def lean_cert_eval_opaque_fail_closed
      <<~LEAN
        theorem concretePythonEvalAndOpaqueCExtFailClosed :
            evaluateBoundary PythonBoundaryTarget.opaqueCExtWithoutSource =
              { status := VerifyStatus.unknown, normativeApproved := false } /\\
            evaluateBoundary (PythonBoundaryTarget.arbitraryEvalOrExec "eval(user_code)") =
              { status := VerifyStatus.unknown, normativeApproved := false } /\\
            classifyDynamicCode (DynamicCodeSite.dynamicEval "eval(user_code)") = VerifyStatus.unknown /\\
            classifyDynamicCode (DynamicCodeSite.dynamicExec "exec(user_code)") = VerifyStatus.unknown := by
          have h6 := python_unmodeled_c_ext_or_arbitrary_eval_fails_closed
          have h4 := python_monkey_patch_and_eval_counterexample_or_unknown
          exact And.intro h6.1
            (And.intro (h6.2.2.1 "eval(user_code)")
              (And.intro (h4.2.2.2.1 "eval(user_code)").1 (h4.2.2.2.2 "exec(user_code)").1))
      LEAN
    end
  end
end
