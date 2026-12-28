# ML50 IR evidence (#99, #102, #103, #104, #105)

- Base commit: `3e25f99`
- Tested commit: `5afdbdebd9874f6b43a828f0afdaf3a7dfb5f0de`
- Tracked tree dirty: `false`
- Generated: 2026-12-13T11:12:11Z
- Overall status: **incomplete_due_to_blocked_toolchains**

## Toolchain

| Tool | Available | Version |
| --- | --- | --- |
| ruby | true | 4.0.10 |
| lean | true | Lean (version 4.36.0, x86_64-w64-windows-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release) |
| lake | true | Lake version 5.0.0-src+611c117 (Lean version 4.36.0) |
| rustc | true | rustc 1.96.1 (31fca3adb 2026-06-26) |
| windows_gcc | true | gcc (MinGW-W64 x86_64-ucrt-posix-seh, built by Brecht Sanders, r2) 16.1.0 |
| wsl | true |  |
| wsl_gcc | true | gcc (Ubuntu 15.2.0-16ubuntu1) 15.2.0 |
| wsl_z3 | true | Z3 version 4.13.3 - 64 bit |
| wsl_valgrind | false |  |
| swipl | false |  |
| ghc | false |  |
| runghc | false |  |
| iverilog | false |  |
| verilator | false |  |
| yosys | false |  |

## Tests

| Test | Result | Runs | Assertions | Summary |
| --- | --- | ---: | ---: | --- |
| `ruby -w test/ml50ir_lean_test.rb` | passed | 3 | 103 | `3 runs, 103 assertions, 0 failures, 0 errors, 0 skips` |
| `ruby -w test/ml50ir_memory_test.rb` | passed | 8 | 80 | `8 runs, 80 assertions, 0 failures, 0 errors, 0 skips` |
| `ruby -w test/ml50ir_functional_test.rb` | passed | 6 | 42 | `6 runs, 42 assertions, 0 failures, 0 errors, 0 skips` |
| `ruby -w test/ml50ir_hardware_test.rb` | passed | 8 | 56 | `8 runs, 56 assertions, 0 failures, 0 errors, 0 skips` |
| `ruby -w test/ml50ir_refinement_test.rb` | passed | 6 | 54 | `6 runs, 54 assertions, 0 failures, 0 errors, 0 skips` |
| `ruby -w test/ml50ir_matrix_test.rb` | passed | 5 | 267 | `5 runs, 267 assertions, 0 failures, 0 errors, 0 skips` |
| `ruby -w test/ml50ir_external_test.rb` | passed | 9 | 162 | `9 runs, 162 assertions, 0 failures, 0 errors, 0 skips` |

## External checks

| Check | Verdict | Tool | Version | Detail |
| --- | --- | --- | --- | --- |
| z3.range_guard_valid | verified | z3 | Z3 version 4.13.3 - 64 bit | solver answer: unsat |
| z3.false_claim_sat | violated | z3 | Z3 version 4.13.3 - 64 bit | solver answer: sat |
| z3.unknown_propagation | unknown | z3 | Z3 version 4.13.3 - 64 bit | solver answer: unknown |
| c.safe.asan | verified | gcc-asan | gcc (Ubuntu 15.2.0-16ubuntu1) 15.2.0 | expected marker "safe"; exit 0 |
| c.uaf.asan | verified | gcc-asan | gcc (Ubuntu 15.2.0-16ubuntu1) 15.2.0 | expected marker "AddressSanitizer: heap-use-after-free"; exit 6 |
| c.oob.asan | verified | gcc-asan | gcc (Ubuntu 15.2.0-16ubuntu1) 15.2.0 | expected marker "AddressSanitizer: heap-buffer-overflow"; exit 6 |
| c.double_free.asan | verified | gcc-asan | gcc (Ubuntu 15.2.0-16ubuntu1) 15.2.0 | expected marker "attempting double-free"; exit 6 |
| c.uninit.native_detector | unavailable | msan/valgrind | absent | no MemorySanitizer/Valgrind available; uninitialised-read detection is only in the neutral IR |
| rust.safe.compile | verified | rustc | rustc 1.96.1 (31fca3adb 2026-06-26) | safe borrow program compiles and runs |
| rust.borrow_rejection | verified | rustc | rustc 1.96.1 (31fca3adb 2026-06-26) | expected borrow error code, observed error[E0382] |
| lean.memory_theorems | verified | lean | Lean (version 4.36.0, x86_64-w64-windows-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release) | checked 3 theorems |
| lean.refinement_theorems | verified | lean | Lean (version 4.36.0, x86_64-w64-windows-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release) | checked 4 theorems |
| aeneas.charon.available | unavailable | aeneas |  | toolchain absent |
| swipl.available | unavailable | swipl |  | toolchain absent |
| ghc.available | unavailable | ghc |  | toolchain absent |
| iverilog.available | unavailable | iverilog |  | toolchain absent |
| verilator.available | unavailable | verilator |  | toolchain absent |
| yosys.available | unavailable | yosys |  | toolchain absent |
| k.available | unavailable | k |  | toolchain absent |
| llvm.available | unavailable | llvm |  | toolchain absent |
| synthetic.timeout | timeout | ruby-sleep | 4.0.10 | adapter wall-clock timeout; synthetic check, not a solver verdict (duration 1.569s) |
| synthetic.unknown | unknown | synthetic-verifier | 0 | synthetic propagation check; not a claim about a real tool |

## Gates

| Gate | Verdict |
| --- | --- |
| memory_safe_c | verified |
| memory_uaf_detection | verified |
| memory_uninit_native | unavailable |
| refinement_ruby | verified |
| refinement_c | verified |
| refinement_aeneas | unavailable |
| logic_native_prolog | unavailable |
| logic_native_haskell | unavailable |
| hardware_vendor_simulator | unavailable |
| timeout_propagation | timeout |
| unknown_propagation | unknown |

## Matrix

- Criteria: 38
- Verified: 30
- Blocked: 8
- Blocked ids: MEM-UNINIT-NATIVE, FUN-NATIVE-PROLOG, FUN-NATIVE-HASKELL, HW-VENDOR-SIMULATOR, HW-HARDWARE-IN-THE-LOOP, EXT-AENEAS-CHARON, EXT-K-FRAMEWORK, EXT-LLVM

## Limitations

- Native Prolog/Haskell differentials are blocked because swipl/ghc/runghc are absent.
- Vendor HDL simulator and hardware-in-the-loop evidence are blocked.
- Uninitialised-read native detection is blocked because MemorySanitizer/Valgrind are absent.
- Aeneas/Charon, K and LLVM are candidates only, not executed.
- ASan/UBSan evidence is dynamic and input-specific, not a proof of absence of UB.
- The Lean printer, CRuby, GCC, rustc and Z3 are trusted/tested boundaries.
