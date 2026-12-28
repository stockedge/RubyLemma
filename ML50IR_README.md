# ML50 IR: bounded #99/#102/#103/#104/#105 implementation

This worktree implements bounded, executable subsets of the ML50 IR issues:

| Issue | Layer | Lean module | Ruby reference | Real native evidence |
| --- | --- | --- | --- | --- |
| #99 | Memory IR: allocation, alias, ownership, UB | `ML50IR/Memory.lean` | `lib/ml50ir/memory.rb` | GCC/ASan, rustc |
| #102 | Logic/Functional IR: closures, laziness, logic search | `ML50IR/Functional.lean` | `lib/ml50ir/functional.rb` | blocked: no SWI-Prolog/GHC |
| #103 | Hardware/Dataflow IR: 4-valued logic, delta/scan cycles | `ML50IR/Hardware.lean` | `lib/ml50ir/hardware.rb` | blocked: no vendor HDL simulator |
| #104 | Reverse conversion / refinement boundary | `ML50IR/Refinement.lean` | `lib/ml50ir/refinement.rb` | CRuby, GCC/ASan |
| #105 | External verifier integration | `ML50IR/External.lean` | `lib/ml50ir/external.rb` | Z3, GCC/ASan, rustc, Lean |

The bounded subsets are stated explicitly. Nothing outside them is reported as
success. The aggregate status is `incomplete_due_to_blocked_toolchains` because
SWI-Prolog, GHC, vendor HDL simulators, Aeneas/Charon, K and LLVM are not
installed on this machine. See `external_evaluations/ml50ir/matrix.json` and
`external_evaluations/ml50ir/ADR_105.md`.

## Exact commands

```sh
# Lean definitions, proofs and kernel axiom audit
lake build ML50IR
lake env lean test/ml50ir_lean_check.lean

# Per-issue negative and positive tests
ruby -w test/ml50ir_lean_test.rb
ruby -w test/ml50ir_memory_test.rb
ruby -w test/ml50ir_functional_test.rb
ruby -w test/ml50ir_hardware_test.rb
ruby -w test/ml50ir_refinement_test.rb
ruby -w test/ml50ir_external_test.rb

# Aggregate evidence (writes evidence.json / EVIDENCE.md)
ruby -w tools/ml50ir/verify.rb --write
```

`lake env lean test/ml50ir_lean_check.lean` must be run after `lake build
ML50IR`; the Ruby tests call `ML50IR.ensure_lean_built!` and rebuild when an
ML50IR source is newer than `.lake/build/lib/lean/ML50IR.olean`.

## Recorded results on this machine

Toolchain: Lean 4.36.0, Lake 5.0.0-src+611c117, Ruby 4.0.10, rustc 1.96.1,
WSL GCC 15.2.0 (sanitizer probes), Windows MinGW GCC 16.1.0 (not used for the
sanitizer evidence), Z3 4.13.3 (WSL).

| Test | Runs | Assertions | Result |
| --- | ---: | ---: | --- |
| `ml50ir_lean_test.rb` | 3 | 103 | pass |
| `ml50ir_memory_test.rb` | 8 | 80 | pass |
| `ml50ir_functional_test.rb` | 6 | 42 | pass |
| `ml50ir_hardware_test.rb` | 8 | 56 | pass |
| `ml50ir_refinement_test.rb` | 6 | 54 | pass |
| `ml50ir_external_test.rb` | 9 | 162 | pass |

The available real probes produced these classifications:

- GCC/ASan: safe C exits 0; UAF reports `AddressSanitizer: heap-use-after-free`;
  OOB reports `AddressSanitizer: heap-buffer-overflow`; double free reports
  `attempting double-free`.
- rustc: safe borrow program compiles and runs; `use_after_move.rs` is rejected
  with `error[E0382]`.
- Z3: the range obligation is `unsat` (verified); the counterexample query is
  `sat` (violated); the resource-limited query is `unknown` (unknown).
- Lean: `#print axioms` shows only standard axioms (`propext`, `Quot.sound`,
  `Classical.choice`), never `sorryAx` or `Lean.ofReduceBool`.

## What is proved, and what is only tested

Kernel-proved (see `ML50IR/*.lean` and `test/ml50ir_lean_check.lean`):

- `Memory.read_ok_implies_initialized`: a successful read is live, in bounds
  and initialised; UB is never replaced by an arbitrary normal value.
- `Memory.alias_symmetric`; `Memory.move_twice_fails`;
  `Memory.shared_then_mut_fails`; unsupported-op theorems.
- `Functional.lazy_to_eager_rejected` and the thunk variants.
- `Hardware.and4_comm`, `Hardware.or4_comm`,
  `Hardware.scan_preserves_safety_invariant`.
- `Refinement.readback_compile`, `Refinement.compile_sound`,
  `Refinement.guarded_ok_implies_guards`, `Refinement.range_guard_sound`,
  `Refinement.prop_field_erased`.
- `External.gate_verified_implies_all`,
  `External.gate_not_verified_of_unknown/timeout/unavailable`,
  `External.tested_is_not_proved`.

Executable but not kernel-proved (cross-checked against the Ruby reference):

- the Omega CBN/CBV strategy fixture;
- capture-avoidance fixture;
- Prolog clause-order / occurs-check / fuel-exhaustion fixtures;
- hardware delta-cycle, scan-cycle, update-order fixtures;
- the concrete Ruby/C printers and runtimes.

Trusted/tested boundaries:

- Lean pretty-printer, CRuby, GCC/ASan, rustc, Z3 and the artifact validator;
- all native sanitizer evidence is dynamic and input-specific;
- no source-to-proof-assistant translation (Aeneas/Charon/K/LLVM) was executed.

## Blocked and out-of-scope

- Uninitialised-read detection in real C: ASan does not detect it and
  MemorySanitizer/Valgrind are absent. The neutral IR detects the fixture; the
  native claim is `blocked`.
- Native Prolog and Haskell differentials: `swipl`, `ghc`, `runghc` are absent.
- Vendor HDL simulator and hardware comparisons: `iverilog`, `verilator`,
  `yosys` and hardware-in-the-loop are absent. Only the neutral reference
  simulator is compared.
- Aeneas/Charon, K and LLVM: evaluated in the ADR, not installed, no
  translation or proof binding.
- Unsafe Rust aliasing, provenance, atomics, volatile access, realloc,
  longjmp, foreign calls, pointer-to-int/arithmetic, inertial/transport delay,
  metastability, multiple clock domains, arbitrary process interleaving,
  dependent/function/quotient/Prop-data types: explicit `unsupported` or
  rejected, never success.

## Files

- Lean: `ML50IR.lean`, `ML50IR/{Memory,Functional,Hardware,Refinement,External}.lean`.
- Ruby libraries: `lib/ml50ir/{common,memory,functional,hardware,refinement,external}.rb`.
- Tests: `test/ml50ir_*.rb`, `test/ml50ir_lean_check.lean`.
- Fixtures: `test/fixtures/ml50ir/{c,rust,refinement,*.json}`.
- Evidence: `external_evaluations/ml50ir/{matrix.json,evidence.json,EVIDENCE.md,ADR_105.md}`.
- Lake target: `ML50IR` in `lakefile.toml`.

## Negative-test highlights

- UAF, OOB, double free, invalid pointer and uninitialised reads never return
  `ok` in the neutral model.
- unmodelled memory operations return `unsupported`, not a guessed value.
- `lazy -> eager` lowering without thunks is rejected by a kernel theorem.
- a Prolog cyclic program is `exhausted`, not an empty solution set.
- a combinational hardware loop does not settle and is not reported as success.
- multiple drivers, inertial delay and metastability are `unsupported`.
- C option/array, dependent/function/quotient/Prop types are rejected with
  stable non-representability codes.
- a stale source hash, missing required theorem, unknown theorem, missing
  runtime guard, Prop erasure without guard, runtime mismatch and unsupported
  target are all rejected by the artifact validator.
- Z3 `unknown`, adapter timeout, absent tools and unavailable candidates keep a
  gate away from `verified`.
