/-! # Ruby runtime

`leanRuntimeSource` is the text of `lean_runtime.rb` (next to this file), loaded by every generated
module (or inlined with `--standalone`). This file is the single place that says which generated
Ruby calls which runtime function. At a typed `Option` input boundary, Ruby `nil` denotes `none`;
non-`nil` inputs must use `LeanRuntime::Option::Some` or `Option::None`.

Primitives (`RPrim`) printed as runtime calls rather than plain Ruby operators:

| `RPrim` / construct        | emitted Ruby                                   | runtime function            |
|----------------------------|------------------------------------------------|-----------------------------|
| `natDiv` / `natMod`        | `LeanRuntime.nat_div(a, b)` / `nat_mod`        | total on `b = 0` (Lean)     |
| `natPow`                   | `LeanRuntime.nat_pow(a, b)`                    | bounded by `MAX_NAT_BITS`   |
| `natShl`                   | `LeanRuntime.nat_shl(a, b)`                    | bounded by `MAX_NAT_BITS`   |
| `intEdiv` / `intEmod`      | `LeanRuntime.int_ediv(a, b)` / `int_emod`      | Euclidean division/modulo   |
| `optNone` / `optSome`      | `LeanRuntime::Option::None.new` / `Some.new`   | `Option` Data classes       |
| `dataNew "Prod" ..`        | `LeanRuntime::Prod.new(a, b)`                  | `Prod` Data class           |
| `dataField i r`            | `LeanRuntime::DATA_DECONSTRUCT.bind_call(r)[i]`| unbound `Data#deconstruct`  |

Every other `RPrim` is a plain Ruby operator or literal (`+ - * >> <= < == ! && ||`, `String#length`,
`Array#reverse`, `[a, *b]`, ...): `natShr` is `>>` (a huge shift count yields 0, no resource risk),
`maxZeroSub` is `[a - b, 0].max`, `arrayCons` is `[x, *xs]` or an in-place `unshift` on a loop-owned
accumulator (`LeanRuby.Emit.Tail`).

Other runtime entry points used by generated code:

* boundary guards in exported wrappers and `_guard_*!`: `nat!`, `int!`, `bool!`, `str!`, `array!`,
  `option!`, `prod!`, with `describe_input` building the error message;
* guards of recursive ADTs (see `LeanRuby.Emit.Adt`): `guard_recursive!` runs the generated
  Ruby-recursive `_bounded_guard_*!` and falls back to `guard_adt!`, an explicit-stack walk over the
  module's `GUARD_SCHEMA` (`CtorShape`, `AdtShape`, `leaf!`) for input nested deeper than
  `MAX_BOUNDED_GUARD_DEPTH`; `CircularInputError` rejects an Array that contains itself;
* tail-call cycles: `TailCall` and `run_tail_calls` (see `LeanRuby.Emit.Tail`);
* `StackDepthError`, raised by exported wrappers when non-tail recursion exhausts the Ruby stack.

`lean_runtime.rb` is pulled in with `include_str`, which Lake does not track by itself: the lakefile
declares it as an `input_file` target listed in `needs` of the `LeanRuby` library, so editing the
`.rb` rebuilds this module (and `emit-runtime` emits the new text). -/

namespace LeanRuby.Emit

/-- Source of `lean_runtime.rb`, the runtime every generated module loads. -/
def leanRuntimeSource : String := include_str "lean_runtime.rb"

/-- `RUNTIME_VERSION` declared by `lean_runtime.rb`. Generated modules assert it after `require`,
because a stale `lean_runtime.rb` next to them (or one Ruby already cached) would otherwise only
fail later, on a missing runtime API. -/
def leanRuntimeVersion : Nat :=
  match leanRuntimeSource.splitOn "  RUNTIME_VERSION = " with
  | [_, afterMarker] =>
    match (afterMarker.takeWhile Char.isDigit).toNat? with
    | some version => version
    | none => panic! "lean_runtime.rb: RUNTIME_VERSION is not a number"
  | _ => panic! "lean_runtime.rb: expected exactly one `RUNTIME_VERSION = ` line"

end LeanRuby.Emit
