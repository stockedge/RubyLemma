import LeanRuby.Emit.Program

/-! # Ruby printer (entry point)

Re-exports the printer API (`printProgram`, `printProgram?`, `EmitOptions`, `leanRuntimeSource`,
naming helpers) from the files that implement it:

* `LeanRuby.Emit.Naming`  - names, reserved words, escaping
* `LeanRuby.Emit.Expr`    - expression and pattern printing
* `LeanRuby.Emit.Tail`    - tail-call loops, trampolines, in-place list accumulators
* `LeanRuby.Emit.Runtime` - the Ruby runtime source and the primitive-to-runtime table
* `LeanRuby.Emit.Adt`     - `Data.define` types and boundary guards
* `LeanRuby.Emit.Program` - wrappers, workers, header, validation

Not covered by the proofs in `LeanRuby.CoreToRuby`: everything under `LeanRuby.Emit` is tested only. -/
