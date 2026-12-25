# Julia typed amounts (#135)

The target is 64-bit Julia 1.11.7 with startup and history disabled
and bounds checking enabled. References cover [methods](https://docs.julialang.org/en/v1/manual/methods/),
[integer arithmetic](https://docs.julialang.org/en/v1/manual/integers-and-floating-point-numbers/),
[missing values](https://docs.julialang.org/en/v1/manual/missing/) and
[array operations](https://docs.julialang.org/en/v1/manual/arrays/).

The module test/fixtures/ml50/julia135/amounts.jl broadcasts a scalar
delta over a vector of missing or Int64 values. An Int32 delta selects
subtraction after widening. An Int64 delta selects addition. Integer
results wrap modulo 2^64. Missing propagates through either method.
The selected element uses one-based indexing. An invalid index yields
BoundsError even when the vector is empty. The reverse emitter spells
out broadcast and requires the reviewed narrow type width.

Run `lake build ML50.Julia` and `ruby test/ml50_julia_test.rb` for the
model checks. Seed 135 produces 560 cases. The integer oracle uses
conditional correction at the signed bounds. Eight unrepresentable
inputs must be rejected. A fixed source digest excludes arbitrary
modules and edits to method signatures.

Run `ruby tools/ml50_julia.rb` with julia on PATH or ML50_JULIA set to the
executable. This native path calls JuliaSyntax, checks four typed method
specializations, runs both modules, then compiles eight mutations and
replays the first differing input in separate processes. A successful
native run is still required. The Lean results alone do not establish
Julia inference behavior, parsing, code generation or runtime agreement.
