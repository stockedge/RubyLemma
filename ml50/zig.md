# Zig checked updates (#150)

Use [Zig 0.14.1](https://ziglang.org/documentation/0.14.1/) on Linux x86-64.
Run `lake build --wfail ML50.Zig`, `ruby test/ml50_zig_test.rb` and
`ruby tools/ml50_zig.rb`. The workflow pins the compiler archive digest.
The AST tool returns the byte span and value of the bound. The gate accepts
the checked-in template with only that decimal byte literal variable.
All other edits are rejected before compiling the rule. The Lean emitter
reverses the threshold comparison. The native mutation suite targets 200.

The cell is absent or points to one live, writable, unaliased byte.
An absent pointer returns Missing even when the change is absent.
An absent change returns successful null without writing. Otherwise
check the carry before checking the upper limit. Failures preserve the
cell. An accepted update writes the sum and returns the same value.
The two output fields encode result and final cell. 256 denotes null,
257 Missing, 258 Overflow and 259 Limit. To replay a reported pair,
index 0 denotes absence and index i > 0 denotes byte i-1.

The Lean proofs establish the refinement for all thresholds, failure
preservation and the successful write bound. The independent Ruby
comparison covers all 66049 input pairs at threshold 200. The abstract
cell excludes invalid addresses, pointer aliasing and concurrency.
The native driver requires matching original and emitted results in
Debug, ReleaseSafe, ReleaseFast and ReleaseSmall. Only Debug and
ReleaseSafe run the separate unchecked addition trap test. No claim
is made about unsafe overflow in other modes. A failed build cannot
count as mutant detection. Compiler and runtime verification remain
separate from the Lean proof.
