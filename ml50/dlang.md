# D invoice slices (#152)

Target DMD 2.109.1 and LDC 1.39.0 on Linux x86-64 with bounds checks
enabled. Run `lake build --wfail ML50.DLang`, `ruby test/ml50_dlang_test.rb`
and `ruby tools/ml50_dlang.rb`. Both compilers are required.
The DMD JSON gate checks the struct fields, method and line span.
The exact template check constrains the body, including @safe.
Only the two equivalent comparison spellings produced by this fixture
and its Lean emitter are tested. The frontend does not import arbitrary
D ASTs or reason about unsafe memory.

The invoice has a 32-bit unsigned base and an immutable view of four
charges. Reject reversed or out-of-bounds intervals before slicing.
For a valid half-open interval, add each charge with unsigned wrap.
A result less than the previous amount indicates carry. Throw overflow
on the first carry. The reference implementation sums the entire slice
in unbounded integers, which is equivalent for nonnegative charges.
The Lean proof covers lists of any length and arbitrary unsigned words.
It assumes the modeled exception and slicing behavior of the runtime.

At base 9fddd4e the in-memory run produced 451 successes, 284 overflow
exceptions and 1029 range errors, all matching the independent Ruby
specification. The driver checks six compiled mutants per compiler.
Compiler JSON format, native execution, exception correspondence and
mutant detection still require an actual compiler run.
