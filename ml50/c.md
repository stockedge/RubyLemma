# C17 packet profile for #111

Run `lake build ML50` and `ruby tools/ml50_c.rb` at the repository root.
The harness needs Python 3.12 and Linux x86-64 with GCC, Clang, libasan and
libubsan. On Windows the runner uses WSL and optionally ML50_WSL_LLVM for
an extracted LLVM 21 usr tree. The replay used GCC 15.2.0 and Clang 21.1.8.
The workflow also allows GCC 13.3.0 with Clang 18.1.3. This second pair
still requires a hosted replay. The checked flags are
`-std=c17 -Wall -Wextra -Werror -pedantic-errors -O2`. GCC adds
`-fsanitize=undefined,bounds -fno-sanitize-recover=all`. Isolated fault
probes use -O0, AddressSanitizer and stack scope checks.

Both compilers run the emitted code with seven out-of-range inputs, a
short packet and a null pointer. The report retains all 18 guard results.
The Ruby checker independently computes the 316 expected values, including
the signed overflow boundary and unsigned wraparound. It checks the first
counterexample for each mutation and the stdout hashes of all 20 native
runs against the compiler and flags in the preceding build log. The seven
expected diagnostics require nonzero exits and nonempty stderr. These
checks still require a trusted execution record for release.

## Contract and frontend

The [C17 standard](https://www.iso.org/standard/74528.html) is the target.
The profile fixes eight-bit bytes, 32-bit int and unsigned, two's complement
and 64-bit long long. It uses 6.2.4 for lifetime, 6.3.1 for conversions,
6.5 for expression evaluation, 6.5.2.1 for subscripts and 6.5.14 for logical OR.
The [fixture](../test/fixtures/ml50/c111/lookup.c) receives four bytes by value.
Reject any signed index outside 0 through 3 before reading data, returning
2^32. For an in-range index, add its byte and the delta byte as promoted
integers. The mathematical sum of offset and these bytes must fit a signed
int, otherwise return 2^32 + 1. Add the seed modulo 2^32 on success.

The [Clang AST](https://clang.llvm.org/docs/IntroductionToTheClangAST.html)
retains implicit conversions, declaration references and byte ranges needed
by this check. The frontend recognizes one reviewed [tree](../adapters/ml50/c/bounds.ast)
and extracts its bounds, integer limit and error codes into the typed Plan
used by [ML50.CBounds](../formal/ML50/CBounds.lean). Changes to evaluation
order, types or casts require separate review. LLVM optimization output
would lose source distinctions needed by that recognizer. A future
[CompCert C](https://compcert.org/man/manual005.html) integration would
require relating its semantics to Plan and validating its own frontend.
There is no CompCert proof in this replay.

## Verification boundary

The lowered Plan must equal the checked Plan in the kernel. The proofs
cover bounds, valid indexing, promoted addition, guarded signed addition
and the modular result. The reverse emitter is restricted to that Plan.
Its wrapper checks null, length, input widths and byte values before
narrowing. Rejection returns 2^32 + 2. Callers must supply a live readable
buffer of the declared extent. A length check cannot establish provenance.
Unsequenced side effects and escaping local addresses are rejected through
Clang diagnostics. Negative sanitizer tests run in separate processes.
No result of undefined behavior is used as a reference value.

The [replay](../audit/ml50-c-111.json) includes typed nodes, input vectors,
GCC and Clang results for source and reverse, Lean results, independent
mathematical observations, cross-compiler mutant witnesses, command hashes,
proof statements and axioms. The interpreter for this by-value packet
does not model a general C heap. The free_invalidates theorem concerns
the separate ML50.Memory model. Its relationship to native stack lifetime
is empirical. AST recognition, the C printer, compiler behavior, runtime,
harness and environment remain outside the kernel proof. Hosted CI, signed
attestations and shared release verification are still outstanding.
