# C++20 value-record fee profile for #112

The independent Ruby checker enumerates 131,072 orders for the original
program and each of six mutations. It verifies the first differing order,
both results and the total difference count per mutant. It also checks
the compiler flags and output digests of the 16 native runs, including
the six out-of-range orders appended to each reverse run.

Run `lake build ML50` and `ruby tools/ml50_cpp.rb` from the repository root.
Python 3.12, G++, Clang++, libstdc++, libasan and libubsan are required.
Windows uses WSL with an optional ML50_WSL_LLVM path to an extracted LLVM 21
usr tree. The clean Linux replay used G++ 15.2.0 and Clang++ 21.1.8.
The runner also permits G++ 13.3.0 and Clang++ 18.1.3 for CI. That pair
has not yet been verified. Both compile with
`-std=c++20 -Wall -Wextra -Werror -pedantic-errors -O2 -fexceptions`.
G++ adds `-fsanitize=undefined -fno-sanitize-recover=all`.

## Rule and observable effects

The [fixture](../test/fixtures/ml50/cpp112/fee.cpp) uses the
[C++20 standard](https://www.iso.org/standard/79358.html), particularly
[conv.prom], [over.match], [class.dtor], [except.ctor] and [basic.life].
The target has eight-bit unsigned char and 32-bit int. The quantity and
unit price arrive by value. A zero quantity raises integer exception 9.
Otherwise multiply the promoted bytes. The retail surcharge is 5 below
500 and 3 from 500. The business overload adds 7.

Each invocation owns two distinct live integer cells initialized to zero.
The inner guard appends 2 and the outer guard appends 1 to the decimal
destruction trace. On a throw, the handler records the trace before
the outer destructor runs. The output triple is fee, final trace and
trace copied by the handler. Thus the exceptional result is `-9 21 2`.
The [reverse wrapper](../formal/ML50/CppFee.lean) creates fresh cells and
rejects non-byte fields or flags outside 0 and 1 with `-10 0 0`.

## Coverage and limits

The [typed tree](../adapters/ml50/cpp/fee.ast) constrains declaration order,
reference bindings, conversion nodes, resolved overloads and control flow.
The recognizer records source byte ranges. Constants become the parameters
of a closed plan whose equality to the proven plan is checked by Lean.
The profile excludes arbitrary user-defined conversions, escaping references,
aliasing of the output cells, custom exception types and throwing destructors.

All 131072 inputs are enumerated in order of quantity, unit price and flag,
each ascending with flag varying fastest. The [replay](../audit/ml50-cpp-112.json)
stores SHA-256 over ASCII lines terminated by LF. Each line contains three
decimal fields separated by one space. The runner checks each result directly
before storing the digest. Clang++ runs every mutant across that domain.
G++ replays the first witness of each mutant. Negative probes separately
require rejection of ambiguous overloads, unknown names and a reference
escaping a local scope, and an AddressSanitizer stack lifetime diagnostic.

Kernel proofs cover the fee plan, integer bound and modeled unwind order.
The Clang frontend, recognizer, compiler runtimes, reverse printer, harness
and operating system are outside the proof. A local run supplies no trusted
release signature or hosted CI result. Shared evidence review remains open.
