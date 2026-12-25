# Swift struct and enum decisions (#126)

The `swift613-decision/1` profile pins Swift 6.1.3 in Swift 6 mode for
Linux x86-64. It uses the compiler's typed AST ranges and SILGen for
the reviewed [source](../test/fixtures/ml50/swift126/decision.swift).
The normalized source, SILGen and typed AST hashes must match. Before
hashing the AST, the frontend replaces process addresses in anonymous
accessor declarations and opaque interpolation expressions with `ADDR`.
The AST supplies
types, one-based source positions, the audit increment and cap. The
frontend cross-checks the cap in SIL and verifies a signed overflow
check in the unoptimized checked function. It rejects other inputs.
The textual compiler formats are version-specific.

The reference follows the Swift language guide on
[optionals](https://docs.swift.org/swift-book/documentation/the-swift-programming-language/thebasics/),
[classes and structures](https://docs.swift.org/swift-book/documentation/the-swift-programming-language/classesandstructures/)
and [overflow operators](https://docs.swift.org/swift-book/documentation/the-swift-programming-language/advancedoperators/).

* A missing role yields missing. A member accepts wrapped values from zero
  through 500. A reviewer accepts all nonnegative wrapped values.
* Copying the request preserves its original amount. Updating the copy
  with &+ wraps at signed 64-bit bounds. The audit object is shared and
  its increment is visible through the original request.
* A separate checked sum uses ordinary addition even when the role is nil.
  The batch driver uses addingReportingOverflow to identify trap candidates.
  Every candidate must also trap in its own child process with SIGILL.
  The oracle independently enumerates the expected operand pairs.
  A safe control must return 42. The signal check is specific to this target.

The 198 fixed and 314 seed-126 generated inputs run with -Onone and -O.
The original and emitted binaries each exercise eight invalid wire values.
Four ill-typed programs must fail compilation. Eight changed programs must
disagree under -Onone and reproduce their witnesses under -O.

Lean reuses signed modular arithmetic from GoFee. It proves range, checked
overflow, agreement for ordinary sums, optional exit, the difference
between role predicates and a heap update with a frame property. The
emitter specializes away the local request and audit allocation. These
proofs do not cover compiler lowering, general Swift memory management,
arbitrary aliasing or the machine implementation of traps.

## Replay

On Ubuntu 26.04 amd64 install swiftlang and libswiftlang 6.1.3-4build1,
libncurses6, gcc, libc6-dev, binutils and Python 3. Use the repository
Lean toolchain and Ruby. On Windows the helper invokes WSL. Set
ML50_SWIFT_ROOT to the Linux root of the extracted packages if they are
outside the default installation. The local replay used a temporary
memory-backed directory. The workflow builds a separate container.

```sh
lake build ML50
ruby tools/ml50_swift.rb > .lake/swift126-report.json
ruby test/ml50_swift_test.rb
```
