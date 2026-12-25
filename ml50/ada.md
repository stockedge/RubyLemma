# Ada 2022 approval (#130)

The reference language is Ada 2022. Relevant RM sections cover
[integer types](https://www.adaic.org/resources/add_content/standards/22rm/html/RM-3-5-4.html),
[type conversions](https://www.adaic.org/resources/add_content/standards/22rm/html/RM-4-6.html)
and [preconditions and postconditions](https://www.adaic.org/resources/add_content/standards/22rm/html/RM-6-1-1.html).
The executable target is GNAT 15.2.0 on x86-64 Linux. Both passes force
recompilation with `-gnat2022 -gnata -gnato -gnatwe` and use `-O0` or `-O2`.

## Approval contract

Inputs are three signed 32-bit integers. Convert request and limit to
the subtype 0 through 1000 and the current ticket to 0 through 255.
An invalid conversion yields Constraint_Error, even if the limit is
zero. The addition uses the modular type. Incrementing 255 yields zero,
whereas converting 256 fails. Only after all declarations succeed does
a zero limit trigger Assertion_Error. Otherwise return the incremented
ticket and approve exactly when the request is within the limit and the
new ticket is nonzero. A false postcondition also raises Assertion_Error.

The frontend recognizes the ten declarations, contracts, statements and
calls in test/fixtures/ml50/ada130/approval.adb, recording one-based
inclusive spans and lowering five parameters to ML50.ExtendedIR.Ada.Plan.
The normalized source digest fixes all remaining syntax, types, bindings,
control flow and exception handlers. Other programs, overloads, arbitrary
input strings and disabled assertions are outside this profile.
The reverse emitter requires the checked plan. It reorders two pure
Boolean operands. The Lean proofs cover the modeled rules and this
reordering. They do not verify the parser, code emitter, GNAT or runtime.

## Replay

Run `lake build ML50` and `ruby tools/ml50_ada.rb` from a clean checkout.
Use ML50_ADA_DOCKER=1 with the image in ml50-profiles.yml or set
ML50_ADA_PACKAGES to a Linux directory containing the three deb files
in adapters/ml50/ada/packages.sha256. On WSL provide the Linux path.
The package replay assumes Ubuntu 26.04 with GCC 15 and libc headers.
The native runner checks hashes before extraction in temporary storage.

The 1,296 boundary combinations include both Integer extrema.
Seed 130 adds 512 distinct valid cases. Compare the Lean model, original
and regenerated GNAT programs at both optimization levels against the
integer rule. Six additional out-of-range inputs exercise the Lean wire
guard. Each of eight source mutations is compiled at -O0 and its first
counterexample is rebuilt at -O2. Run `ruby test/ml50_ada_test.rb` to
inspect archived evidence without recompilation.
