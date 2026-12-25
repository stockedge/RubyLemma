# GnuCOBOL invoice (#128)

The [compiler manual](https://gnucobol.sourceforge.io/doc/gnucobol.html)
and [programmer's guide](https://gnucobol.sourceforge.io/HTML/gnucobpg.html)
are the references for the default dialect, PIC, packed decimal storage,
COMPUTE, ROUNDED and ON SIZE ERROR. The executable reference is
GnuCOBOL 3.2.0 on x86-64 Linux, with `-free -std=default -Wall -Werror -x`,
`COB_CFLAGS=-O2` and `LC_ALL=C`.

## Contract

The source is test/fixtures/ml50/cobol128/invoice.cob. The restricted
frontend records one-based inclusive declaration and computation spans,
resolves operands, targets and error fields, and lowers the reviewed
program to ML50.ExtendedIR.Cobol.Plan. A normalized source digest gates
the complete program, including the fixed control flow and display layout.
Even equivalent edits require review. Other PIC layouts, alternative
rounding modes, COPY and arbitrary expressions are outside the profile.

The external interface accepts integers from -999999 through 999999,
encoded as a sign and six digits. The Python adapter rejects other types
and out-of-range inputs before serialization. The Lean integer model also
rejects out-of-range values. Raw ACCEPT is internal and assumes canonical
records followed by a blank terminator.

An invoice charges five percent of the absolute input in cents and
restores its sign. Divide the magnitude by 20 to get whole tax cents
and a remainder. One field discards the remainder and the other adds
a cent if the remainder is at least 10. A magnitude above 99999 cents
leaves that field at its initial +7.77 and sets its error flag. The
other field updates independently. The first divergence at the positive
limit occurs at 95238 cents, producing `+999.99 0 +007.77 1`.

## Replay

Run `lake build ML50` and then `ruby tools/ml50_cobol.rb` from a clean
checkout. Use the Docker image built in ml50-profiles.yml with
ML50_COBOL_DOCKER=1, or set ML50_COBOL_PACKAGES to the Linux directory
containing the four deb files in adapters/ml50/cobol/packages.sha256.
The latter path needs GCC, libc development headers and runtime libraries
on Ubuntu 26.04. On Windows use a WSL path. The package hashes are
checked before temporary extraction. For a short native check use
`sh tools/ml50_cobol_smoke.sh` with that directory configured.

The exhaustive pass hashes 1,999,999 ordered 20-byte records including
LF per lane. An independent integer calculation, Lean, the source and
the regenerated executable must agree. Another pass compares 512
individual results with seed 128, compiles eight mutations and rebuilds
each counterexample. The reverse emitter requires a proof of equality
to the checked plan. The Lean proofs cover decimal arithmetic and
field update semantics. Parsing, physical packed-byte representation,
code emission, the native compiler and runtime remain outside these
proofs. The archive test `ruby test/ml50_cobol_test.rb` verifies selected
evidence without recompiling programs. New reports retain the full Lean
run, both GnuCOBOL enumerations, the sample and mutation batches and
the rebuilt witnesses in a seven-command log including version queries.
The validator reconstructs the native input batches and expected output
digests. The original three-command archive is readable for comparison
but cannot be bound as a new run.
