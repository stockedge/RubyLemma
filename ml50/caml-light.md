# Caml Light recursive classifier (#142)

Target [Caml Light 0.75](https://caml.inria.fr/caml-light/release.en.html)
on a 32-bit host with the [31-bit integer representation](https://caml.inria.fr/pub/docs/manual-caml-light/node13.html).
Run `lake build --wfail ML50.CamlLight`, `ruby test/ml50_caml_light_test.rb`,
then `ruby tools/ml50_caml_light.rb` with camlc and camlrun from that installation.
Do not substitute OCaml. The runner checks the compiler version and exercises
both extrema. The correctness of the compiler and runtime pair is assumed.

The tree contains signed leaves, explicit errors and binary forks. Visit
fork children left to right using nested let expressions. Emit F on fork
entry, L on leaf entry and E before raising Bad. Stop on the first error.
Otherwise reduce the sum modulo 2^31 to the signed range and classify by sign.
The Ruby oracle uses an explicit stack and one reduction. Lean compares
recursive evaluation with success and failure continuations for all trees.
The three shapes over all pairs of eleven atoms yield 363 generated calls.
The native driver compares every trace and value and requires counterexamples
for four compiled mutants affecting arithmetic, sign, error code and order.

Only fixture calls are generated from Lean. No source parser, arbitrary
Caml Light lowering, full round trip or trusted native execution is claimed.
Runtime availability and the compiler's overflow behavior require direct
confirmation on the pinned target. The proofs concern abstract execution.
