# ML50 CFG/SSA/Loop and Numeric IR (#96, #101)

This directory holds the language-independent IR artifacts for ML50-11 (#96) and ML50-16
(#101). The Lean definitions and proofs live in:

- `LeanRuby/IR/Cfg.lean` — scalar CFG, structural well-formedness, SSA checks, finite dominance
  dataflow, back edges/natural-loop outline, fuel-bounded interpreter, divergence example, loop
  invariant proofs, explicit alias-mutation rejection.
- `LeanRuby/IR/Numeric.lean` — fixed-width wrapping and overflow, floor/truncating division and
  modulo, profile admission, IEEE-754 special-value classification, half-ulp rounding bound,
  exact scaled decimal arithmetic, rank-2 indexing, and broadcast compatibility.

The machine-readable schema and fixtures are:

- `ml50_ir/schema/cfg-ssa.schema.json`
- `ml50_ir/schema/numeric.schema.json`
- `ml50_ir/fixtures/cfg_ssa.json`
- `ml50_ir/fixtures/numeric.json`
- `ml50_ir/BOUNDARIES.json` — proved facts, tested-but-not-proved facts, undecidable boundaries,
  unsupported cases, and the trusted base.

## Run the oracle

```sh
lake env lean --run test/ml50_ir_oracle.lean
```

This prints the kernel-evaluated CFG/SSA/loop and numeric results as JSON. The independent
differential test is:

```sh
ruby -w test/ml50_ir_oracle_test.rb
```

It validates the fixtures against the schemas, compares the Lean oracle with the fixtures, and
executes Ruby/Python/Node/C/Java oracle programs for the supported runtime profiles.

## Scope statement

No universal termination claim is made. A `timedOut` outcome is recorded when the fuel budget is
exhausted; it is never converted into a returned value. IEEE finite rounding is tested against
real runtimes but is not proved end to end. Alias mutation is rejected in the scalar subset and
delegated to the Memory IR (#99). See `BOUNDARIES.json` for the complete list.
