# Neutral four-method evaluation (#47)

This directory is the executed report for the six checked-in neutral business
fixtures in `test/fixtures/evaluation/neutral/`. It does not contain a human
study, a customer application, or an unpinned OSS checkout.

## Reproduce

On this checkout (Ruby 4 + Lean 4.36 + RubyCore built + Z3 Python + `python3`):

```sh
PYTHON_BIN=/path/to/python3 ruby tools/evaluate_neutral_matrix.rb \
  --output external_evaluations/neutral_matrix
ruby test/neutral_matrix_replay_test.rb
```

The tool writes `matrix.json` (the executed schema-2 document), one pinned
artifact per application/method/mode under `artifacts/`, the generated vectors
under `vectors/`, and `report.json` after `RailsFormal::EvaluationMatrix`
validates every run, seed, repetition, source pin, holdout/train binding,
artifact result hash, per-mutant result, and artifact hash. Only files
referenced by the matrix are part of the run. The replay test separately
loads each mutated Ruby file, invokes its public method by reflection, and
recounts CRuby outcomes on the recorded mutation inputs.

## What ran

- `normal`: the checked-in independent holdout vectors on CRuby 4 and on the
  vendored RubyCore interpreter.
- `pbt`: 60 seeded generated vectors per seed on CRuby 4 and RubyCore. The
  generator is seeded by the recorded seeds; the expected values come from a
  separate reference implementation in the tool.
- `model`: Z3 checks of the reduced invariants encoded in
  `test/fixtures/evaluation/neutral/check_model.py`.
- `theorem`: Lean kernel check of
  `test/fixtures/evaluation/neutral/NeutralTheorems.lean`.
- Mutants: three textual mutants per fixture, evaluated once per application
  against the holdout and the first seeded property vectors. A mutant is
  "killed" when the method observes the changed behavior.
  An unexpected ArgumentError on a valid input counts as a mismatch for
  that input. Missing results, timeouts and process failures abort the
  measurement. The coverage harness must confirm every unmutated vector.

`without_translation` and `with_translation` are compared for each method. For
normal/PBT, the translation is the RubyCore interpreter path. For model and
theorem, the without-translation cell is `not_applicable` because no formal
model exists without writing it.

## Current recorded result

See `report.json` for the authoritative numbers. At the recorded versions
(Ruby 4.0.10, RubyCore 0.01/Lean 4.36.0, Z3, Lean 4.36.0):

- 6/6 applications valid, all six categories present.
- normal mutation score 15/18; PBT mutation score 16/18.
- Combining both methods detects 17/18 in both modes. PBT adds
  `auth-m2` and `conc-m3` to the normal suite. Only the normal suite
  detects `appr-m3`. These counts use the union of the recorded mutant
  IDs, with each mutant counted once.
- translation on/off has no runtime delta on these fixtures (RubyCore matches
  CRuby on the recorded vectors); this is a preservation result, not evidence
  that translation finds more defects.
- model and theorem cells are counted as passed; their mutation score is not
  measured (`0/0`) and is never reported as a mutation result.

## Limitations and external evidence

- The fixtures are neutral and tiny. This is not a multi-application OSS
  evaluation; a pinned OSS checkout is recorded only as an external target when
  a real clone/revision is supplied.
- A killed mutant is a known injected counterexample, so the report sets
  `known_counterexample_only: true` and never claims general defect-discovery
  success.
- Semantic extraction accuracy measures the method surface recovered by Prism
  against runtime reflection, not full business-semantic extraction.
  Reduced Z3 and Lean checks have no such measurement. Each deterministic
  result is reused across both seed rows and counts as one execution per
  application for Z3 and one shared file check for Lean.
- RubyCore does not emit line coverage; the coverage recorded in
  `with_translation` is the source coverage observed on the same vectors.
- Human comprehension is not measured here. See
  `external_evaluations/comprehension_protocol/`.
