# ML50 IR implementation (issues #97, #98, #100)

Base: `3e25f99` (`agent/ml50-ir-b`). This document records the bounded claims,
the machine-readable evidence produced by the runner, and the exact commands.
It does not claim DBMS internals or a full language concurrency model.

## Scope and criteria

| Issue | Criterion | Implementation | Bounded claim |
|---|---|---|---|
| #97 | `ML50-IR-12-EFFECT` | `lib/rails_formal/ml50_ir/effect_state.rb`, `Rails/ML50/EffectState.lean` | Pure-call frame preservation, ordered effect/transaction traces, ITF export/replay, rollback vs partial-commit vs unknown classification, explicit external/async boundaries. |
| #98 | `ML50-IR-13-RELATIONAL`, `ML50-IR-13-DIFFERENTIAL`, `ML50-IR-13-ISOLATION` | `lib/rails_formal/ml50_ir/relational.rb`, `lib/rails_formal/ml50_ir/pg_wire.rb`, `Rails/ML50/Relational.lean` | Admitted SQL subset with bag/three-valued semantics; live SQLite (`node:sqlite`) and live PostgreSQL simple-query differential where available; explicit dialect and isolation labels; unsupported SQL fails closed. |
| #100 | `ML50-IR-15-CONCURRENCY`, `ML50-IR-15-REAL-PROBE` | `lib/rails_formal/ml50_ir/concurrency.rb`, `Rails/ML50/Concurrency.lean` | Bounded exhaustive interleavings over two-thread finite programs, race candidates, deadlock/lost-update counterexamples with schedule replay, safety/liveness separation, and a real Ruby thread probe for the specified lost-update schedule. |

## Commands

```sh
# Focused IR tests (PostgreSQL is skipped when the DSN is not set)
ruby test/ml50_ir_test.rb

# Full local evidence including live PostgreSQL when configured
RAILS_FORMAL_POSTGRES_DSN=postgres://postgres:postgres@127.0.0.1:5432/rails_formal_test \
  ruby tools/ml50_ir_check.rb --output tmp/ml50_ir_evidence.json

# Lean modules used by the tests
lake build Rails.ML50.EffectState Rails.ML50.Relational Rails.ML50.Concurrency

# Optional real Quint check (the runner records blocked_external when absent)
quint typecheck rails_example/quint/ml50_effect_state.qnt
quint verify rails_example/quint/ml50_effect_state.qnt --max-steps=8
```

The runner records the current commit, branch, toolchain versions, seed,
input SHA256 values, criterion statuses, external blocks, and explicit
assumptions/boundaries. It does not write the evidence file unless `--output`
is supplied.

## Evidence statuses

* `passed` means the bounded local checks ran and matched.
* `failed` means a mismatch, property violation, unsupported regression, or a
  contradictory classification was observed.
* `unsupported` means the construct is outside the admitted IR and was not
  approximated.
* `blocked_external` means a required external tool/server is unavailable (for
  example Quint or PostgreSQL); it is never promoted to a pass.
* `unknown` means the bound was exhausted or the memory model is outside the
  implemented profile; it is never promoted to a pass.
* `empty_domain` means no threads/queries/tables were supplied; it is never
  promoted to a pass.
* `timeout` means the bounded operation exceeded its wall-clock limit; it is
  never promoted to a pass.

## Assumptions, TCB, and unsupported intervals

* Effect handler responses are caller-supplied. No DBMS, HTTP client, wall
  clock, job runner, or Rails request lifecycle is modeled by #97.
* Async enqueue records only the enqueue event; continuation execution is an
  explicit boundary.
* Transaction commit acknowledgements are abstract success/failure/lost-ack
  outcomes, not DBMS commit internals.
* The SQL subset excludes `SELECT *`, outer joins, correlated subqueries,
  `HAVING`, `LIMIT/OFFSET`, `UNION`, arithmetic, nested aggregates, collations,
  indexes, and planner behavior. `ORDER BY` NULL placement is dialect-specific
  and dialect-sensitive queries are not compared across backends.
* PostgreSQL observations are per-run and per-backend. SQLite observations are
  never used to infer PostgreSQL row locking, isolation, or deadlock behavior.
* Concurrency semantics are sequential consistency over finite static threads.
  `relaxed` memory is reported as `unknown`; no CPU or Ruby VM memory model is
  claimed. Liveness assumes a fair scheduler; safety does not.
* The real Ruby probe is a schedule-specific observation on MRI (`RUBY_ENGINE`
  is recorded). It is not evidence for JRuby, TruffleRuby, relaxed hardware, C
  extensions, or a general race detector.
* Lean modules contain no `sorry`, `admit`, or project-local axioms. The Lean
  proofs cover the interpreter trace/frame facts, bag/3VL algebra, and the
  finite two-thread model; they do not cover arbitrary Ruby or SQL.

## Negative tests

`test/ml50_ir_test.rb` includes explicit negative cases for trace mismatch,
unsupported SQL, race/ordering property violations, state-bound exhaustion
(`unknown`, not pass), wall-clock timeout, and empty domains. The runner also
computes a deliberately mismatching ITF replay and requires it to fail.
