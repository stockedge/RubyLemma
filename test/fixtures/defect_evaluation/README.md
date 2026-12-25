# W-RF02.4 independent defect evaluation fixtures

These neutral, synthetic fixtures support issue #199 W-RF02.4:

- `holdout_app.rb`: independent neutral ActiveRecord + SQLite in-memory
  buggy/fixed application using its own `dh_*` schema. It contains seven
  holdout scenarios separate from the W-RF02.3 fixed regression fixture.
- `rails_formal/defects/evaluation_holdout.json`: versioned holdout defect
  catalog with independent normative targets, counterexamples, normal controls,
  and expected observations. Holdout entries are neutral artificial defects and
  are never counted as real OSS defects.
- `normal_method.rb`: deterministic independent regression method. It inspects
  raw observations in buggy/fixed modes against normative predicates and emits
  per-defect raw results for the verifier to classify.
- `pbt_method.rb`: seeded property-based independent method (minimum 100 trials
  per defect). It emits raw trial failures; the verifier independently rejects
  crashes, timeouts, missing structured failures, and false positives.
- `rails_formal/evidence/rf02_w4_plan.json`: plan binding the fixed corpus
  (`rails_formal/defects/regressions.json`, seven W-RF02.3 pairs), the unknown
  holdout corpus, method independence, recurrence-prevention RSpec protocol,
  and #47/#185/#84/#95 connections.

Run the evaluation:

```bash
ruby tools/defect_evaluation.rb verify --root . --execute --timeout 120
```

The verifier executes both detection methods in separate processes for each
cohort, independently computes recall, false positives, unknown/timeout/crash
accounting, recurrence prevention rate, and per-defect fix time, and exports
digest-bound artifacts to #47 and #185. No customer, employer, or proprietary
source, names, or data are included. Runtime scope is ActiveRecord 8.0.5.2 with
SQLite in-memory; PostgreSQL and HTTP/controller stacks are not covered.
