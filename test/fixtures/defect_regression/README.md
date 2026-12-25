# W-RF02.3 neutral buggy/fixed defect regression fixtures

These fixtures contain only neutral artificial defect pairs for issue #199
W-RF02.3:

- `authorization_omission` (P0)
- `tenant_boundary` (P0)
- `boundary_value` (P1)
- `double_approval` (P0)
- `partial_commit_rollback` (P0)
- `retry_duplication` (P0)
- `toctou_race` (P0)

`neutral_buggy_fixed_app.rb` is a small ActiveRecord + SQLite in-memory
application with an explicit `mode` argument (`buggy` or `fixed`) per replay.
The six P0 classes are the critical classes registered in
`rails_formal/defects/priority_classes.json`; `boundary_value` is included as an
additional P1 pair. Every pair has a counterexample, an independent normal
control, and fixed-mode observations authored in
`rails_formal/defects/regressions.json`.

`tools/defect_regression_oracle.rb` runs one pair in a separate process and
`tools/defect_regression.rb verify --execute` runs the full W-RF02.3 pipeline:
buggy/fixed reproduction, normal control in both modes, RF37 counterexample
minimization and rerun, generated failing RSpec on buggy vs passing RSpec on
fixed, and seeded property tests (at least 100 trials).

No customer, employer, proprietary source, names, or data are included. These
pairs are synthetic neutral fixtures and are never counted as real OSS defects.
The runtime boundary is ActiveRecord 8.0.5.2 with SQLite in-memory; PostgreSQL,
HTTP/controller stacks, and general Rails/Ruby refinement are not covered.
