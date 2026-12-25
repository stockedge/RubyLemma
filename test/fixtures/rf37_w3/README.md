# RF37.W3 neutral saved counterexamples and RSpec replay

This directory contains neutral, synthetic fixtures for Issue #37 RF37.W3.
No customer, employer, tenant, or proprietary source or data is included.

The saved records live in the Issue #199 defect portfolio at
`rails_formal/defects/rf37_w3_regressions.json`. Each record stores:

- the original minimization seed;
- the minimized action sequence and action digest;
- the input values/domain and property text digest;
- the explicit initial SQLite database rows;
- independently authored expected buggy and fixed actual observations,
  including final database rows; and
- the exact RSpec and replay command lines used for independent reproduction.

`neutral_db_app.rb` replays the action sequences against real ActiveRecord
8.0.5.2 + SQLite in-memory tables in buggy and fixed modes.
`spec/regression_spec.rb` is the independent RSpec regression that asserts the
saved expected observations. `replay_cli.rb` is a separate-process replay
oracle used by the evidence verifier.

The target properties are synthetic reproductions from RF37.W2:

- cross-tenant manager approval (`two_tenant_authorization`);
- duplicate approval debiting the balance twice (`double_approval`); and
- stale-read concurrent commit exceeding the annual total (`toctou`).

The saved traces reproduce individual violations. They are not exhaustive
state-space proofs, and PostgreSQL, multi-process scheduling, HTTP/controller
stacks, and general Rails/Ruby refinement are out of scope.
