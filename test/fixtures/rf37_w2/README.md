# RF37.W2 neutral positive/negative fixtures

These fixtures are synthetic and contain no customer, tenant, or proprietary
data. They exercise three neutral violation classes required by RF37.W2:

- `two_tenant_authorization`: a manager of another tenant must not approve a request.
- `double_approval`: approving an already approved request must not debit again.
- `toctou`: a stale read must not commit two approvals beyond the annual total.

Files:

- `expected.json`: independently authored expected property signatures, minimized
  action/value pairs, fixed-mode safe expectations, and final state values.
- `app_oracle.rb`: stateful buggy/fixed application oracle.
- `model_oracle.rb`: separate functional transition model oracle.
- `validator.rb`: independent operation-contract/domain/precondition validator.
- `replay_cli.rb`: separate-process replay oracle used by the independent
  verification assertions.

The tests assert that shrinking preserves the same property signature on both
independent oracles, rejects candidates that swap to a different exception,
invalid state, out-of-domain input, or different property hash, and reports the
search bound and unexplored region instead of claiming an exhaustive search.
