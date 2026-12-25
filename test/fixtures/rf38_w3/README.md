# RF38.W3 neutral mutation evidence fixtures

These files are neutral, synthetic fixtures for Issue #38 RF38.W3. They
contain no customer or internal data. The target is the checked-in neutral
approval app from the #47 evaluation plan
(`test/fixtures/evaluation/neutral/approval.rb`).

- `approval_policy.md`: independent normative policy wording for the approval
  fixture. It is referenced by the approved expectation spec, not by the
  implementation tests.
- `neutral_approval_test.rb`: baseline Minitest method (`normal`). It covers
  blocked requests, negative amounts, and the equal/over-limit boundaries, but
  intentionally does not cover self-approval so PBT has an incremental role.
- `neutral_approval_contract.json` / `run_pbt.rb`: generated property test
  method (`pbt`) over the same target. It covers self-approval and boundaries,
  while its input domain excludes negative amounts so the normal method has an
  incremental role.
- `independent_oracle.rb`: executes the cases from the digest-bound approved
  expectation spec in a separate process and returns raw observations; it never
  returns or accepts a pass/fail self-report.
- `rails_formal/evidence/rf38_w3_expectation.json`: approved independent
  expectation spec for the fixture.
- `rails_formal/evidence/rf38_w3_plan.json`: RF38.W3 plan binding the neutral
  target, cohorts, methods, #199 priority defect catalog, #47 neutral
  evaluation plan, and evidence criteria.
