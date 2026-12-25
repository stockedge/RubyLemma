# Review fixtures for #36, #37, #38

These are neutral, synthetic leave-approval fixtures. They contain no customer
or internal policy data.

- `neutral_leave.rb` / `neutral_leave_test.rb`: real Ruby implementation and
  Minitest checks for authorization, boundary, state transition, transaction
  effects, and converter argument order.
- `neutral_leave_pbt_contract.json` / `run_neutral_pbt.rb`: generated property
  test over the same implementation.
- `neutral_leave.qnt`: finite Quint model checked by real TLC.
- `NeutralLeave.lean`: real Lean theorem used as a proof oracle.
- `inductive/*.lean`: real Lean init/closure/implication obligations for the
  #37 inductive adapter.
- `expectation_*.json`: independently approved expectation specs. The
  `approval.subject_sha256` binds the expectation body.
- `neutral_oracle.rb`: a separate-process implementation oracle.
- `issue_36.json`, `issue_37.json`, `issue_38.json`: exact current GitHub issue
  bodies captured by `gh issue view --json ...`. They are inputs to the S1
  synchronization gate; the test parses 14 current conditions per issue
  (original C1-C4, R1-R5, G1-G4, S1).
- `run_lean_obligations.rb`: wrapper used only as a reproducible command for
  the Lean inductive execution evidence.

The checked tests map criteria as follows:

| Criterion group | Test |
| --- | --- |
| #36 C1-C4, R1-R5 | `test/review_36_37_38_test.rb` (`test_36_*`) |
| #37 C1-C4, R1-R5 | `test/review_36_37_38_test.rb` (`test_37_*`) |
| #38 C1-C4, R1-R5 | `test/review_36_37_38_test.rb` (`test_38_*`) |
| #36/#37/#38 S1 | `test/review_36_37_38_test.rb` (`test_s1_*`) |

G1 evidence binding, G3 hosted clean-checkout execution, and G4 independent
review remain pending in the assurance ledger. This fixture pack does not
close any GitHub issue and performs no GitHub mutation.
