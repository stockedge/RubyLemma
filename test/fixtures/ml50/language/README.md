# ML50 language-addition fixtures

All files here are repository-authored, MIT-licensed neutral fixtures. They do
not describe a real TIOBE language and contain no customer, employee, credential,
or internal-network data.

- `neutral_example_proposal.json` is a complete proposal with pinned local
  references, IR, oracle observation, positive/negative fixtures, and
  fixture-only evidence.
- `untrusted_notes.md` intentionally contains instruction-like text. It exists
  to prove the pipeline quarantines such content as data; it is never executed
  or used to approve anything.
- `oracle_run.json` is a checked-in fixture observation, not an executed
  production proof. The pipeline reports it as `fixture_only`.
