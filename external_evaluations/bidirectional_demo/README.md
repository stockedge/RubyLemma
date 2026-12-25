# Bidirectional compiler demonstration (#48)

Reproduce:

```sh
ruby tools/architecture.rb bidirectional --rails --require-verified \
  --output external_evaluations/bidirectional_demo/report.json
ruby tools/compare_bidirectional_mutations.rb > external_evaluations/bidirectional_demo/mutations.json
ruby test/bidirectional_mutations_test.rb
```

Recorded result:

- `paid_leave` and `authorization` each run shared vectors through the
  original or reference Ruby path and the generated Ruby path.
  `policy_features` runs one Ruby path against expected values.
  All three Lean vector files pass within their reduced specifications.
- `rails_boundary` is `passed`: the Action Pack request test loads
  `rails_example/app/verified/authorization.rb` and `paid_leave.rb` and passes
  10 real controller requests under Rails/Action Pack 8.0.5.2. The tenth
  repeats an approval. The employee's balance and single approval audit
  event must survive the retry unchanged.
- the report records the generated artifacts, their hashes, the Lean theorem
  links, and the guarantee scope for each core.

## Paired fault injection

The separate [mutation report](mutations.json) records four matched edits
on each implementation. Both paths detected 4/4 on shared valid inputs.
The same input IDs exposed each fault on both paths. Crediting used days
and reversing the carryover cap preserved the original excess-use and
zero-balance guards. The authorization edits denied approval at the exact
limit and inverted the self-approval identity check.

These are runtime observations on temporary Ruby copies. No mutated
program is covered by the original Lean proofs. The policy-features core
has only one Ruby implementation and is excluded from paired sampling.
The comparison fields in the core specs describe the original baseline.

## Limits

- no universal Ruby <-> Lean round trip;
- runtime equality is differential evidence over recorded vectors;
- the printer/emitter and LeanRuntime guards are tested, not kernel-proved;
- controllers, ActiveRecord, database engines, callbacks, jobs, and arbitrary
  Ruby/Gem behavior remain outside the modeled core;
- comprehension is `not_measured` and human results are external.

The `command` fields are relativized; `<tmp>` denotes the per-run vector file.
