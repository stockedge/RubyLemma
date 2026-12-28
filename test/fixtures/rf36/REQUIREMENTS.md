# Neutral tenant-scoped leave policy requirement (RF36.W1-W3 / RF.36.C1)

Version: 1.0.0

This is a synthetic, publicly shareable requirement for the local Ruby/Rails
independent-oracle fixture pack. It contains no customer, employer, or
internal policy data.

## Normative behaviour

A leave request is decided by a manager of the same tenant, never by the
requester. The fixed decision rule is:

1. A request is denied when the actor role is not `manager`.
2. A request is denied when the actor tenant differs from the request tenant
   (other-tenant authorization must be rejected).
3. A request is denied when the actor is the requester.
4. A request is accepted exactly when rules 1-3 pass and `requested` is a
   positive integer no greater than `total - used`; the exact balance boundary
   is accepted, one unit over is denied.
5. Non-integer or non-positive `requested`, negative balances, or `used >
   total` are invalid inputs reported as `ArgumentError`, not silently treated
   as denied or accepted.
6. Approved request effects have the exact ordered list
   `request_read, employee_read, request_update, audit_insert,
   transaction_commit`; rejected effects have the exact ordered list
   `request_read, employee_read, audit_insert, transaction_rollback`.
7. The converter preserves argument positions: `convert(actor_id, request_id)`
   returns `{ actor: actor_id, request: request_id }`.

## Fixed control cases

The cases in independent_expectation.json are proposed controls for this
synthetic fixture. They do not represent human approval. The Ruby probe
compares policy outcomes, exceptions, ordered effects and argument positions.
Other sections describe targets for separate adapters, not execution evidence.

## Local reproduction

From the repository root, run the following commands with Ruby and Minitest.

    ruby test/fixtures/rf36/neutral_policy_test.rb --seed 36
    ruby test/fixtures/rf36/run_pbt.rb
    ruby test/rf36_pbt_test.rb --seed 36

The generated property uses seed 36 and 4,096 attempts. It tests approval
on valid integer balances and discards cases where used exceeds total.
The ordinary tests separately check invalid inputs and ordered effects.
Read tested and discarded counts separately in the JSON output. A run with
fewer than 1,800 tested inputs is insufficient. The regression test requires
confirmed witnesses for strict inequality, unconditional denial and
unconditional acceptance at the balance check. It replays each witness
against the original Ruby implementation. This is sampled execution, not
a proof or an exhaustive check of all role, tenant and balance combinations.

## Same-input policy controls (36.R1, R2, R4 and R5)

Install rspec-core and rspec-expectations 3.13, install the repository
Quint package and put Lean on PATH. On Windows set
QUINT_BIN as shown below. From the repository root run:

    ruby test/rf36_quint_policy_test.rb --seed 36
    ruby test/rf36_lean_test.rb --seed 36

Both commands read the 13 named policy cases in independent_expectation.json.
The Quint test supplies only the call arguments to leave_policy.qnt and reads
the resulting decision list from the initial ITF state. Running the template
alone supplies no cases. Noninteger numeric arguments use an explicit validity
flag. The Ruby comparison maps the invalid outcome to ArgumentError. A second
run changes the balance comparison in a temporary model from <= to <. Only
manager_same_tenant_exact_balance must change, from allow to deny.

The Lean test checks the same calls against decideLeave and checks the types
of the policy theorems. The Quint test also records each call and return from a
fresh generated PBT run. It sends the accepted arguments in order to Lean
and to Quint in batches of at most 400, preserving duplicate inputs.
An independent RSpec process checks the same valid calls against the
authorization rules and the bound on used plus requested days. It receives
only call arguments. Each occurrence runs as a separate example.
Discarded trials have no Ruby decision and are excluded from this comparison.
These finite comparisons cover the policy decision. They do not establish
equivalence of arbitrary Ruby programs, ordered database effects or the
separate Rails replay below.

To retain the PBT report and each input with its Ruby, Lean and Quint
observations, set RF36_OBSERVATIONS to a new JSON file path before running
the Quint test. Existing files are never overwritten. The file records
observations before the final comparisons. Check the test exit status for
the verdict. The test never reads the saved file as execution evidence.

## Live counterexample replay on Windows

With the Rails example dependencies installed and the repository's Quint
npm package available, run the following from the root in PowerShell.

    $env:QUINT_BIN = (Resolve-Path tools/quint/node_modules/.bin/quint.cmd).Path
    ruby test/rf36_argv_test.rb --seed 36

The separate leave probe intentionally asserts that used days stay zero.
Quint seed 7 produces a four-state violation. Bounded re-simulation yields
three states. The test passes the reduced ITF to the Rails/SQLite runner
and compares the trace and model digests, step count, and used days after
each operation. This demonstrates one reproducible violation of the probe,
not a globally minimal trace or a violation of the approval requirement.
A skipped integration test provides no execution evidence.
