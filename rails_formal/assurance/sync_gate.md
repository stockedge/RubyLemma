# GitHub synchronization gate

This document describes the fail-closed synchronization gate introduced for
issue #84. It is a policy/implementation note, not evidence for any acceptance
criterion.

## Snapshot

`github_issue_state.json` is generated with `tools/assurance_sync.rb refresh`
from every page of:

```
gh api repos/stockedge/RubyLemma/issues?state=all
```

Pull-request records are excluded. The snapshot records the repository and
repository id, capture time, pagination completeness and page list, and for
every issue: number, state, title, normalized body, body SHA-256, labels, URL,
updated time, and revision (`node_id@updated_at`).

A transport, permission, HTTP, JSON, or pagination error raises. It never
produces an empty or partial successful snapshot. A snapshot older than its
`freshness.max_age_hours`, a missing issue, a changed body hash or revision, or
an incomplete page set is a blocker.

## Requirement identity

To generate a review copy from a fresh snapshot, choose an unused output directory.

```sh
ruby tools/assurance_sync.rb refresh --snapshot .lake/live-issues.json
ruby tools/assurance_import.rb .lake/live-issues.json .lake/issue-review
ruby test/assurance_import_test.rb
```

The import produces the catalog, resolution ledger, contract registry, audit
findings, snapshot, and import summary together. It refuses to overwrite a
directory. The checked-in audit snapshot is a historical test input. The CLI
enforces freshness and repository identity on live imports.

New conditions are open and unexecuted. Requests under `pending_contracts`
have no verification authority. Independent contracts with approval history
are still required in `criteria`. The normal gate rejects the review copy
until those gaps are filled. A changed revision clears old decisions in the
copy. The importer also checks local evidence, execution inputs and run
artifacts against their recorded hashes. A missing or changed file resets
the entire issue in the review copy because its audit verdict covers the
whole decision. See `import_review.json` for the affected issue numbers
under `evidence_resets`. The previous decisions, audit findings and file
hash differences are retained in `superseded_decisions.json` for review
only. A matching hash alone cannot authorize closure.

The importer resolves explicit issue numbers and title codes such as
`SYN-01` in the dependency section. If a required issue is unresolved,
the review copy archives the dependent decision and clears its results.
This repeats until no further decisions change. The report lists these
issues under `dependency_resets`. Conditional IR references stay separate.

Synchronization, pre-close checks and reconciliation also read prerequisites
from the snapshot when the catalog lacks those edges. Both pre-close checks
and reconciliation traverse all required ancestors. A pending review,
incomplete criterion, missing ancestor or dependency cycle prevents a clean
result. Reconciliation proposals require separate approval before execution.

Changed titles or bodies of tracked issues require a separate review
of the affected scope before this import can proceed. The command cannot
approve a contract, replace the active ledger or write to GitHub.

Epic checklist references are blocking dependencies. An ML50 pilot provides
results to its gate. Other languages depend on SDK stabilization. Specialized
IR requirements are listed separately for applicability review.

`issues.json` records the parsed requirement set per issue. Original criteria
use `<issue>.C<n>`; explicit reopened conditions keep `<issue>.R<n>`,
`<issue>.G<n>`, and `<issue>.S<n>`; issue #84 uses
`<issue>.SYNC.C<n>`. Each condition records its normalized statement SHA-256,
mandatory flag, and referenced issue dependencies.

Original bullets have no identifier in the GitHub body. When the parser is given
the checked-in requirement set it matches unchanged statements by normalized
text first, so moving a bullet within the list does not change its criterion ID
or invalidate its evidence. Changed statements fall back to their previous
position, additions receive the next free `C<n>`, and deletions leave the old ID
unmatched and fail the check. Duplicate automatic statements, duplicate IDs,
issue-number prefix mismatches, unclassified checkboxes, and references to
issues outside the catalog are rejected. `criterion_contracts.json`,
`resolution.json`, and `audit_findings.json` are checked for the same ID set,
and every contract is bound to the catalog's normalized condition hash.

`blocking_dependencies` is separate from the advisory `dependencies` list. A
resolved issue whose blocking dependency is open, reopened, or only partially
resolved is rejected; unrelated issues are not invalidated.

## Close eligibility

`tools/assurance.rb check` computes a machine-readable `close_eligibility`
summary. Each issue record contains:

- per-criterion `id`, `status`, `ok`, and reason;
- blockers with the missing evidence, audit verdict, blocking dependencies, and
  synchronization drift;
- snapshot freshness (`captured_at`, age, maximum age) and snapshot SHA-256;
- `eligible` for the local gate and `close_allowed` for a write.

`eligible` is true only when the issue is open, every criterion is completed,
blocking dependencies are resolved, the audit is verified with no blockers, the
snapshot is fresh, and the synchronization comparison has no issue-specific
blocker. `close_allowed` is additionally false for an offline snapshot, even if
the local gate passes. A close path must refresh immediately before the write;
`AssuranceSync.snapshot_drift` rejects a body, revision, title, state, or issue
set that changed between the eligibility decision and that refresh (TOCTOU).

The repository does not perform an automatic GitHub close. A manual close with
no supported ledger state is detected by the reconciliation plan below.

## Direct-close reconciliation

GitHub does not let a repository mechanically forbid a maintainer or API token
from closing an issue. That platform limitation is explicit. The mitigation is
detection and re-mediation:

```
ruby tools/assurance_reconcile.rb plan
ruby tools/assurance_reconcile.rb plan --fail-on-unreconciled
```

`plan` is offline and never writes to GitHub. It reports every CLOSED issue whose
ledger status, criteria, audit verdict, blocking dependencies, or synchronization
state does not support the close. A non-executable action requires an explicit,
revision-bound approval:

```
ruby tools/assurance_reconcile.rb apply \
  --approve 7 --approved-by <reviewer> --approval <reference> --reason <reason> \
  --journal <outside-the-repository>/reconcile.jsonl
```

`apply` is reopen-only; it has no close path and therefore cannot close an issue
with unmet conditions. Each write requires the approval list, checks the
approval's issue revision/expiry, uses an idempotency key, appends a durable JSON
journal entry, and stops after a bounded number of attempts per issue (bot-loop
guard). A human reopen is preserved: an OPEN issue that the ledger calls resolved
is never closed or rewritten. Duplicate/reused event IDs and event streams that
disagree with the snapshot are reported as conflicts rather than replayed. When
the process cannot write, the plan fails the release gate through
`--fail-on-unreconciled` / the unresolved warning.

## Offline and CI behavior

`tools/assurance_sync.rb check` and `tools/assurance.rb check` use the checked-in
snapshot and never contact GitHub. They print the repository, capture time,
page completeness, record counts, excluded pull requests, freshness, and
`close_allowed=false`. Only `refresh` uses `gh api`; it is a separate explicit
command. API write credentials are needed only by `assurance_reconcile.rb apply`,
not by the verification runner. Issue bodies are treated as data: no command or
instruction from a body is executed, and logs contain issue numbers, condition
IDs, and digests rather than secrets or customer data.

## Commands

```bash
ruby tools/assurance_sync.rb check
ruby tools/assurance_sync.rb report --json /tmp/sync-diff.json
ruby tools/assurance_sync.rb refresh
ruby tools/assurance.rb check --refresh --max-snapshot-age-hours 168
ruby tools/assurance_reconcile.rb plan
ruby tools/assurance_reconcile.rb plan --fail-on-unreconciled
```

Tests are offline. `test/assurance_sync_test.rb` derives negative fixtures from
the checked-in snapshot and an in-memory fake `gh api` fetcher.
`test/assurance_reconcile_test.rb` uses in-memory snapshots and a fake writer; it
never changes GitHub state.
