# GitHub synchronization gate

This document describes the fail-closed synchronization gate introduced for
issue #84. It is a policy/implementation note, not evidence for any acceptance
criterion.

## Snapshot

`github_issue_state.json` is generated with `tools/assurance_sync.rb refresh`
from every page of:

```
gh api repos/stockedge/RubyLemma-private/issues?state=all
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

## Review all scope migrations

When the importer stops at the first changed title or body, use a fresh
snapshot and a local Git checkout to inspect all affected issues together.
Keep the output private. It contains issue text and historical evidence.

```sh
ruby tools/assurance_scope_review.rb .lake/live-issues.json --migration-review
```

Start with `summary.scope_changes`. Each issue includes its old and new
body hashes, work headings, condition changes and stale files. The
`history` section uses the old catalog revision. Its zero-based
`evidence_indices` refer only to that issue's historical evidence array.
A null mapping means no recorded assignment. Removed IDs stay visible in
the diff and history. All current conditions start at `not_run`.

Group `contract_requests` by reason. Missing contracts need an independent
definition. For an existing contract, review changes to the condition,
identity fields or dependency list. A review request has no approval
authority. The report records the snapshot digest, checkout HEAD and hashes
of the four ledger files. HEAD alone does not establish a clean worktree.
Exit 0 means the inventory was produced. The importer still requires explicit
scope migration. This command cannot update the ledger or close issues.

## Review selected issues before importing

From a checkout, save a fresh snapshot outside tracked files and compare it
with the catalog and contracts. Keep the resulting issue text private.

```sh
ruby tools/assurance_sync.rb refresh --snapshot .lake/live-issues.json --repository stockedge/RubyLemma-private
ruby tools/assurance_scope_review.rb .lake/live-issues.json 33 36 95
ruby tools/assurance_scope_review.rb .lake/live-issues.json --partial-58
```

The second review selects the original 58 partially addressed issues, regardless
of subsequent status changes. Keep the output private because it contains issue text.
The summary counts stale file references and distinct paths separately.
Each unlinked stale record lists the issue number and zero-based evidence index.
Work sections list criteria by checkbox location only. Nested sections may share
IDs, and repeated headings retain separate line numbers. `outside_work` lists
current criteria outside those sections. Neither placement nor a matching file
hash proves that a requirement has been met.

Exit 0 means the JSON report was generated. Each criterion remains `not_run`
and `close_allowed` stays false. The report writes no ledger or approval.
Compare the catalog's first-line label with the snapshot line and full text.
Continuation lines, including HTML comments, can change a hash even when
the label stays the same. Review dependencies separately. Work headings
have their own section hashes and do not count as acceptance criteria.

For each cataloged issue, `local_evidence` counts local and external
records separately. Inspect `stale_files` for the recorded hash, the
current hash (`null` for a missing file), and the old criterion IDs
linked to the evidence record. The same path can occur in several
records. Use distinct paths when counting files. An unregistered issue
has `local_evidence: null`.

Use `evidence_review.executions` to plan reruns across issues. Each group
identifies a historical execution by both its manifest path and recorded
SHA-256. Different digests at the same path require separate review.
Each reference gives the issue, zero-based evidence index, old criterion
IDs and distinct stale paths, including changed dependencies. An empty ID
list preserves an unlinked record. Check the original `stale_files` rows
for expected and current digests. Review `evidence_review.without_execution`
separately for records without a run. No command is run or authorized by
this list. A local rerun alone cannot renew an approval or close an issue.

This read-only comparison uses the importer's file checks even when a
changed issue body prevents an import. It does not fetch external evidence,
rerun commands or infer dependencies omitted from the original ledger.
An empty list gives no assurance of current approval or completeness.

### Prepare a private migration draft

Use a private directory outside the checkout. The files include issue bodies and historical evidence.
Run from the repository root with a fresh snapshot. Use a new output name each time.

```sh
ruby -e 'File.binwrite(ARGV.shift, IO.popen([RbConfig.ruby, *ARGV], &:read))' ../private/review.json tools/assurance_scope_review.rb ../private/live.json --migration-review
# Read review.json before preparing the draft.
ruby tools/assurance_migration_draft.rb ../private/live.json ../private/review.json ../private/draft.json
```

The second command regenerates the review and compares the entire JSON document, including HEAD,
ledger hashes and snapshot digest. A mismatch, removed criterion or unsupported dependency stops
generation. Correct the source of the discrepancy and regenerate the review. Never edit a snapshot
to force an import.

Inspect `previous` for the four historical ledgers and `candidate.import_review` for counts.
All candidate decisions start open with empty evidence and `not_run` results. Changed or missing
contracts require independent review. The draft grants no approval, writes no active ledger and
cannot authorize closing an issue.

### Review the 29 pending issue proposals

`rails_contract_proposals.json` covers the 216 pending conditions across the 29
uncatalogued issues in the 58-issue review. Each entry records the issue revision,
body digest, normalized condition digest, expected behavior, negative control and outstanding work.
For #211 and #212, the C5 entries
apply the shared execution requirements to every condition. The file has
no approval authority and is never imported into the active registry.

Run `ruby test/assurance_migration_draft_test.rb -n /rails_proposals/`
to check the bindings against the checked-in snapshot. For a live review,
compare the fresh migration review's repository ID, revision, body digest
and contract requests with the proposal before using any command. A change
requires renewed review of the affected expectations. Do not copy a new
digest onto an old expectation without comparing the statements.

Run `ruby tools/assurance_proposal_review.rb ../private/live.json` to check the
29 Rails proposals and the priority proposals for #33, #36 and #95. The tool
builds both migration drafts in memory. It compares issue revisions, body
digests and pending contract requests, including dependencies and mandatory
flags. Exit 0 means the scopes match, 1 reports drift by issue and condition,
and 2 indicates invalid input or a failed migration. An empty drift report
does not validate proposed expectations, run tests or approve a contract.

To write criterion-contract-shaped review copies for the four priority proposals,
run `ruby tools/assurance_proposal_review.rb ../private/live.json --emit-drafts
OUTPUT.json`. The output is a separate candidate file with the reviewed post650
source digest, current proposal and requirement provenance, exact check methods
and evidence kinds. It is marked `not_reviewed`, keeps `awaiting_evidence`, and
uses exclusive creation so it cannot overwrite a snapshot, proposal or active
ledger. The normal proposal review recomputes the supplied snapshot digest and
rechecks each issue revision, body digest and criterion request; unchanged
criteria continue to match after a fresh capture, while changed criteria report
drift. These objects do not approve a contract, record execution, or allow a
criterion to close.

Resolve each check name through the top-level commands table. Each command
is a starting point for gathering evidence. Some cover only a prerequisite, as described
in the remaining work. For #211 and #212, the short control
must exit 1 with a rejected audit for all three domains. The other
commands must exit 0. Keep the Rails replay folder using
`GAP211_RAILS_EVIDENCE` and retain the private directory printed by the
Linux history test. See the README for dependencies and scope. Command
success alone cannot resolve a condition. Record the remaining gaps and
independent review separately before proposing an active registry change.
