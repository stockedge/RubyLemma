# Review issue tracking

The assurance ledger tracks review issues as first-class entries. This file is
the stable document cited by their tracking-only evidence entry; it does not
satisfy any acceptance criterion.

The checked-in GitHub state snapshot (`github_issue_state.json`) is captured
from every page of `gh api repos/stockedge/lean-ruby-transpiler/issues?state=all`
with pull requests excluded. It records the repository, capture time, pagination
completeness, body hash, revision, labels, and state for every issue.
`tools/assurance_sync.rb check` and `tools/assurance.rb check` fail when:

- a snapshot is stale, pagination is incomplete, or the API/permission/JSON
  fetch failed;
- a catalog issue is missing from the snapshot;
- an issue body hash, revision, title, or condition set changed without a
  synchronized catalog update;
- a new or unparsed mandatory condition appears;
- a closed GitHub issue is not `resolved` in the ledger;
- an open GitHub issue is claimed `resolved`;
- an open `[review]` issue is outside the ledger;
- an untracked open issue is not explicitly allowlisted with a reason.

Open review issues are catalogued with `not_run` criteria until their own
R1-R5/G1-G5 evidence is bound. As of 2026-12-13 the independent G4 review
verified #21/#31/#34/#35/#49/#54/#60/#63 (they are resolved). #30/#62 were
rejected and keep G4 `not_run`; #34's final review is
`rails_formal/assurance/g4_review_34.json`:

- #52 assurance criterion/evidence authenticity
- #53 proof-carrying S5 authenticity
- #54 PBT all-inputs-rejected false positive
- #58 MutationRunner classification
- #59 Version Space distinguishability
- #60 native dependency S4 evidence
- #61 incremental cache reuse
- #62 EvaluationMatrix self-reported status
- #63 PBT shrink domain escape
- #65 specification-change approval
- #66 exploration safety claims
- #67 translation-validation backends

Issue #84 is the synchronization meta-issue; SYNC.C1-C8 are tested offline and
SYNC.C9 remains `not_run` pending independent review and hosted CI.

Closed review issues remain visible in the state snapshot and are listed in
`issues.json` under `untracked_issue_allowlist` with a reason and approval. They
are not counted as resolved by this ledger unless they receive their own
criterion-level evidence entry.
