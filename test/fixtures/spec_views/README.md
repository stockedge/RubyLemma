# Specification UX fixtures

Neutral fixtures for the specification views, semantic diff, provenance graph,
simulator, and comprehension gate. They contain no customer or internal data.

- `registry.json` / `registry_weakened.json`: descriptive vs normative
  specifications, a signed approval record, and the auto-weakening negative case.
- `reviewer_keys.json`: neutral test-only HMAC reviewer key with
  normative-requirement authority and a requirement-scoped allowlist.
  It is fixture key material, not a real secret.
- `semantic_documents_old.json` / `semantic_documents_new.json`:
  expression/operation/invariant changes for the PR report.
- `pr_review.json`: domains, unverified dependencies, assumption changes, and a
  replay result for the PR report.
- `hoare_leave.json`: pre/transition/post model with nondeterministic outcomes,
  synthetic training and evaluation states, and a clean argument graph.
  Each evidence entry binds a unique ID and role (`train` or `eval`) to a
  repository-relative JSONL file and its SHA-256 digest. Each line must give
  exactly one complete state from the declared domains. Reusing a state across
  roles fails even if the files differ in key order, whitespace or other rows.
  The example checks separation of the declared samples only. It provides no
  evidence about how a production dataset was collected.
  Argument edges use `from` and `to` or `claim` and `assumption`. Cycle checks
  combine both forms and normalize case, Unicode and whitespace.
- `async_workflow.json`: fairness, retry, job-queue, and external-failure
  abstraction with a liveness counterexample and an unsupported `until` property.
- `async_counterexample.json`: counterexample action sequence, changed
  attributes, and a neutral replay result.
- `simulator_model.json`: declared transition model for the interactive
  simulator; `trace.json` is the recorded-trace mode.
- `leave_itf.json`: neutral Quint ITF-shaped trace (create then approve) for
  live replay verification, stale/failed negative cases, and CLI labeling. It
  is decoded by `lib/rails_formal/rails_itf_plan.rb`; it is not a substitute
  for a real Quint-generated trace.
- `provenance.json` + `provenance/`: typed requirement→spec→test→code→contract→
  proof→counterexample chain with hashes.
- `comprehension_study.json`: controlled comparison task fixture; it is a
  protocol/measurement fixture, not evidence that a human study was run.
- `rf39_w2/`: RF39.W2 neutral positive/negative fixtures. `authorization_ir.json`
  models 2 tenants x admin/member x owner/non-owner x active/suspended/legacy
  statuses with typed decision outcomes (`allowed`, `denied`, `conditional`,
  `unknown`); `expected_outcomes.json` is an independent expectation table.
  `routes.json` contains one unmodeled route, `registry_unapproved.json` lacks
  approval, and `missing_transition.qnt` / `missing_transition_model.json`
  exercise a missing transition against projected Quint edges. These are
  neutral fixtures only and make no whole-system guarantee.
- `rf39_w3/independent_expectations.json`: RF39.W3 hand-authored expectations
  for canonical-JSON rendering, source-linked permission/transition Q&A, and
  evidence bindings. It reuses the W2 authorization IR, independent outcome
  table, and missing-transition Quint/model fixtures rather than duplicating
  them. The renderer reads only canonical map JSON; the evidence CLI binds
  commands/exits, input/output digests, proof assumptions, and unmet items to
  #84/#95 and #198/#43 without claiming closure of Issue #39.

Commands:

```bash
ruby tools/spec_views.rb map --quint rails_example/quint/rails_core.qnt --markdown /tmp/spec-map.md
ruby tools/spec_views.rb registry --descriptive test/fixtures/spec_views/registry.json --normative test/fixtures/spec_views/registry.json --reviewer-keys test/fixtures/spec_views/reviewer_keys.json
ruby tools/spec_views.rb hoare --model test/fixtures/spec_views/hoare_leave.json --output /tmp/hoare.json
ruby tools/spec_views.rb hoare --model test/fixtures/spec_views/hoare_leave.json --verify-report /tmp/hoare.json
ruby tools/spec_views.rb liveness --machine test/fixtures/spec_views/async_workflow.json
ruby tools/spec_views.rb simulate --model test/fixtures/spec_views/simulator_model.json --script 'enabled,do enqueue,state,scope'
ruby tools/spec_views.rb simulate --quint rails_example/quint/rails_core.qnt --script 'enabled,do create,state,scope'
ruby tools/spec_views.rb simulate --trace test/fixtures/spec_views/leave_itf.json \
  --live-replay /tmp/leave-live-claim.json --script 'replay,scope'
ruby tools/spec_views.rb provenance --provenance test/fixtures/spec_views/provenance.json --mermaid /tmp/provenance.mmd
ruby tools/spec_views.rb comprehension --study test/fixtures/spec_views/comprehension_study.json
ruby tools/spec_views.rb render --input /tmp/map.json --markdown /tmp/map.md \
  --state-diagram /tmp/state.mmd --permission-diagram /tmp/permissions.mmd \
  --qa /tmp/qa.json --qa-markdown /tmp/qa.md --output /tmp/render.json
ruby tools/spec_views.rb query --input /tmp/map.json \
  --question 'permission:tenant-a/admin/non-owner/active:approve'
ruby tools/spec_views_evidence.rb --root . --output /tmp/rf39-w3-evidence.json --execute
ruby tools/semantic_diff.rb --old-document test/fixtures/spec_views/semantic_documents_old.json \
  --new-document test/fixtures/spec_views/semantic_documents_new.json \
  --pr-report --replay test/fixtures/spec_views/pr_review.json --markdown /tmp/diff.md
```
