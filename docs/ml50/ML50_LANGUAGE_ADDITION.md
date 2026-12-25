# ML50-22: AI language-addition pipeline and specification approval

Issue: #107. Parent: #85. Status: implemented as an offline, fail-closed
pipeline. It produces an approved specification package and unimplemented
adapter/acceptance scaffolds; it does not claim a completed language.

## Pipeline

```text
proposal (untrusted data)
  -> schema validation
  -> pinned spec/fixture/IR/oracle checks
  -> independent-evidence audit
  -> HMAC human approval bound to proposal/spec/commit
  -> spec-weakening check
  -> generated adapter + acceptance skeleton + hash-chained audit
```

`ML50::LanguageAddition.advance` returns `generated` only after every gate
passes. Even then `assurance_status` is `unverified_skeleton` and
`acceptance_status` is `unimplemented`. `close_eligibility` is stricter and
always blocked for this skeleton: it requires executed independent evidence
(not `fixture_only`), no unknowns, and a passing acceptance suite.

## Proposal contract

`schema/ml50/language_proposal.schema.json` (`ml50.language.proposal.v1`)
requires:

- stable `proposal_id` and semantic `version`;
- language/dialect/runtime/rank snapshot;
- supported, unsupported, expressible, and non-expressible scope;
- pinned specification references: local snapshot path, URL, retrieval time, and
  SHA-256 (the pipeline never fetches the URL);
- a versioned IR contract, IR schema digest, IR fixture path/digest;
- one `source_to_ir` and one `ir_to_source` adapter declaration whose features
  cover the supported scope;
- an independent oracle declaration with an explicit argv and fixture digest;
- positive and negative fixtures with digests and required differential;
- evidence entries, untrusted documents, limitations, unknowns, and a pending
  human-review marker.

The proposal cannot declare itself approved: `human_review.status` is
constrained to `pending`. Approval is a separate signed record.

## Approval binding

`schema/ml50/language_approval.schema.json` (`ml50.language.approval.v1`)
requires a human reviewer with `language_spec_approval` authority and an
HMAC-SHA256 signature over every other field. Verification checks:

- the configured reviewer key, authority, scope, active state;
- reviewer kind is human and the name is not an automation identity;
- `proposal_id`, version, proposal SHA-256, spec SHA-256, and target commit;
- signature, issue/expiry window, and revocation;
- no self-declared `authenticated` flag is trusted.

Any proposal edit after signing changes `proposal_sha256` and/or `spec_sha256`,
so `advance` rejects the change and emits no skeleton files. Weakening checks
also reject removal of supported features, fixtures, properties, differential
acceptance, or oracle independence even if a human signed the weakened spec.

## Untrusted content and isolation

- Every specification URL must have a local pinned snapshot; URLs are never
  fetched and reports record `fetched: false`.
- Untrusted documents are scanned for instruction-like text (ignore previous
  instructions, system prompts, approve/skip-validation commands, tool-call
  markers, role reassignment, chat control tokens). Findings are quarantined;
  the content remains data, is never executed, and never reaches generated code.
- Instruction-like text inside structured proposal fields is a blocker.
- The module contains no HTTP, socket, process, or model client; reports record
  `external_llm_calls: 0` and `network: disabled`.
- Evidence produced by the proposing agent or declared `self_report` is rejected;
  there is no path from self-declaration to proof.

## External trust and offline replay

The CLI resolves HEAD and rejects a different explicit commit. Approval
and generation compare the proposal, references, IR, fixtures, untrusted
documents and evidence against the committed blobs with the repository's
canonical LF hashing. Use an isolated, immutable checkout of a reviewed
validator. The Ruby library receives the commit from its trusted caller.
The command declared by a proposal is data and is never launched.

Keep reviewer keys, oracle public key policy and signing material outside
the checkout in administrator-controlled storage. Each active human key
requires an explicit scope and a `spec_pins` map keyed by proposal ID.
For first review pin the reviewed spec SHA-256. On an update keep the
previous pin and supply the previously approved proposal with `--baseline`.
Generation rejects a missing or substituted baseline, dropped properties,
changed references, replaced fixtures and changes to the independent oracle.
Changing the trusted pin itself requires separate human review. HMAC key
holders can sign approvals, so never give the HMAC store to a proposing
agent. Assign distinct identities to proposer, oracle and reviewer.

Executed evidence requires both `--oracle-keys` and `--receipts`.
The policy maps producer names to active entries with authority
`oracle_execution`, proposal_id, verifier, oracle_sha256 (canonical hash
of the oracle declaration) and an Ed25519 public_key in PEM format.
The detached receipt map uses evidence IDs. Sign the canonical JSON of
`ML50::OracleReceipt.expected` plus issued_at and expires_at in ISO 8601
and attach the Base64 signature as signature. Receipts remain outside
the committed proposal to avoid a circular commit hash. The signed
artifact records the evidence kind, trust executed, status passed,
spec_sha256 and ordered positive and negative observations. Each row
binds fixture_sha256, equal actual_sha256 and expected_sha256, and status
matched for positive cases or rejected for negative cases.

The external signer is responsible for independently running the oracle
and checking the evidence. The verifier authenticates the receipt and
checks its input and observation bindings. It cannot prove independence
of people controlling different keys. Fixture-only observations can still
support scaffold generation but never count as an authenticated execution.
The tests generate ephemeral keys for protocol checks only. No live
reviewer or external execution is implied by those tests.

## Audit trail

Every advance appends entries to a hash chain: sequence, timestamp, event,
actor, subject hashes, details, previous digest, and entry digest. `verify-audit`
recomputes the chain and rejects edits, reordering, or broken links. The chain is
written as `<proposal>/audit.json` on successful generation; rejected attempts
are also appended to the returned chain.

## Generated artifacts

`advance` returns (and the CLI writes, only on success):

```text
<proposal>/adapters/<proposal>_adapter.rb
<proposal>/test/<proposal>_acceptance_test.rb
<proposal>/generation_manifest.json
<proposal>/audit.json
```

The adapter raises `NotImplementedError`; the acceptance test calls `flunk`.
This is intentional: a generated scaffold must fail until a human implements,
tests, and independently verifies the adapter.

## CLI

```bash
ruby tools/ml50_language.rb validate --root . \
  --proposal test/fixtures/ml50/language/neutral_example_proposal.json
ruby tools/ml50_language.rb spec-hash --root . \
  --proposal test/fixtures/ml50/language/neutral_example_proposal.json
ruby tools/ml50_language.rb approve --root . \
  --proposal test/fixtures/ml50/language/neutral_example_proposal.json \
  --reviewer alice-reviewer --key-file /secure/reviewer.key \
  --approval-id approval-001 --commit <sha> \
  --issued-at 2026-12-13T00:00:00Z --expires-at 2027-12-13T00:00:00Z \
  --output /tmp/approval.json
ruby tools/ml50_language.rb generate --root . \
  --proposal test/fixtures/ml50/language/neutral_example_proposal.json \
  --approval /tmp/approval.json --reviewer-keys /secure/reviewer-keys.json \
  --commit <sha> --output-dir /tmp/generated --output /tmp/generation.json
ruby tools/ml50_language.rb verify-audit --audit /tmp/generated/neutral-example-1/audit.json
ruby tools/ml50_language.rb scan-untrusted --file test/fixtures/ml50/language/untrusted_notes.md
ruby tools/ml50_language.rb compare --baseline /tmp/baseline.json \
  --proposal /tmp/candidate.json
```

Exit codes: `0` valid/generated, `2` usage/contract error, `3` rejected,
weakened, or invalid audit.

## Negative coverage

Tests reject unapproved spec changes, signed spec weakening, self-reported and
self-produced evidence, missing evidence, IR contract/schema digests and forward
references, untrusted payloads in documents and structured fields, automation
approval, wrong commit/spec hashes, expired/revoked approvals, and tampered audit
chains. The untrusted fixture is intentionally hostile-looking but neutral; the
generated files are checked to contain none of its instructions.

## Exact local results

Ruby 4.0.10:

```text
ruby -w test/ml50_language_addition_test.rb
13 runs, 139 assertions, 0 failures, 0 errors, 0 skips
```

Fixture validation: `valid`; nine checks true; IR round-trip true; evidence
`fixture_only`; untrusted status `quarantined` with no instruction use; 0
external model calls; network disabled.

## Limits and gaps

- The checked-in oracle observation is **fixture evidence**, not an executed
  production runtime proof. `close_eligibility` correctly stays blocked and
  reports `fixture_only` and `unverified_skeleton`.
- Generated acceptance tests are deliberately unimplemented; no language
  adapter, Lean semantics, refinement theorem, or runtime differential is
  produced by this issue.
- The IR exchange schema is a small versioned placeholder contract, not the full
  ML50 IR. It validates structure and round-trip only.
- The pipeline is offline by construction; it does not run an external verifier.
  Real evidence must be produced by a human-controlled independent runner and
  pinned as an `executed` artifact.
- Spec references and fixtures are repository-authored neutral examples, not a
  claim about an actual TIOBE language.
- Local replay covered Ruby 4.0.10 and 3.4.13. The pinned 3.4.5 release
  and hosted CI remain separate verification targets.
- Approval keys are out-of-band HMAC secrets. Key custody, reviewer identity
  proofing, and revocation distribution remain operational controls outside this
  module.
