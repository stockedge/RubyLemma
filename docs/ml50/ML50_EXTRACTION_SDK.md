# ML50-21: framework, dependency, and business-rule extraction SDK

Issue: #106. Parent: #85. Status: implemented as a versioned, offline contract
toolkit over neutral fixtures. This is extraction-contract validation, not a
claim that any production framework application is verified.

## Contracts

| Artifact | Schema | Version |
| --- | --- | --- |
| Adapter contract | `schema/ml50/extraction_adapter.schema.json` | `ml50.extraction.adapter.v1` |
| Candidate | `schema/ml50/extraction_candidate.schema.json` | `ml50.extraction.candidate.v1` |
| Manifest | `schema/ml50/extraction_manifest.schema.json` | `ml50.extraction.manifest.v1` |
| Validation report | module output | `ml50.extraction.validation.v1` |

Adapters are checked-in JSON under `lib/ml50/extraction/adapters/`. They are
data, not code: detection markers, source globs, source roles, dependency files,
a dependency contract, line rules, unmodeled-construct markers, and fixture
provenance. Adding a framework means adding an adapter contract; it does not
mean adding a new ad-hoc parser in the validator.

Supported neutral paths: `rails`, `django`, `fastapi`, `spring`, `aspnet`, `go`,
`node`.

## What a candidate carries

Every business-rule candidate has:

- a stable id derived from app, adapter digest, rule, path, line, and column;
- `kind`, `subject`, and an expression in `ml50.business_rule.text.v1`;
- a source span (`path`, line, half-open columns, line digest);
- source-span evidence containing the file digest and adapter revision;
- rule confidence and an explicit `unknowns` array;
- producer provenance (adapter id/version/digest).

Unknown is not success. A rule below `0.8` confidence must declare at least one
unknown, and its candidates are reported as `unknown`, never `verified`.

## Independent validation

`ML50::Extraction.validate` does not trust manifest counts, statuses, coverage,
or candidate claims. It reloads the adapters and:

1. re-discovers applications from the filesystem using detection markers;
2. recomputes the source/dependency inventory and its digest;
3. re-hashes every source and dependency file;
4. re-runs every adapter rule over every source line and compares the expected
   candidate set with the submitted set (omitted and fabricated candidates are
   blockers);
5. re-checks each span's line/column and line digest, evidence digest, adapter
   revision, confidence, unknown set, and expression;
6. scans all sources for unmodeled callbacks, raw SQL, jobs, middleware, and
   other adapter-declared constructs; a construct is accepted only when the
   adapter has an explicit contract, otherwise it is rejected;
7. scans all sources and candidate expressions for credential/PII-shaped
   content; non-neutral data fails closed.

Coverage is therefore calculated by the validator from the independent walk,
not copied from the manifest. `verified` requires every expected candidate to
validate, no unknowns, no rejected unmodeled constructs, bound dependencies,
and neutral data. A contracted unmodeled construct yields `incomplete`, not
`verified`.

## Dependency invalidation

Each adapter names its dependency files and an opaque dependency contract
(`digest_pinned_opaque`). The manifest binds their SHA-256. Any version or
content change makes `dependencies.bound == false`, reports `stale`/`invalidated`
entries, and rejects the evidence. The audit command reports the same result
without trusting the manifest's previous status.

## CLI

```bash
ruby tools/ml50_extraction.rb inventory --root test/fixtures/ml50/extraction/neutral_repo
ruby tools/ml50_extraction.rb extract --root test/fixtures/ml50/extraction/neutral_repo \
  --output /tmp/manifest.json --generated-at 2026-12-13T00:00:00Z \
  --commit 0000000000000000000000000000000000000000
ruby tools/ml50_extraction.rb validate --root test/fixtures/ml50/extraction/neutral_repo \
  --manifest /tmp/manifest.json --output /tmp/report.json
ruby tools/ml50_extraction.rb dependencies --root test/fixtures/ml50/extraction/neutral_repo \
  --manifest /tmp/manifest.json
```

Exit codes: `0` verified/bound, `2` usage/contract error, `3` rejected or stale.

## Negative coverage

The test suite covers fabricated expressions/spans, missing spans, missing
evidence, omitted candidates, unsupported frameworks, non-neutral source,
unmodeled callbacks with and without contracts, dependency version changes,
low-confidence unknowns, and CLI tamper rejection. See
`test/ml50_extraction_test.rb`.

## Exact local results

Ruby 4.0.10 (the repository `.ruby-version` is 3.4.5; see the gap below):

```text
ruby -w test/ml50_extraction_test.rb
10 runs, 211 assertions, 0 failures, 0 errors, 0 skips
```

Representative manifest: 7 apps, 19 source files, 7 dependency files, 19
candidates, 0 unmodeled findings. Validation: `verified`, expected/submitted/
matched candidates all 19, every framework coverage ratio `1.0`, dependencies
`bound`, data policy `neutral`.

## Limits and gaps

- The seven framework paths are exercised as neutral extraction contracts, not
  by starting Django/FastAPI/Spring/ASP.NET/Go/Node runtimes. Only the Rails
  repository's existing runtime evidence is elsewhere in this project.
- The adapter rules are deliberately small line-oriented contracts. They do not
  model arbitrary routing, ORM callbacks, SQL, middleware, or runtime dispatch.
  Unmodeled constructs are rejected or explicitly contracted, not analyzed.
- The dependency contract is opaque digest binding, not a per-package semantic
  proof. Version changes invalidate evidence; they do not prove package behavior.
- No Lean theorem is added by this SDK. `verified` here means the extraction
  contract and independent replay checks passed, not that application behavior
  is formally verified.
- The local Ruby is 4.0.10 while `.ruby-version` pins 3.4.5. The files use only
  features available in 3.4 and no external gems, but CI/3.4 execution was not
  available in this offline worktree.
- `git_commit` falls back to forty zeroes outside a Git checkout. Fixture
  manifests in tests use an explicit synthetic commit.
