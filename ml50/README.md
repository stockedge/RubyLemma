# ML50 multilingual evidence, reproducibility, and supply-chain foundation

This directory is the checked-in foundation for ML50 issues **#92** (cross-language
evidence ledger / assurance gate / invalidation) and **#93** (multilingual CI,
reproducibility, and dependency supply chain).

It deliberately does **not** edit `rails_formal/assurance/*` or
`.github/workflows/*`. The parent integration binds the final ledger, evidence,
and hosted workflow. Until that binding exists, this foundation is not a claim
that every ML50 language has passed.

## What is checked in

| Path | Role |
|---|---|
| `lib/rails_formal/ml50_evidence.rb` | Ledger/contract validation, criterion evidence binding, dependency invalidation, GitHub condition synchronization, gate |
| `lib/rails_formal/ml50_ci.rb` | Toolchain pins, matrix, cache keys/invalidation, cold-miss/warm-hit comparison, required-job/artifact gate, license/SBOM/secret scans |
| `ml50/evidence_contracts.json` | Independently approved contracts for Ruby, Python, Go, and TypeScript in both directions |
| `ml50/ci_plan.json` | Toolchain pins, 4-language × 2-direction matrix, required jobs/artifacts, cache and scan policy |
| `ml50/dependencies.json` | Reviewed **toolchain** seed for the SBOM; language/lockfile packages still need import |
| `ml50/sbom.spdx.json` | Legacy six-tool inventory used by the cache exercise |
| `ml50/locked.spdx.json` | SPDX 2.3 inventory of declared tools, locked Ruby gems and Quint dependencies |
| `scripts/check_ml50_evidence.rb` | Evidence/invalidation/GitHub-sync CLI |
| `scripts/check_ml50_ci_plan.rb` | Plan validation and release-gate CLI |
| `scripts/generate_ml50_sbom.rb` | SBOM generator from declared components only (never guesses licenses) |
| `scripts/scan_ml50_licenses.rb` | License/SBOM scanner using the plan policy |
| `scripts/scan_ml50_secrets.rb` | Secret scanner (does not print secret values) |
| `scripts/compare_ml50_reproducibility.rb` | Cold-miss vs warm-hit evidence comparison |
| `test/ml50_evidence_test.rb` | Positive and negative ledger tests |
| `test/ml50_ci_test.rb` | Positive and negative CI/cache/supply-chain tests |

## Criterion model

A criterion ID has the stable shape:

```
ML50.<LANGUAGE>.<S2M|M2S>.<NAME>
```

`S2M` is `source_to_model`; `M2S` is `model_to_source`. The ID language and
direction segments must agree with the criterion and its contract.

Each criterion binds all of the following. Missing or mismatched fields fail
closed.

- `language`, `direction`, `property`
- `contract_sha256` — canonical SHA-256 of the independent contract
- `commit` — evidence must be produced at this commit; with git enabled it must
  exist and be an ancestor of the head
- `toolchains` — IDs, exact versions, and SHA-256 pins that must match the
  ledger declarations
- `tcb` — trusted components with versions and `kernel_checked`
- `assumptions` — explicit records with `reviewed`, `open`, or `unsupported`
  disposition
- `inputs` — path/SHA-256 pairs for every source input
- `artifacts` — path/SHA-256 pairs for proof, execution log, and other outputs
- `evidence` — `proof`, `test`, `model_check`, `native_differential`, `replay`,
  `artifact`, `document`, or `unknown` entries

Proof evidence additionally binds:

- a theorem name that appears in the contract's `expected_theorems`
- the contract proposition SHA-256
- the contracted axiom closure
- `kernel_verified: true`
- `verifier` and `verifier_version` matching a kernel-checked TCB entry and a
  criterion toolchain pin
- the extracted artifact path and digest

For a Git-backed proof, the reviewed entry in `ml50/evidence_contracts.json`
must also pin `lean_module` and `lean_type_sha256`. The latter hashes the
UTF-8 bytes of Lean's `reprStr info.type` for the pinned Lean version.
The verifier builds the module, checks that it owns a theorem with the
expected type and exact axiom closure, and runs `leanchecker --fresh`.
Use `ruby test/ml50_kernel_test.rb --seed 92` to replay the regression case.
The four general import contracts still lack reviewed Lean bindings.
Without Git, proof metadata is reported as `metadata_only` and the criterion
remains `unknown` even when both JSON records claim kernel verification.

Execution evidence additionally binds:

- exact command/argv, exit code, and a passed result
- an input declared in the criterion binding, with its digest
- a log artifact whose digest is in the criterion binding
- positive test count and zero failures/errors/skips

Produce a replayable log from a clean checkout with
`ruby tools/ml50_contract_execution.rb ruby > ruby.log` (also accepts
`python`, `go` and `typescript`). Each log covers both contract inputs,
the compiled or interpreted program, 36 observations, the IR digests,
the commit, runtime versions and a fixed Minitest seed. Use the exact argv
without redirection in the ledger. Git verification runs this fixed test
once per language and compares the entire normalized log. It never runs
commands supplied by the ledger. Without replay the execution record is
metadata only and cannot establish a tested result. The log alone does
not authorize release or establish import soundness.

Run `ruby tools/ml50_contract_ledger.rb` at the project root to capture
and independently replay all four languages. The command prints the
directory under `.lake/ml50-contracts/` containing the four logs,
`ledger.json` and `report.json`. It exits nonzero on missing proofs or
CI pin mismatches. The ledger is unsigned and contains the local runtime
versions. For a version outside the CI plan, its local fingerprint hashes
the JSON object with the tool ID and version. The gate independently
compares every criterion against the committed CI pins. A missing proof
keeps a criterion at `unknown` even when its test log was reproduced.

On Windows x64 with PowerShell 7, Git, Elan, curl, tar and 7-Zip, run
`pwsh -NoProfile -File tools/ml50_windows_pins.ps1 -TestSuite` to test with
the CI versions of Ruby, Python, Go, Node and TypeScript. The script verifies
download hashes and extracts the tools into `.lake/ml50-win93` without
installing them globally. Omit `-TestSuite` to generate the ledger and
return its verification status. Matching versions on Windows does not
establish a hosted Ubuntu run.
- a log body with no failure/skip text

The validator rejects:

- stale input/artifact/log hashes
- an evidence language that differs from the criterion
- an evidence direction that differs from the criterion
- an evidence property that differs from the contract property
- unrelated theorem names or a different proposition
- a proof whose verifier is not a kernel-checked TCB entry
- a self-declared `declared_status` or `declared_level` that differs from the
  derived value
- a contract change without a matching `contract_sha256`
- external evidence, empty evidence without assumptions, and duplicate IDs

## Derived statuses and levels

The ledger never stores "trust me" status. It is derived:

| Status | Meaning | Counts as success? |
|---|---|---|
| `proved` | A kernel-verified proof is bound to the contract | yes |
| `tested` | Execution evidence passed over the declared inputs | yes |
| `assumed` | Only declared assumptions exist | no |
| `unknown` | An explicit unknown or no completing evidence | no |

Levels are also derived:

| Level | Condition |
|---|---|
| `L0_unknown` | assumed/unknown |
| `L1_executed` | tests only |
| `L2_model_checked` | model check, native differential, or replay |
| `L3_proved` | proof with assumptions or conditional closure |
| `L4_kernel_proved` | kernel proof with no assumptions |

The gate fails if any criterion is `assumed` or `unknown`, unless
`--allow-incomplete` is used for a diagnostic report.

## Commands

All commands are network-free.

```sh
# Checked-in contracts and tooling
ruby -w test/ml50_evidence_test.rb
ruby -w test/ml50_ci_test.rb
ruby scripts/check_ml50_ci_plan.rb --plan ml50/ci_plan.json
ruby scripts/generate_ml50_sbom.rb --output ml50/sbom.spdx.json
ruby scripts/generate_ml50_sbom.rb --locked --output ml50/locked.spdx.json
ruby scripts/scan_ml50_licenses.rb --plan ml50/ci_plan.json --sbom ml50/locked.spdx.json
ruby scripts/scan_ml50_secrets.rb --file ml50/locked.spdx.json

# A bound ledger (parent supplies the path)
ruby scripts/check_ml50_evidence.rb \
  --ledger ml50/evidence_ledger.json \
  --contracts ml50/evidence_contracts.json \
  --head HEAD --output /tmp/ml50-evidence.json

# Gate with dependency invalidation and GitHub condition synchronization
ruby scripts/check_ml50_evidence.rb \
  --ledger ml50/evidence_ledger.json \
  --contracts ml50/evidence_contracts.json \
  --changed-file examples/ruby/leave.rb \
  --snapshot ml50/github_conditions.json \
  --gate --output /tmp/ml50-gate.json

# Release gate (cold/warm evidence and SBOM required)
ruby scripts/check_ml50_ci_plan.rb \
  --plan ml50/ci_plan.json \
  --run /tmp/warm-run.json --cold /tmp/cold-run.json --warm /tmp/warm-run.json \
  --sbom ml50/locked.spdx.json --output /tmp/ml50-release.json
```

Exit codes: `0` valid/passed, `1` failed/stale/incomplete, `2` usage or parse
error.

## Dependency invalidation

`ML50Evidence.invalidate` compares changed paths against each criterion's
declared inputs/artifacts plus the global dependency paths
(`ml50/evidence_contracts.json`, `lean-toolchain`, `Gemfile.lock`). A changed
binding input requires the criterion's commit to be the head commit; otherwise
the result is `stale_reverification`. Contract changes are a global
`full_reverification`; unrelated paths are recorded in `unmapped_paths` and
force `fallback_full`, never "irrelevant".

## GitHub condition synchronization

`ML50Evidence.synchronize` compares a snapshot of issue bodies and conditions
(`rails_formal_ml50_github_condition_snapshot`) with each criterion's `github`
binding. It rejects:

- a changed issue body hash or revision
- a changed condition hash
- a missing condition or issue
- a new GitHub condition with no ledger criterion (when tracking is required)

Refresh the projection through `AssuranceSync` with authenticated GitHub CLI access.

```sh
ruby scripts/check_ml50_evidence.rb --refresh-snapshot ml50/github_conditions.json
ruby scripts/check_ml50_evidence.rb --gate --head HEAD --snapshot ml50/github_conditions.json --ledger ml50/evidence_ledger.json
```

The first command captures the baseline issues #85 through #160 and later
issues with ML50 in the title. Review the diff before accepting a refresh.
The second command fetches GitHub again and compares the issue revisions,
body hashes and condition hashes. It requires complete coverage and rejects
offline checks, incomplete reviews and conditional results.

The ledger's detached `attestation` contains a trusted `runner_id`, the
`ML50Evidence.release_payload` object and a base64 signature over recursively
key-sorted JSON. The payload binds HEAD, the unsigned ledger, contracts and
snapshot. The gate checks the runner policy and contract file against Git.
The runner must execute the tests and kernel checks before signing. A structural
`verified` report alone cannot authenticate those executions.

The December baseline contains 499 conditions. The eight initial contracts
cover only part of this scope. A complete signed production ledger remains
outstanding. CI exercises the policy with disposable test keys.

## CI / reproducibility model

Run `ruby scripts/replay_ml50_scans.rb` from a clean checkout. The command
generates a toolchain SBOM, checks the declared license policy and scans
the ML50 sources listed in its output. It restores the three outputs from
an isolated cache, rebuilds them independently, compares byte digests and
rejects a deliberately altered entry. The cache key includes the source
manifest, CI plan, Ruby runtime and timestamp override.

The [December 14 replay](../audit/ml50-scans-93.json) at `5be9c58` covered
68 files and six toolchain declarations. The CI, release and evidence tests
passed in a clean sparse checkout with seed 93 (37 tests, 209 assertions).
The release gate requires job-specific artifact paths, successful steps,
matching cold and warm output manifests and the SBOM from its producing
job. It scans the artifacts and cache outputs directly. Toolchain-only
inventory cannot authorize release. Application dependency inventory,
signed hosted runs and full matrix reproduction are still pending.

When evaluating a release, pass `--attestation PATH` alongside `--run`,
`--cold`, `--warm` and `--sbom`. The detached JSON contains `runner_id`,
`payload` and a Base64 `signature` over the recursively sorted JSON payload.
`RailsFormal::ML50CI.release_payload` binds the repository, full commit,
runner identity and digests of the plan, release run, cold and warm records
and SBOM. The verifier reads the plan and trusted runners from the Git HEAD
of the release checkout. Each run ID must be approved in `hosted_ci` and
the signing runner must have authority for `run` evidence. Since GitHub
allocates IDs after a push, the release checkout may be a direct child of
the tested commit whose only change adds exactly the submitted IDs to
`hosted_ci.allowed_run_ids`. Keep the tested parent available locally.
Changing keys, runner permissions, code or the plan invalidates this path.

Each signed record includes the GitHub `run_id` and integer `run_attempt`.
The verifier uses `gh api` to check the latest completed attempt, repository,
full SHA and successful conclusion. Each claimed job ID must identify one
GitHub job by name. Record all steps in order, including setup and cleanup.
All must succeed. Missing pages, unavailable API access or a rerun during
verification block release. Artifact contents remain bound by the runner
signature and local digest checks. The criterion-level evidence gate remains
separate.

Run `ruby test/ml50_contract_inputs_test.rb --seed 93` to check the eight
contract inputs under `ml50/examples/`. The policy files are expressions
with integer parameters `unit` and `qty`. The native harness wraps each in
a program and compares 36 input pairs per language against the IR evaluator
and independent arithmetic expectations. The emission fixture uses a
different formula. Set `PYTHON_BIN`, `GO_BIN`, `NODE_BIN` and an absolute
`ML50_TSC_JS` path if the tools are outside PATH. These cases exercise
both directions without proving universal soundness or signing a ledger.

Build `lake build ML50.ContractInputs`, then run
`ruby test/ml50_contract_proof_test.rb --seed 92` and
`ruby tools/ml50_contract_inputs.rb`. The report records the exact Lean
types and axiom dependencies for the eight input packets and their eight
reparsed counterparts. The integer evaluator agrees with the two arithmetic
formulas for all inputs of absolute value at most 32767 and fuel at least 4.
The translation of packets into Lean terms is trusted. These fixture
theorems depend on `propext`, `Classical.choice` and `Quot.sound`. They do
not satisfy the separate import contracts requiring general soundness and
the narrower axiom closure.

`ML50.IntegerImport.sound` proves value preservation by structural induction
for arbitrary resolved integer expressions with parameters, literals, unary
negation, addition, subtraction and multiplication. Every parameter must
match its environment binding, every intermediate must fit the profile,
and fuel must cover the tree depth. The general integer lowering theorem,
its sixteen instances and the evaluator depend only on `propext`. The
bounded arithmetic fixture proofs above still use all three axioms.
The checker translates a separate Ripper
parse of the shared syntax into this source AST and checks its lowering
against each adapter packet. For each packet it also checks that zero inputs
satisfy the safety premises. This covers the integer observation only.
Ripper, the source witness translation and native runtimes remain trusted.

Run `ruby scripts/check_ml50_ci_plan.rb --cache-inputs` on a clean checkout
before producing evidence. Use the report's `cache_inputs` commit, digests
and per-row keys. The release gate independently hashes the raw bytes of
`git ls-tree -r -z --full-tree <commit>` and the committed
`ml50/evidence_contracts.json` blob with SHA-256. Both digests refer to
the CI commit, even when a later commit approves the run IDs.

For each of the release, cold and warm records, put the first matrix row
and cache in the top-level `matrix` and `cache` fields. Supply the other
rows as `additional_rows`, an array of objects containing exactly `matrix`
and `cache`. Rows share the record's jobs, toolchain versions and source
and contract digests. Each producing job must identify its successful
steps by `matrix_id` and distinct step names matching GitHub. Each cache
must include an output matching that job's published path and SHA-256.
The gate checks every required direction and reports the evidence digest
for each row in `matrix_evidence`.

`ml50/ci_plan.json` pins six toolchains and declares eight required
language × direction rows. The cache key is content-addressed from:

- namespace and cache generator version
- language, direction, platform, and profile
- the selected toolchain IDs with exact versions and pin hashes
- source SHA-256 and contract SHA-256

Changing a toolchain pin, profile, source, or contract changes the key. A cache
hit whose key differs from the computed key, or whose outputs no longer match
their digests, is `cache_poisoned` and fails the gate. A cold `miss` and warm
`hit` must project to the same semantic evidence digest (run IDs, timestamps,
and cache mode are excluded).

Set `SOURCE_DATE_EPOCH` (for example to the commit timestamp) in every evidence,
SBOM, and gate job so generated JSON is byte-reproducible. The SBOM generator
does this by default from `ml50/dependencies.json`; the evidence and CI modules
use `SOURCE_DATE_EPOCH` when it is present.

The release gate fails when:

- a required job is missing, skipped, cancelled, timed out, or unknown
- a required step is skipped or failed
- a required artifact is missing or its digest/file content is tampered
- the cache entry is poisoned or the key is not content-addressed
- cold/warm evidence differs
- the SBOM has missing/unknown/disallowed licenses
- a secret pattern is found in scanned text/files
- license, SBOM, or secret scan jobs do not pass

`ml50/locked.spdx.json` contains 192 package records. The two Gemfile locks
contribute 107 entries including Bundler and platform variants. Quint's npm
lock contributes 79. The remaining six come from the toolchain declarations.
Package identities include the originating lock and installation path.
Fixture lockfiles are excluded. OS libraries and undeclared runtime packages
remain outside this inventory.

Use `ruby scripts/refresh_ml50_gem_metadata.rb` to refresh RubyGems metadata
before regenerating the locked inventory after a dependency change. Review
the resulting registry and lock digests. The offline build checks all available
gem lock checksums and records npm SHA-512 integrity values. It normalizes
the npm label `Apache 2.0` to `Apache-2.0`. Multiple declarations without
an explicit expression are retained in sourceInfo with NOASSERTION.

Use `ruby scripts/verify_ml50_license_sources.rb` to retrieve and hash the
flagged package archives and their license texts. The release scan evaluates
the declared licenses against the plan and rejects missing or altered records.
Inventory reproducibility and release eligibility are separate checks.

## Parent integration instructions

1. Create `ml50/evidence_ledger.json` by copying the fixture shape from
   `test/support/ml50_fixture.rb`, then bind each criterion to the real
   `ml50/evidence_contracts.json` entry and its `contract_sha256`.
2. Store real source, proof extraction, execution log, and run artifacts under
   `ml50/evidence/<language>/`; compute digests with
   `RailsFormal::ML50Evidence.digest_file`. Do not hand-edit a digest to match
   a stale file.
3. Add `github` bindings (`issue`, `condition_id`, `body_sha256`,
   `condition_sha256`, `revision`) if criterion-level GitHub synchronization is
   required. Generate the snapshot from the existing refresh path; do not add a
   second network client.
4. Run the evidence CLI in report mode, then gate mode with changed files. Fix
   every blocker; `assumed` and `unknown` must remain visible and must not be
   counted as closed.
5. In the hosted workflow (parent-owned), add a job that invokes the evidence
   CLI and a release job that invokes `check_ml50_ci_plan.rb`; upload the JSON
   outputs. Do not edit `.github/workflows` in the foundation branch.
6. Add `ml50/evidence/*.json` and `ml50/runs/*.json` to the required artifact
   set. Ensure the release gate receives the cold and warm run records and the
   SBOM.
7. Bind the results into `rails_formal/assurance/*` only in the parent branch,
   through the existing approval/change-history mechanism. This foundation does
   not write assurance records.

## Known gaps

- The locked inventory does not establish OS or compiler dependency closure.
- Toolchain `pin_sha256` values are declarations derived from the reviewed
  setup declarations; the parent must replace them with the actual image/setup
  archive digests used by hosted CI.
- The ledger contains no checked-in multilingual run evidence yet; the fixtures
  prove the validators and negative cases.
- Hosted CI is not modified; the parent owns workflow insertion and required
  checks.
- `synchronize` consumes a snapshot; it does not authenticate GitHub.
- A `tested` criterion is bounded to its declared inputs and is not a proof over
  all programs.

## Local Ruby and C fee comparison (#95 W95.7, #191 W191.1)

Run from the repository root with Ruby 4.0.10, Fiddle, Python 3, GCC and
GNU objdump on PATH. Set CC to the full path of the compiler executable.
For example, on Windows x64 with MinGW-w64, use PowerShell.

~~~
$env:CC = (Get-Command gcc.exe).Source
$env:PYTHON_BIN = (Get-Command python.exe).Source
ruby test/fixtures/ml50/dogfood/native/compare_fee.rb
ruby test/ml50_native_fee_test.rb --seed 95
~~~

The first command builds a temporary shared library and calls ml50_fee_v1
through Fiddle. The C ABI accepts a uint32_t amount and a writable uint32_t
pointer. Status 0 writes floor(amount / 10) plus 5 below 375 or 3 otherwise.
For example, 0, 374, 375 and 750 yield 5, 42, 40 and 78. Status 1 leaves
the output unchanged for amounts above 750. A null pointer takes precedence
and returns status 2. Callers must supply valid storage and unsigned inputs.

The independent Python oracle checks the Ruby policy for all four roles
and amounts 0 through 751. Only 3,004 rows share a fee contract with C.
At 751 Ruby still returns fee 78 with no approval and net 0. C must reject
all four calls. The JSON reports these differences separately, with build
metadata and a digest of imported dependency names, not their binary contents.
The second command also mutates actual C and Ruby source copies and requires
each mismatch to be detected. Missing tools or failed builds are errors.

This Windows runtime comparison does not establish a Lean proof of the C
implementation or certify any other language adapter.

## W95.7 local evidence run

The full local evidence runner checks the Ruby, Rust, Python and Kotlin
consumers against the C fee boundary, then runs the bounded Ruby/Rails binding
check separately. It records the current checkout and local outputs in a new
directory outside the repository. Start with a clean checkout because the
runner rejects changes to the checkout during evidence collection. It does not
authorize an Issue transition.

On Windows, use Ruby 4.0.10 for the runner. Set `CC` to the full GCC executable
path, and make Python 3.12, Java 21, GNU objdump and the required build tools
available. Set `ML50_DOGFOOD_PYTHON` to Python 3.12 with `flit_core==3.12.0`,
`ML50_GRADLE` to the Gradle 8.14.3 launcher, and `ML50_KOTLIN` to the root of
the pinned Kotlin jars when they are not at the default `.lake/kotlin137`
location. `GEM_PATH` must include a Ruby 4.0 compatible Rails gem directory
with Action Pack 8.0.5.2. Otherwise the Ruby/Rails lane fails with
`cannot load such file -- action_controller`.

~~~powershell
$env:CC = (Get-Command gcc.exe).Source
if (-not $env:ML50_DOGFOOD_PYTHON) {
  $env:ML50_DOGFOOD_PYTHON = (Get-Command python.exe -ErrorAction Stop).Source
}
if (-not $env:ML50_GRADLE) {
  $env:ML50_GRADLE = (Get-Command gradle.bat -ErrorAction Stop).Source
}
$out = Join-Path $env:TEMP ("ml50-w957-" + [guid]::NewGuid().ToString("N"))
ruby tools/ml50_payment_boundary_evidence.rb --all $out
~~~

Before running, check that the selected Python reports version 3.12 and imports
`flit_core` version 3.12.0, and that `ruby -v` reports 4.0.10. A missing
`flit_core` package usually means `ML50_DOGFOOD_PYTHON` points at the global
Python instead of the prepared environment. A Ruby version mismatch means the
wrong Ruby is first on `PATH`. If the Rails gem is installed outside Ruby's
default gem paths, add its Ruby 4.0 gem directory to `GEM_PATH` before running.

Each language lane runs two selected integration tests. The Rails lane runs
one. The result is bounded to these fixtures and installed toolchains. It does
not prove general runtime equivalence, cover arbitrary Rails applications, or
replace independent review. The emitted record keeps `close_allowed` false.
