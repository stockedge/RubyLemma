<div align="center">

# RubyLemma

### Understand your code through verified specifications.

**Recover business rules. Reveal ambiguity. Verify behavior.**

Ruby · Rails · RSpec · Lean 4 · Quint

[Quick Start](#quick-start) · [Examples](#examples) · [How it works](#how-it-works) · [Verification scope](#verification-scope) · [日本語](README.ja.md)

</div>

---

## At a glance (start here)

- **Target users:** Ruby/Rails developers, maintainers, and reviewers evaluating specification-guided understanding of existing applications.
- **Run the offline demo:** no external API key or network is required.
  ```bash
  ruby tools/run_spec_only_demo.rb
  ```
- **Output example (captured from the command above):**
  ```text
  DEMO_Q1=answerable_from_spec(true) Q2=unsupported Q3={"base" => true, "head" => false, "changed" => true} Q4=underspecified Q5=evidence_stale/impl_violates_approved_spec
  ARM=guaranteed_spec_only_source_blocked ACC=1.0 ERR=0.0 ANS=30/50 LINES=0
  ```
- **Proof scope:** the offline demo replays saved candidates on an internal neutral fixture and checks deterministic answerability behavior (allow, out-of-scope refusal, PR diff, underspecified clarification, and stale evidence after an implementation change). Lean proof scope is limited to the stated formal models and assumptions.
- **Boundaries / non-claims:** this demo is **saved candidate replay, not real AI inference**. It uses no external API key and does not claim general human understanding-debt reduction. Live real-AI comparison, external unseen Rails apps, and human evaluation are `not_run`/`blocked`; line reduction is modeled, not measured (`measured=false`).
- **Reproduce and inspect:** rerun `ruby tools/run_spec_only_demo.rb`, then inspect `rails_formal/evidence/work8_end_to_end_demo.json`, `rails_formal/evidence/work8_understanding_50q_report.json`, and `rails_formal/evidence/g4_offline_demo_transcript.json`. Local release-prep checks are reproducible with `ruby tools/gap_50_release_gate.rb release-readiness --output rails_formal/evidence/g4_release_readiness.json`.

---

## What if you could understand a million lines of code by reading a thousand lines of specifications?

Modern software is growing faster than humans can understand it.

Business rules are scattered across models, controllers, callbacks, database constraints, and thousands of tests. AI-assisted development accelerates code generation, increasing the importance of understanding what the resulting software actually does.

**RubyLemma helps recover the specifications hidden in existing software.**

It explores how to extract general properties from Ruby tests, identify ambiguous requirements, and verify selected properties using Lean 4 and executable checks.

> **Yomi (読み)** means *reading* in Japanese.
> RubyLemma helps you read software through its specifications.

🚧 **Research preview** — Verification coverage depends on supported language constructs, models, and explicit assumptions.

## Why RubyLemma?

| Question | How RubyLemma helps |
|---|---|
| What business rules does this application implement? | Extract candidate specifications from existing tests |
| Do my tests uniquely determine the intended behavior? | Find competing specifications and distinguishing inputs |
| Does this implementation satisfy its specification? | Check supported models and replay concrete executions |
| Will this refactoring change behavior? | Compare supported properties and verification evidence |
| Can I answer this question without reading the implementation? | Report what the available specification establishes |
| What remains unknown? | Explicitly report unsupported and underspecified behavior |

## Examples

### Four passing tests. Two different prices.

Consider the following RSpec examples.

```ruby
expect(discount(1000, 10)).to eq(900)
expect(discount(2000, 20)).to eq(1600)
expect(discount(5000, 50)).to eq(2500)
expect(discount(1000,  0)).to eq(1000)
```

What should a customer pay after a 10% discount on ¥101?

Two possible specifications satisfy all four examples.

```ruby
# Specification A — Round down the final price
price * (100 - rate) / 100

# Specification B — Round down the discount
price - price * rate / 100
```

| Price | Discount | Specification A | Specification B |
|---:|---:|---:|---:|
| ¥1,000 | 10% | ¥900 | ¥900 |
| ¥2,000 | 20% | ¥1,600 | ¥1,600 |
| ¥5,000 | 50% | ¥2,500 | ¥2,500 |
| ¥1,000 | 0% | ¥1,000 | ¥1,000 |
| **¥101** | **10%** | **¥90** | **¥91** |

**All four original tests agree. The specifications disagree.**

RubyLemma's example workflow demonstrates how to expose this ambiguity and identify an input that distinguishes the competing rules.

When checking string or collection candidates from a trusted source checkout,
`tools/spec_workflow.rb distinguish` uses Lake to build the imported
`Rails.StringAmbiguity` and/or `Rails.CollectionAmbiguity` modules before
checking the generated proof. A failed or timed-out build leaves the result
`unknown`. Inspect `proof.command`, `proof.stdout` and `proof.stderr` before retrying.

If `tools/spec_workflow.rb generalize` reports `rspec_evidence_document_invalid`,
inspect `verification_errors`. For example, `revision_mismatch` means the
recorded revision could not be verified against the checkout history.
`count_mismatch` means the recorded totals disagree with the expectation
rows. Re-extract from the intended checkout before retrying.

For boolean policy candidates, `tools/version_space_cegis.rb` can run a bounded witness-to-runtime feedback loop. It verifies supplied seed labels by executing those rows against the selected trusted Ruby method, then asks Z3 for a verified distinguishing input, executes it in an isolated subprocess, adds only the returned boolean as an observation, and resynthesizes. A seed label mismatch or runtime failure stops the loop before it can affect candidate selection. The report keeps seed-check results, candidate-space scope, source/input digests, runtime result hashes, and stop reasons. Opaque database constraints, assumptions, unsupported witness types, missing Z3, and budget exhaustion do not count as convergence. For example, `ruby tools/version_space_cegis.rb --allow-execution --spec test/fixtures/version_space/admin_policy.json --impl-file test/fixtures/version_space/admin_policy.rb --class AdminPolicy --method allowed?` discovers `admin=true, active=false` and removes the conjunction candidate based on the executed method result. A unique survivor remains a hypothesis over the supplied candidate set; the loop never approves a business norm.

Rails applications can opt into a real ActiveRecord witness check by adding a `witness_adapter` block to the spec and passing `--rails-root APP`. The adapter boots the app against a disposable SQLite database, applies `db/schema.rb`, creates the mapped record, and runs the oracle in that same process and database. Validation and database constraint rejections stop the loop as unrealizable witnesses; free-text constraints and assumptions without a structured schema binding stop as unknown. This checks only the supplied model, schema, candidate set, and runtime call; it does not infer or approve application-wide business rules.

To keep that request with the versioned unified specification, place the candidate rows, expressions, runtime arguments, and `witness_adapter` under its optional `runtime_validation` field, then run `ruby tools/spec_workflow.rb replay --allow-execution --spec SPEC.json --rails-root APP --impl-file FILE --class CLASS --method METHOD --state STATE.json`. The workflow validates and hashes the unified spec before execution, then records runtime evidence and implementation/spec freshness digests in the resumable state. The report says `semantic_binding: not_established`: no proof maps every unified-spec requirement to the embedded runtime request. Runtime results do not change the spec's approval or proof status.

The remaining decision belongs to the business owner.

### Inspect rule dependencies without booting Rails (#198 W198.1)

Run `rubylemma inspect-rules /path/to/rails-app` from outside the target.
Keep the JSON output private. It includes source locations and dependency
names. Exit 1 means the report needs review, including incomplete scans.
Exit 2 indicates an input or environment error and exit 3 a policy refusal.

Start with `extraction.extracted_rules` and use rule IDs to follow
`extraction.dependency_graph.edges` to candidate callers and callees.
Review `unresolved_edges` in that graph and `extraction.unparsed_regions`
before drawing conclusions. `lockfiles` lists candidate Gem names,
versions and line numbers from Bundler specs sections. A lock entry
cannot show that a particular binary was loaded. The command neither
boots the target app nor approves a rule. Give the advisor the relevant
rule locations and the corresponding expectations from `inspect-specs`.

`rule_risks.properties` uses the same IDs as `extraction.extracted_rules`.
Review matched terms, required methods, rationale and undeclared risk
dimensions for each rule. Hints use names and the full source lines
(including comments), so false positives and omissions are possible.
An unknown classification leaves normal tests as a minimum. It cannot
establish that normal tests suffice. All required methods start as
`not_run`.

For each rule, read `supplemental_review` to plan additional checks
(#33 U1). High computation risk suggests abstract interpretation and
fuzzing. High isolation risk suggests symbolic execution. A required
theorem triggers a proposal to check an external certificate. Each entry
lists its triggers, rationale and an independent check for shared errors.
For example, replay an isolation witness with separately chosen tenant IDs.

These suggestions are recalculated after applying the risk baseline.
`unknown` means the rule has no risk classification. `no_trigger` means
the declared risks fired no additional recommendation. Check undeclared
dimensions in either case. Suggestions stay `not_run` and grant no
execution credit. The links to #176, #177 and #180 identify follow-up work.

For the RF33 request retry/conflict property, `plan` and `ci` also accept
`--live-external-certificate`. This opt-in runs `lake build Rails.RequestCreation`
and a fixed Lean checker at `test/rf33_request_certificate_check.lean`. The
checker proves the exact replay and payload-conflict propositions against the
named `Rails.RequestCreation` theorems and checks their axiom closure. Its
digest is fixed in the Ruby runner; the report also records the current Lean
sources and toolchain input digests. The registry must use property ID
`rf33_request_creation_retry_conflict` and the single property selector
`rf33_request_creation_retry_conflict_v1`. The option accepts no certificate
path or executable code. A changed conclusion fails Lean type checking.

This result is supplemental evidence for the two formal propositions. It does
not establish that the Rails runtime implements them, and does not complete
the property or allow an Issue to close. Runtime behavior, translation and
the remaining required methods still need their own evidence.

To add independently reviewed risks, save the `rule_risks` object as
`reviewed.json`. Keep all rules, add a nonempty `risk_reason` and a
`risk_assumptions` array to each property, and extend `risks` as needed.
Pin the reviewed file's SHA-256 separately and run
`rubylemma inspect-rules /path/to/rails-app --risk-baseline reviewed.json "$REVIEWED_SHA256"`.
The baseline binds to the extracted rules and dependency graph, not a
Git commit. Missing properties, reduced risks and stale bindings are
rejected. Reported approvals and test results are never imported.

### Ask an agent to recommend a specification

Open this checkout in Codex and start a new chat. To use the
[spec advisor](.agents/skills/rubylemma-spec-advisor/SKILL.md) in another project,
copy the entire [rubylemma-spec-advisor folder](.agents/skills/rubylemma-spec-advisor)
into that project's `.agents/skills/` directory first. Enter this in the agent chat:

```text
$rubylemma-spec-advisor
Should a customer pay ¥90 or ¥91 after a 10% discount on ¥101?
Check the pricing docs, tests, and Git history. Cite the evidence for each rule
and suggest a regression test. If the evidence is inconclusive, ask one question.
```

For your own case, include the method name, test file, or OGIS report path.
The agent distinguishes current behavior from the intended rule. It can revise
its recommendation when you answer. A reply about one example does not approve
a general rule. The skill does not sign specifications or write tests automatically.

For a live CEGIS handoff, use a repository checkout with the named fixtures and
Z3 available. Run `tools/version_space_cegis.rb` against the actual implementation,
save its JSON report, and ask the advisor to compare the witness with independent
requirements. The advisor must inspect `initial_observation_checks` first:
`initial_observation_mismatch` may indicate an unverified or incorrect expected
value, an implementation defect, or an environment mismatch. Investigate the
cause before using the candidate results. A successful
`converged_for_supplied_candidates` result means only that runtime observations
select a survivor within the supplied candidate set and domain; it does not
approve that survivor as policy.

Worked example (issue #59 fixture):

```sh
ruby tools/version_space_cegis.rb --allow-execution --spec test/fixtures/version_space/admin_policy.json --impl-file test/fixtures/version_space/admin_policy.rb --class AdminPolicy --method 'allowed?' > /tmp/admin-policy.json
ruby tools/version_space_cegis.rb --allow-execution --spec test/fixtures/version_space/admin_policy.json --impl-file test/fixtures/version_space/admin_policy.rb --class AdminAndActivePolicy --method 'allowed?' > /tmp/admin-and-active.json
```

Both reports accept the fixture seeds `(admin=false, active=true) -> false`
and `(true, true) -> true`. Z3 supplies `(true, false)`: the first runtime
returns `true` and leaves `admin`; the alternate runtime returns `false` and
leaves `admin and active`. The implementation is in
`test/fixtures/version_space/admin_policy.rb:5,11`; the two real-oracle checks
are in `test/version_space_cegis_test.rb:30,55`. These paths establish fixture
behavior, not an independent business rule. A conditional recommendation can
favor `admin` for compatibility only if no authoritative requirement rejects
inactive administrators; that policy question remains unknown. The fake-seed
negative at `test/version_space_cegis_test.rb:90` reports
`initial_observation_mismatch`, `converged: false`, and no rounds, so it cannot
be used as a successful candidate-selection result. No unique survivor or
failed seed sets `normative_approved`.

### Understand an approval policy without opening the implementation

Given a verified specification within its declared scope,

```text
0 ≤ amount ≤ 100,000 JPY
```

the following questions can be evaluated.

| Question | Answer |
|---|---|
| Is ¥50,000 approved? | ✅ Yes |
| Is ¥100,000 approved? | ✅ Yes |
| Is ¥100,001 approved? | ❌ No |
| Is a notification sent after approval? | ⚠️ Unknown |
| Would changing `≤` to `<` affect behavior? | ⚠️ Yes, at ¥100,000 |

A useful specification also tells you which questions it cannot answer.

## How it works

```mermaid
flowchart TD
    A[Existing Ruby and Rails applications] --> B[RSpec and Minitest]
    B --> C[Extract expectations]
    C --> D[Generate candidate specifications]
    D --> E[Lean proof obligations]
    D --> F[Search for distinguishing inputs]
    E --> G[Specification review]
    F --> G
    G --> H[Check implementation correspondence]
    H --> I[Lean proofs]
    H --> J[Ruby and Rails replay]
    H --> K[Quint state exploration]
    I --> L[Specification and evidence]
    J --> L
    K --> L
    L --> M[Understand behavior]
    L --> N[Detect discrepancies]
    L --> O[Review changes]
```

## Quick Start

After setting up the repository dependencies, run the included demonstration.

```bash
ruby tools/run_spec_only_demo.rb
```

Inspect the generated evidence.

```text
rails_formal/evidence/
├── work8_end_to_end_demo.json
└── work8_understanding_50q_report.json
```

Explore the specification workflow.

```bash
ruby tools/spec_workflow.rb --help
```

The full command reference — supported test shapes, candidate families,
replay behavior, and their exact limits — lives in
[docs/reference.md](docs/reference.md).

### Inspect a local Rails project with the Gem

Use Ruby 3.4 or later with Prism, RubyGems and Git. Build from this checkout
and install locally. Run the diagnosis from outside the project being inspected.
The gem declares `json-schema` 6.2.1 as a runtime dependency. Install it first
when installing the built gem from a local file. The command below fetches it
from RubyGems. For a fully offline install, place `rubylemma.gem` and all
transitive dependency gem files from the local cache in one directory, run
`gem generate_index --directory .` there, then run the local install command
from that directory.

```sh
gem install json-schema --version 6.2.1 --no-document
gem build rubylemma.gemspec --output rubylemma.gem
gem install --local --no-document ./rubylemma.gem
rubylemma diagnose /path/to/rails-app > inventory.json
rubylemma diagnose /path/to/rails-app --text
```

Keep the output outside the target. The command inventories files without
loading the application or opening its database. It compares file and Git
state before and after scanning. The Ruby socket guard is process-local.
For an offline setup with RBS signatures, preinstall the `rbs` gem and its
dependencies from your local cache. Without it, signature files are unparsed.

### Resume an installed workflow (#198 W-RF01.2)

Use a private workspace outside the application checkout. With Git, Ruby
3.4+, Prism, RBS and json-schema available, start with the static stages.

```sh
rubylemma workflow run --root ./app --workspace ./private-run --through descriptive
rubylemma workflow show --workspace ./private-run
rubylemma workflow run --root ./app --workspace ./private-run --through spec-map
rubylemma workflow validate --manifest ./private-run/manifest.json
```

The second run rechecks the inventory and reuses unchanged stage records.
Changes to scanned file contents under the same dirty paths invalidate
dependent stages. For a changed commit or dirty path list, use a new
workspace. Pass custom model, refinement, Quint and registry files again
on resume so the corresponding stages read the current bytes.
Use `workflow stage STAGE` for an explicit single step and
`workflow --help` for approval inputs and isolated execution options.

Without human approval, expect exit 3 even when resuming a saved pending
approval. Inspect `stages/approval.json` and `stages/spec-map.json`.
The reference map does not establish a proof of the application. A valid
manifest checks recorded artifacts and can still describe blocked work.
Exit 1 indicates failure, 2 invalid input, 4 a stale or corrupted manifest
and 124 a timeout. Executing selected properties requires explicit
`--allow-execution` and a trusted command in an offline environment.

### Run the neutral Rails consumer (#198 W-RF01.3)

The installed gem includes the two-tenant consumer, its lockfile and the
independent expectations. Use Ruby 3.4 with the locked gems available in
the standard gem location. The child drops user-specific Bundler and Gem
environment variables. From a private directory, check the bundle and run
the demo with a fresh workspace.

```sh
app="$(gem which rails_formal/neutral_rails_demo)"
app="$(dirname "$app")/../../test/fixtures/rails_demo/neutral_rails_consumer"
(cd "$app" && BUNDLE_FROZEN=true bundle check) &&
  rubylemma neutral-demo --allow-execution --workspace ./private-demo --format text
```

The installed command always uses Rails for the neutral consumer. To
test a trusted modified copy of that fixture, add `--consumer PATH`.
For example, removing the tenant check in `app/verified/approval_authorization.rb`
changes a denial from 403 to 200 and inserts an audit event. Expect exit 1
for that counterexample, 0 for a matching run, 2 for invalid arguments,
3 for blocked execution and 124 for timeout.

#### Running from a repository checkout

Install the locked bundle in `test/fixtures/rails_demo/neutral_rails_consumer`
first. Run this command from the repository root with the same Ruby.

```sh
ruby tools/rails_demo.rb --workspace ../private-demo --allow-execution --real-rails --format text
```

The command executes trusted local code in temporary copies. The neutral
consumer uses Rails, a test actor header, Rack requests and SQLite with a
fresh schema for each of 11 scenarios. The bundled `rails_example` still uses
its Ruby shim. Only the checkout script defaults to the lightweight driver for both.
Ruby socket guards and proxy settings do not provide OS-level isolation.

In `report.json`, follow `targets.neutral_consumer.paths` to compare each
independent expectation with the observed response, rescued exception and
database changes. Each path includes source spans and the digest of the
reference specification map. The map describes the leave model. Its unknowns
and unverified requirements remain visible. A passing run establishes only
the selected observations. Review `counterexamples.json` for mismatches and
keep the workspace private.

### Inspect test expectations in a local Rails checkout

With Git, Ruby 3.4+, Prism, BigDecimal and `json-schema` installed, choose
a new directory outside the project. Run this command on a local checkout
with a committed HEAD. No application boot, test execution, database
connection or external LLM is required.

```sh
rubylemma inspect-specs /path/to/rails-app ./spec-review
```

To reproduce the tenant boundary check from a source checkout, run
`ruby test/installed_rails_review_test.rb --seed 198` with Ruby 3.4,
the neutral Rails consumer's locked dependencies and Git. The test installs
the local gem in a temporary directory and uses its wrapper for read-only
inspection. The checkout's `tools/rails_demo.rb` then runs the trusted
neutral app separately with isolated SQLite. Both reports must identify
the same consumer commit. The original request returns 403 with no writes.
Removing the tenant check in a second commit produces HTTP 200 and one
audit insert despite the unchanged denial expectation. The test leaves
the extracted rule pending human review.

The workflow inventories the checkout, extracts evidence and describes
scenarios. It leaves approval pending and generates a verification plan.
Keep the output private because it includes source text. The manifest
binds the five stage files to the checkout. The JSON summary on stdout
gives the digest of `review.json` and the manifest checksum. Use a fresh
output directory when the source changes.

In `review.json`, open an expectation’s `verification` object to see
its scenario IDs, matched risk terms and required methods. For example,
`method_reasons.theorem` lists the risk dimensions that call for a proof.
`always_required` means the method applies even without a risk hint.
For each expectation, `verification.supplemental_review` uses the same
selection rules as `inspect-rules`. For example, high authorization risk
suggests symbolic execution. Read the triggers and `independent_check`
before choosing a test. The CLI recomputes suggestions from the effective
risks and required methods after applying a pinned baseline. Suggestions
stay `not_run` and do not satisfy any required method.

Check `missing_or_incomplete` for missing evidence and
`missing_required_risk_dimensions` for risks that still need a decision.
The rationale and exclusions come from the verification plan. A pinned
baseline also supplies the reviewer's reason and assumptions, with its
digest at the top level. These fields grant no approval or execution credit.

Each expectation gets one entry in `registry.json`, including unsupported
expressions. Scenario IDs link back to those entries. Review the suggested
risks before using the plan. English tokens and Japanese terms in paths and assertion
expressions suggest high risk. For example, `DBTransaction` suggests
CRUD and isolation, and `別テナントの承認権限あり?` suggests isolation,
approval and authorization. `authorized?` suggests authorization and
`idempotent?` suggests synchronization. `state_machine` suggests transition checks
under the approval dimension. Rails names such as
`ActiveRecord::StaleObjectError` suggest concurrency, while
`ActiveRecord::RecordNotUnique`, `foreign_key` and `unique_index` suggest
database integrity checks. Look for normalized names in `risk_terms`.
These multiword hints match within one identifier.
Japanese terms match inside compounds and negations, so `権限なし`
still signals a permission check. These hints do not decide whether
access should be granted. Review older baselines again if newly detected
dimensions were omitted or rated lower. With no match, the initial estimate is low CRUD risk.
Undeclared dimensions still require review. All methods start as `not_run`.

Read `stages/verification-plan.json` for required methods and gaps. An empty
inventory blocks planning. To reconsider risk assignments, edit a copy of
the registry and run `rubylemma plan /path/to/copy.json`. Preserve the
original for the manifest checks.

For workflow candidates, the planner checks the predicate, linked RSpec
source and preceding actions in the same example for risk terms. Inspect
`registry.properties[].risk_terms` in the plan. Each match requires a high
rating in that dimension, even when supplying `--property-registry`. The
registry must preserve the exact candidate IDs, descriptions, and `risk_terms`
from the generated evidence. If present, `candidate_status` must match the
workflow approval record. An unmatched
candidate starts at `crud/low` pending review. The workflow preserves the
supplied registry and its digest but checks all eight risk dimensions even
when the input sets `require_all_risk_dimensions` to false.
Start a fresh workspace for manifests created before this risk rule. Their
contract digest differs, so resume rejects the old plan.

#### Apply an independently reviewed risk baseline (#33)

Give a reviewer a copy of `registry.json` for the same checkout. For every
property, retain the source, ID, description and suggested risk levels.
Add or raise dimensions in `risks`, supply a nonempty `risk_reason` and
list assumptions in `risk_assumptions` as an array of strings. An empty
array means the reviewer stated no assumptions. A transaction suggests
both CRUD and isolation risk. A state transition suggests approval risk.
These word matches are provisional and can miss domain-specific risks.

Use the SHA-256 of the reviewed file from a trusted channel. A hash alone
does not authenticate a reviewer. Choose a fresh output directory.

```sh
rubylemma inspect-specs /path/to/rails-app ./second-review --risk-baseline reviewed.json "$REVIEWED_SHA256"
```

When handing this registry to the workflow planner, pass the same baseline
file and digest again. The workflow reloads the baseline, checks its digest,
and rejects risk, reason or assumption changes since `inspect-specs` wrote the
registry. A baseline-bound registry cannot be planned without these arguments.
The baseline option applies only to `extracted_test_expectations` registries.

```sh
rubylemma workflow run --root /path/to/rails-app --workspace ./plan-workspace \
  --through verification-plan --property-registry ./second-review/registry.json \
  --risk-baseline reviewed.json --risk-baseline-sha256 "$REVIEWED_SHA256"
```

Keep the digest pinned independently. It binds the baseline bytes; it does not
authenticate who reviewed them or approve the resulting plan.

The verification-plan artifact records the absolute paths and SHA-256 digests
of the supplied registry and baseline. A resume without those flags checks the
files at those paths and reuses the plan only while the bytes still match.
Moving, deleting or editing either file makes the resume exit with invalid
input (exit 2). To plan again, pass `--property-registry` and, for a
baseline-bound registry, `--risk-baseline` plus the same
`--risk-baseline-sha256` digest. A changed baseline requires a newly reviewed
baseline, its new digest, and a registry regenerated from that baseline.
Workspaces created before source paths were recorded require these explicit
input flags on resume; this lets the workflow validate the current files
instead of guessing which external files produced the saved plan.

Regenerate older baselines that lack `risk_inputs_sha256`. The comparison
uses the inventory manifest and extracted evidence. It also hashes Ruby
files outside the analyzed categories (`.rb`, `.rake`, `.ru`, `.gemspec` and
`Rakefile`) without loading them. This catches uncommitted changes to
helpers such as `app/verified`. Files outside these categories without an
inventory content digest have no content guarantee.

A digest mismatch, changed source or commit, missing or duplicate property,
unknown risk or downgrade exits 2. A valid baseline adds obligations to
the plan and records its digest in `registry.json`. The command ignores
supplied method results, approvals and gap exceptions. It exits 1 with
review pending. Undeclared dimensions still need review. Running `plan`
directly on an edited file does not perform this baseline comparison.

- Read `expectations` for test statements, expected and actual expressions,
  source lines and digests. The expressions come from source, not a test run.
  `possible_definitions` matches method names only. Check the receiver and
  dispatch before treating any definition as the implementation.
- Only supported scenario actions produce `scenario_candidates`. An
  unsupported RSpec expression can still be useful to a reviewer. It
  retains its semantic status and contributes no proof.
- Give the [spec advisor](.agents/skills/rubylemma-spec-advisor/SKILL.md)
  the local review and applicable requirements. Ask it to identify one
  boundary where two interpretations differ and recommend an example
  that would distinguish them. Do not infer approval from test coverage.

Exit 1 with `pending_review` is expected for an unapproved report. No
expectations or candidates yields `incomplete` and exit 1. Input or setup
errors return 2, policy rejections return 3 and stage timeouts return 124.
The command never returns a verified specification.

### Replay a trusted leave policy with Ruby, Quint and Lean (#36)

The Gem ships the [neutral leave contract](test/fixtures/rf36/REQUIREMENTS.md)
and its [single-file Ruby implementation](test/fixtures/rf36/neutral_policy.rb).
Use an implementation of the same `Rf36NeutralPolicy` API, including
`approve?`, `effects_for` and `convert`. The command copies it into a
temporary test tree. It executes arbitrary Ruby with your permissions.
Use only trusted code. Relative project dependencies are not copied.

Use Ruby 3.4 with Minitest 5, rspec-core and rspec-expectations 3.13,
Prism, json-schema and BigDecimal, Git,
Quint 0.35.0 and Lean 4.36.0. Set `QUINT_BIN` and `LEAN_BIN` to absolute
executable paths if necessary. Use a new output directory on each run.
The replay stages the packaged `lean-toolchain` for elan in the temporary
suite and minimum replay directories. An explicit Lean binary or an elan
override can still select a different compiler. Inspect `lean_version` in
the report and in `pbt_rerun.minimum_models.lean` for the version command,
exit code and output. The pin digest alone cannot identify the compiler.

```sh
rubylemma replay-leave --allow-execution ./my_policy.rb ./leave-evidence
```

Before writing the report, `replay-leave` and `replay-native-leave` recheck
the supplied policy and any service against the snapshots they ran. If the
bytes differ or a file is no longer readable, the CLI exits with code 1.
The report lists `changed_inputs` (`policy` or `service`), and sets
`execution_complete` to false for `replay-leave` or `status` to `incomplete`
for `replay-native-leave`. Observations describe the original snapshots.
This check does not lock the files or detect edits reverted before the check.

Inspect `report.json`, the three suite logs and, when available,
`observations.json` in the output directory. The replay compares fixed
controls and generated Ruby decisions with Quint and Lean. A complete
run requires 5 Ruby tests, 5 Lean tests and 3 differential tests. Each suite must
report exactly one Minitest summary with positive assertions and no failures,
errors or skips. Ambiguous summaries leave the counts null and the replay
incomplete. The
`inputs` map in `report.json` includes the SHA-256 digests of both
`NeutralPolicy.lean` and `LeaveEffects.lean`. Within the differential suite,
a separate RSpec process receives only the arguments for each valid PBT
call, runs the supplied Ruby again and checks authorization and total usage. The `rspec`
summary in `observations.json` includes the input and target digests,
example counts and exit code. Each row preserves the RSpec result alongside
the PBT, Quint and Lean results in input order, including duplicates.
Missing RSpec dependencies prevent a complete run. For ordered effects use the separate command below.
The actor/request converter has a separate Ruby regression. In a source
checkout with Quint and Lean, run
`ruby test/rf36_generated_arguments_test.rb --seed 36` to check the generated
Quint call independently. Swapping total and requested days in a temporary
copy changes the exact-balance decision from allow to deny while Ruby and
Lean still allow it. This is a separate regression outside the replay counts.
The target revision is unknown
unless its committed Git blob matches the supplied bytes. Exit 0 means the
sample suites ran successfully. A failed or incomplete suite returns 1,
and usage or setup errors return 2. The independent expectation is pending
human approval. These logs provide local observations, not a signed
attestation or a proof of arbitrary application code.

#### Check local execution evidence (#36 R3)

From a checkout, run `ruby test/rf36_negative_test.rb --seed 36` and
`ruby test/review_36_37_38_test.rb --seed 36 -n /test_36_/` with Quint
and Lean installed. Check the skip count as well as the exit code.
For a trusted plan, `RailsFormal::VerificationPortfolio::OracleAdapter`
runs the commands and compares their results in the same Ruby process.
A saved report or a caller-supplied `live_results` hash cannot establish
a fresh run. This assumes a trusted local Ruby process and toolchain.
The runner label provides no remote authentication.

#### Reproduce a finite-domain audit (#211 PBT7.C4)

Run `ruby tools/gap_211_pbt.rb verify --seed 211 --budget 60 --trials 1 --output retry-audit.json`
from the checkout to exercise the insufficient-sampling control. Expect
exit 1. In the report, `pbt7_c4.reproduction_commands.audit` reruns the
generation audit and `pbt7_c4.reproduction_commands.verify` repeats the
combined check. Both retain the single trial per domain. Compare the
domain results against `pbt7_c1.domains`. Omitting `--trials` selects the
default budget for each domain and changes the experiment.

#### Replay a shrunk approval retry through Rails (#211 PBT7.C3)

With the locked `rails_example` bundle installed, run from the repository
root. Use a new private directory to keep the generated RSpec, controller
copies, SQLite databases, observations and per-process logs. Omit the
environment variable to discard the temporary files after the test.

```sh
GAP211_RAILS_EVIDENCE=../retry-evidence ruby test/gap_211_rails_replay_test.rb --seed 211
```

The generator shrinks a retry to one day. The Rails adapter starts with
two days available and spends one on the initial approval. The model's
expected zero is the additional usage on retry. A modified controller
returns the recorded one-day response while charging a second day in
SQLite. Ten fresh RSpec processes must detect that exact violation.
Ten more run the same spec against the original controller and must
observe no additional usage. The test compares responses and persisted
balances across replays. It covers one manager in the neutral example,
with a fixed clock and seed. No external approval service is called.

#### Compare ordered leave effects (#36 R2)

```sh
rubylemma replay-leave-effects --allow-execution ./my_policy.rb ./effect-results
```

Use a trusted single Ruby file defining
`Rf36NeutralPolicy.effects_for(approved:)` and a new output directory.
This executes Ruby code with your permissions. Set `QUINT_BIN` and
`LEAN_BIN` as above. The Ruby probe, Quint and Lean each run separately
for both Boolean inputs. Each must return the exact ordered list of
event names specified by the proposed controls. A Ruby symbol is invalid
even if JSON would serialize it as the expected string.

Inspect the private `report.json`, logs and `effects.itf.json`.
Exit 0 means both lists match across the three processes. Exit 1 covers
differences and incomplete runs. The `mismatched` and `incomplete`
lists retain both outcomes when they coexist. Exit 2 indicates usage or
setup errors, including a missing parent directory.
The Lean theorem `Rf36NeutralPolicy.ordered_effects` covers both branches
of the pure model. This command does not observe database transactions,
prove application code or grant approval.

#### Observe a leave service on SQLite (#36 R2)

With Active Record and sqlite3 installed, add a trusted single-file service
following the [example](test/fixtures/rf36/leave_service.rb):

```sh
rubylemma replay-leave-effects --allow-execution --service ./leave_service.rb ./my_policy.rb ./db-results
```

Before writing the effects report, the CLI compares the policy and any supplied
service with the bytes it ran. If a file has changed, disappeared or become
unreadable, the command exits with code 1 and reports `incomplete`.
`changed_inputs` identifies the affected files (`policy`, `service`).
Individual observations still describe the original snapshots.

From a checkout, run
`ruby test/rf36_gem_replay_test.rb --name /installed_wrapper/ --seed 36`
to build and install the gem in a temporary directory and exercise its wrapper
with the example service. The test uses the local test dependencies. It checks
that an attempt by a manager from another tenant rolls back without changing
the database. Removing the tenant guard from a temporary policy copy must
produce exit 1 and show a committed approval in the SQLite audit table.
This exercises the sample service on Active Record and SQLite only.

To link static rule IDs and their verification obligations to a fresh
RF36 replay, run the following from outside a trusted checkout. Both
The read-only inventory and leave replay ignore inherited Git repository
and index overrides and Git replacement refs. Leave replay records a source
revision only when the file bytes match the original committed blob. A match
for the two selected files does not imply a clean checkout.

Ruby paths are relative to the checkout and must implement the RF36
interfaces. The output must be a new directory outside the checkout.

```sh
rubylemma replay-leave-rules --allow-execution ./consumer app/policies/leave_policy.rb app/services/leave_service.rb ./rule-results
```

To carry an independent risk review into this replay, prepare the full
`rule_risks` registry with `inspect-rules` as described above. Keep the
review file outside the target and obtain its digest separately.

```sh
rubylemma replay-leave-rules --allow-execution ./consumer app/policies/leave_policy.rb app/services/leave_service.rb ./reviewed-results --risk-baseline reviewed.json "$REVIEWED_SHA256"
```

Before running either source file, the CLI checks the digest, extracted
rules, dependency graph and reviewed risk levels. A stale baseline exits
2. On a valid replay, `rule-evidence.json` includes `risk_baseline_sha256`
and the three selected rules retain their reviewed reasons and assumptions.
Their verification obligations are computed again. A claimed pass in the
review file cannot change `not_run` or approve the business policy.

This executes copies of both files with your permissions. Keep the
output private. In `rule-evidence.json`, follow each observation site
relative to `report.json`'s `runs` object. The report digest binds the
commands, logs and observed inputs to this review. The source commit
covers only the two selected files and is unknown unless both match
committed bytes at the same revision. The temporary copies have no Git
binding of their own. Static method locations cannot prove dispatch.
Lean and Quint cover the ordered lists for approval and rejection.
They do not prove the policy or database implementation. Exit 1 always
requires review, including on a mismatch or incomplete run. Check
`execution` and the raw report. No portfolio obligation is discharged
automatically. Exit 2 indicates an input or environment error.

Use `balance_review` to discuss whether a manager may approve the entire
remaining balance. It compares the same database replay at one unit below,
at and one unit above the balance. With six units left, the bundled rule 4
proposes accepting five and six and rejecting seven. A policy that rejects
six can therefore show `observed_match: strict` and `recommendation: inclusive`.
Review the example, rule text, source version and digest with the application
owner. The bundled rule is a proposal for this application. The CLI leaves
`normative_approved` false. An incomplete database replay or a stale reference
produces `withhold`. Other discrepancies still require separate review.

Check both `incomplete` and `mismatched` in the review. A database
failure can coexist with a wrong Ruby event order. Each rule lists
observation counts and the status of the producing run. A nonzero
count alone does not establish complete coverage. Use `runs` to locate
the command, exit code, error, log digest and any Quint trace. For
example, inspect `runs.database.log` under the results directory if the
database probe failed. A missing exit code means the runner did not
record an exit. Missing or empty observation sets are listed separately
in `missing_observations`.

When a completed database run reports policy differences, the same
execution opt-in also permits up to 13 fresh probe processes. Each
uses a fresh temporary database per request and repeats the direct
service controls. The `counterexample` section starts with the first
failing request alone, then adds preceding requests in their original
order. It stops at the shortest contiguous suffix that reproduces the
final decision, SQL sequence, change count and database snapshots.
This does not minimize argument values or arbitrary subsequences.
Review `calls`, `expected`, `observed` and the per-attempt log digests.
A probe error stops the search as `incomplete`. A failure that disappears
on every retry is `not_reproduced`. Neither changes the initial verdict.

When a direct database control differs, `database_counterexample` reruns
the first differing service call alone against a fresh SQLite database.
Its `input` is [approved, request ID, employee ID]. Compare the SQL, change
count and durable rows in `observed` with the original frame in the report.
A failure that requires earlier calls may be `not_reproduced` in isolation.
The initial mismatch still stands. This check does not prove SQL refinement.

A direct service mismatch reproduced in isolation also writes a private
`defect-candidate.json` for #199. From a repository checkout, check it with

```sh
ruby tools/defect_registry.rb verify --root ./rule-results --registry defect-candidate.json
```

The single-entry draft uses a local placeholder ID `RF-DEF-0000`. Do not
append it directly to the shared registry. The verifier checks the digest of
`rule-evidence.json`; it does not establish provenance, verify a fix, or run
the generated RSpec. The entry remains `unverified` and contributes zero
verified defects. With `--execute`, the registry reports `not_run` if no
entries ran and `partial` if only some ran.

For the separate #199 neutral ActiveRecord regression catalog, run
`ruby tools/defect_regression.rb verify --execute` from a checkout.
The generated RSpec must fail on the expected violation in buggy mode and
pass in fixed mode. The runner checks the generated source between runs
and reads one non-pending example from RSpec's JSON formatter. Console logs
do not supply a verdict. These fixture results do not establish a fix for
a consumer application or satisfy outstanding Quint or Lean checks.

Run `ruby tools/defect_approval_models.rb` separately for the #199
authorization and day-boundary models. Set `QUINT_BIN` and `LEAN_BIN` if
the tools are outside PATH. The runner supplies the same 60 inputs to Lean,
a deterministic Quint simulation with a nonnegative balance invariant, and
both ActiveRecord modes for each scenario. Each result lists the decision
(0 forbidden, 1 rejected, 2 approved), remaining balance and approval audit
count. Difference indices refer to the zero-based input list.

The Lean theorems cover denial and day boundaries for one pending request
owned by a member. The comparison uses in-memory SQLite. It does not prove
Ruby or SQL refinement, explore concurrent schedules, or discharge the
other five scenarios. The catalog's standalone execution does not import
this separate report as proof credit.

For the other five scenarios, run `ruby tools/defect_transaction_models.rb`.
This compares Quint with ActiveRecord on 72 nonempty operation prefixes
in each of two modes. It covers local and foreign writes, repeated approval,
success and rollback in either order, retries across three tenant/key pairs,
and all six interleavings of two workers that each read before committing.
The runner checks both the database observations and the fixture verdicts.
Each row starts with a response code indexed by `status_codes`. The other
values are the two versions, balance and approval counts, request and audit
counts, or write count, audit count and returned row ID, depending on the
scenario. Unused fields are zero. These are deterministic SQLite schedules,
not a test of parallel database connections or an exhaustive state search.

To repeat the race with two live ActiveRecord connections, run
`ruby tools/defect_concurrent_approval.rb`. Each worker keeps its own
connection to a temporary SQLite file. Six ordered schedules are compared
with the transaction runner. Two more cases release both workers together
after both have read the original balance. With one day left the fixed
service must approve exactly one request. With two days it must approve
both. A separate read-only connection checks persisted requests and audits.
Parallel events are reported in worker order within each phase. A timeout
or lock error fails the run. SQLite can serialize writes, so this does not
establish PostgreSQL isolation or all possible thread interleavings.

For a reproduced decision mismatch, review `leave_regression_spec.rb`
and its digest under `counterexample.regression`. Run it against a trusted
policy before and after a fix with RSpec installed. For example, in a
POSIX shell run

```sh
RF36_POLICY=./consumer/app/policies/leave_policy.rb rspec ./rule-results/leave_regression_spec.rb
```

The generated spec keeps the failing calls together and runs separate
allow and deny controls. Each example uses a new Ruby process. The
inputs and expected decisions come from the bundled independent RF36
fixture, whose business approval is pending. The embedded checksum
catches accidental edits, not deliberate rewriting of the spec. Generation
leaves execution as `not_run`.

If Ruby returns events in the wrong order, `effects_regression` points to
`leave_effects_spec.rb` even when the approval decision and SQL checks
agree. Review the spec and its digest before running it with RubyLemma
and RSpec installed.

```sh
RF36_POLICY=./consumer/app/policies/leave_policy.rb rspec ./rule-results/leave_effects_spec.rb
```

The example checks both event lists from `effects_for` using the bundled
Ruby probe and independent fixture. It rejects a changed probe, changed
fixture or incomplete run. It does not execute SQL or recheck the Lean
and Quint models. A separate database failure stays visible in the
original report. An incomplete Ruby probe produces no effects spec.

A completed database mismatch also produces `leave_database_spec.rb`.
Review `database_regression` in `rule-evidence.json` for the spec, probe
and expectation digests. With RubyLemma, Active Record, sqlite3 and
RSpec available, run the spec against trusted implementations.

```sh
RF36_POLICY=./consumer/app/policies/leave_policy.rb RF36_SERVICE=./consumer/app/services/leave_service.rb rspec ./rule-results/leave_database_spec.rb
```

The spec reruns the bundled database probe on fresh temporary SQLite
databases. It checks all 13 policy inputs and eight direct service
controls, including crossed IDs and rollback effects. An incomplete
probe, changed expectation or changed probe fails the example. It does
not use a production database or prove arbitrary SQL behavior. A
database-only mismatch can produce this spec without a policy spec.

The service entry point is
`Rf36LeaveService.call(connection:, approved:, request_id:, employee_id:)`.
Use the supplied Active Record connection. Each direct call gets a fresh
temporary SQLite database. Both approval and rejection exercise every
combination of requests 17 and 18 with employees 42 and 43. The crossed
pairs expose services that derive the employee ID from the request ID.
Approval should persist the request flag and
one audit row. Rejection should attempt the audit insert and roll it back.
This is a synthetic contract. The service runs with your permissions.
The temporary database does not sandbox code that opens other connections.

`runs.database` retains the SQLite statement sequence, row-change count
including rolled-back writes, and snapshots from a separate read-only
connection. The runner compares the order against the proposed controls
independently of the policy's declared list. The SQL vocabulary is limited
to the example's statements and transaction delimiters. Unsupported SQL
leaves the observation incomplete. The eight direct service controls exercise both Boolean inputs
independently of authorization.

With `--service`, the policy file must also implement
`Rf36NeutralPolicy.approve?` as in the [sample](test/fixtures/rf36/neutral_policy.rb).
The probe calls it on all 13 fixed inputs, with a fresh database per case.
Each Boolean result drives the actual service for request 17 and employee
42. An expected `ArgumentError` must leave the connection idle with no
observed SQL and no changes. Inspect `runs.database.cases` for inputs,
decisions, events and durable rows. `policy_differences` identifies failed
cases separately from the eight direct controls. A matching event list
cannot compensate for a wrong decision. This does not verify production
schemas, other connections, jobs or external services.

#### Detect a shared error in the leave decision (#36 U1)

From a repository checkout with Action Pack, Rack and Z3 installed, run
`ruby test/rf36_shared_error_test.rb --seed 36`. Set `Z3_BIN` to the native
solver executable if needed. Set `RF36_SHARED_REPORT` to a new file path
to retain the control inputs, HTTP responses, policy hashes, generated
SMT queries, solver output and mismatches.

The test posts 13 controls to a Rails API controller. Eight valid calls
also run through the policy expression evaluator and Z3. The other five
must return HTTP 422 with `ArgumentError`. The test changes the Ruby and
policy files together in temporary copies. Requiring a strict balance
incorrectly rejects an exact fit. Removing tenant isolation incorrectly
allows another tenant's manager. Removing the manager check lets both a
member and an auditor approve requests. Removing the requester check
allows self-approval. Across these four mutations, all three evaluations
agree on five wrong decisions. The independent controls expose all five.

This check covers the decision in a test route. It does not exercise
authentication, persistent state or the complete set of native oracles.
The proposed controls still require human review.

#### Cross-check the leave decision with Rust (#36 U1)

From outside the checkout, use the installed Gem and a fresh directory:

```sh
rubylemma replay-native-leave --allow-execution ./native-leave
```

By default this runs the packaged neutral policy. The CLI checks a fresh
run ID and the report digest emitted by the test
process before publishing `report.json`. It rechecks the 13 independent
controls, four shared mutations, Rust inputs and outputs, Rails, IR and Z3
decisions, and ordered generated observations from Ruby, RSpec, Lean and
Quint. Missing or contradictory evidence leaves the diagnostic log without
a successful report. This local consistency check assumes a trusted child
process. It does not authenticate a hostile runner or grant policy approval.

To compare a trusted single-file implementation of
`Rf36NeutralPolicy.approve?` as well, run

```sh
rubylemma replay-native-leave --allow-execution --policy ./my_policy.rb ./native-comparison
```

This executes your Ruby code with your permissions. Only the supplied
file is copied. A separate Rails controller posts all 13 fixed cases and
each accepted generated call to your implementation, preserving duplicates.
The packaged suites still exercise the bundled policy. The additional
`external_policy` section compares your Rails responses with Rust on
those inputs. It records the file digest, Git revision when the committed
bytes match, responses and every difference with the input and both
outcomes. A completed mismatch prints the report path and exits 1.
If the probe fails or times out after 180 seconds, inspect `native.log`
instead. Use `replay-leave` for the target's full Ruby and effect tests.

A separate RSpec process runs your implementation on every accepted
generated input. It receives the calls in order without reference answers.
The examples check authorization and the total usage limit. The runner
checks the example indices in execution order, including duplicate inputs.
Only failures from the policy expectation itself can confirm a mismatch.
If a hook also raises or an example is missing, the replay is incomplete.
Inspect `external-rspec.log` before trying to reproduce the minimum.
`external_policy.rspec` records the decisions, failed indices, exit code,
command, and digests of the inputs, target, runner and `external-rspec.log`.
Indices start at zero and refer to `trace.observations`. A missing or
non-boolean decision, pending example or inconsistent failure list leaves
the RSpec result `incomplete` and the CLI exits 1. This check excludes the
fixed invalid-input controls, which still run through Rails.

The CLI also runs the generated PBT directly against your unmodified
file, even when Rails and RSpec agree. Inspect `external_policy.pbt`
and its private `pbt.json`. The bundled run stays under `trace.pbt`.
A pass requires a fresh successful process, the supplied file digest,
the same contract, generator, seed, trial counts and coverage distribution,
and no failures. The private `pbt-calls.json` records each accepted
generated call and its return value in order, retaining duplicates.
A Ruby TracePoint observes the generated test's call boundary and excludes
additional calls made during shrinking. The supplied file is unchanged.
The CLI checks the trace digest and compares each input and boolean
decision with the corresponding `trace.observations` row checked by the
bundled RSpec, Quint, Lean and Rust runs. See
`external_policy.pbt.ordered_calls` for the count and zero-based indices
of differing decisions. Missing or reordered calls leave that comparison
incomplete. An incomplete PBT prevents a successful CLI exit. The reports assume trusted
local code and tools and provide no signed execution attestation.

For a Rails or RSpec mismatch or a confirmed PBT failure, inspect
`external_policy.minimum_replay`. The command uses that same PBT run
to search for the first failing postcondition in contract order. If found, it writes
`minimum.json` and replays that input in fresh Ruby, Rails and RSpec
processes, a new build of the same Rust source, Quint and Lean.
The combined status is `reproduced` only when Rails and the one failing
RSpec example in `minimum-rspec.log` observe the same failing Ruby
decision and Rust, Quint and Lean agree on the opposite decision. The flag inside
`minimum.json` covers the Ruby replay alone.

When the combined status is `reproduced`, the CLI also writes
`minimum_regression_spec.rb`. Check the file and witness hashes under
`external_policy.minimum_replay.regression`. The generated example starts
as `not_run`. Run it with a trusted policy before and after your fix.

```sh
RF36_POLICY=./consumer/app/policies/leave_policy.rb rspec ./native-results/minimum_regression_spec.rb
```

This example checks one isolated Ruby decision against the decision
shared by Rust, Lean and Quint. It does not repeat the database or model
runs. The proposed business rule still requires review.

To exercise the full repair cycle from the source checkout, run
`ruby test/rf36_native_cli_test.rb --seed 36 -n /self_approval_minimum/`.
The test removes the self-approval guard in a temporary policy. It checks
which generated calls change, then checks the CLI's replay results for
Rails, RSpec, Rust, Quint and Lean. In the first failing input, manager 1
approves their own one-day request with one day remaining. The test runs
the generated spec twice against the same file path. It must fail on
the altered policy and pass once the original guard is restored.

This minimum is for the finite Ruby postcondition. It may expose a
different defect from the first reported difference. Invalid inputs and
sequence-dependent failures need not have an isolated minimum. Missing
observations leave the combined status `incomplete` with an explanation.
The original differences remain in the report and the command still
exits 1. Keep generated files private, including `leave_spec.rb` and
`pbt.json` when present.

To include the Active Record service in this same run, add `--service`
after `--policy`. Use the service interface and dependencies described
under [Observe a leave service on SQLite](#observe-a-leave-service-on-sqlite-36-r2).

```sh
rubylemma replay-native-leave --allow-execution --policy ./my_policy.rb --service ./leave_service.rb ./native-db
```

The command always retains the eight direct service controls and 13 policy
cases when the database probe completes. A reproduced minimum from this
run goes first in a fresh SQLite database. The policy receives only the
inputs. The comparison uses the independent Rust decision confirmed by
Quint and Lean. Inspect `external_policy.database.cases.minimum` for the
actual decision, SQL, events and durable rows, and `minimum_sha256` under
`external_policy.database` to identify the witness. A missing or incomplete
database run prevents exit 0. No saved report is accepted as input.
The remaining generated cases still exercise the decision only.

For a database mismatch, look for `external_policy.database.regression`.
Check the recorded spec, fixture and probe hashes before running the
generated example against trusted files with RubyLemma installed.

```sh
RF36_POLICY=./my_policy.rb RF36_SERVICE=./leave_service.rb rspec ./native-db/leave_database_spec.rb
```

A service-only mismatch retains the eight service controls and the 13
policy cases. When the database run included a reproduced minimum, the
spec embeds its call and expected decision and checks it first. Compare
`regression.minimum_sha256` with the digest of `minimum.json`. An incomplete
minimum prevents generation of this spec. Its initial execution status
is `not_run`. The spec exercises Active Record and SQLite with the supplied
policy and service. It does not rerun Rust, Lean, Quint or the PBT search.

The native command needs the replay dependencies
above, Action Pack, Rack, Z3 and Rust. Use trusted toolchains. Set
`Z3_BIN`, `QUINT_BIN`, `LEAN_BIN` and `RUSTC` to absolute paths as needed.
The command compiles and executes Rust and runs the Rails shared-error and
cross-runtime suites. Inspect `native.log` for failures. Only a complete
run publishes `report.json`. Exit 1 indicates incomplete execution,
including the 240-second timeout. Usage and directory errors return 2.
Keep both files private. The observations do not grant normative approval.

Run `ruby test/rf36_native_test.rb --seed 36` from the checkout with the
dependencies above and a Rust compiler on PATH. Set `RUSTC` to select a
compiler and `RF36_NATIVE_REPORT` to a new private file to retain the
observations, witness IDs, compiler version and source and binary hashes.

The test compiles [a separate Rust implementation](test/fixtures/rf36/reference.rs)
of the first five leave rules. It receives only arguments. It checks the
13 fixed cases and every accepted input from a fresh PBT, RSpec, Quint
and Lean run. Unmodified Rust must expose five wrong decisions across
four shared faults. The test then compiles four separate Rust copies.
They reject an exact fit, ignore tenant boundaries, allow non-managers
or permit self-approval. The role mutation affects both the member and
auditor controls. For each fault, Rails, the policy interpreter, Z3 and
mutated Rust agree on the wrong decisions. The independent controls
identify all five. Each `common_errors` entry in `report.json` uses the
first affected case ID as its key. Read `differences` for the full set of
affected cases. The entry also records the
mutant's decisions, source and binary hashes, and matching Ruby and policy
hashes. Empty or malformed input and integers outside the signed 64-bit
range stop the probe. The numeric string in the fixture represents an
invalid request. This comparison covers the synthetic input domain and
decision only. It leaves effects, conversion and human approval open.

#### Review the proposed rules before approving them

The `replay-leave` command runs a separate Ruby probe against the supplied file.
Open `review.json` alongside `report.json`. The former pairs the proposed
answers with observed values for 13 decision and exception cases, two
ordered effects lists and one argument conversion. Each entry quotes its
basis in the versioned neutral requirement. An incomplete probe cannot
establish agreement. The review is advisory and does not change suite
verdicts. A matching observation is not human approval.

In `review.json`, start with `balance_review`. For the neutral example,
a manager in the same tenant approves another employee's request with six
days remaining. Both candidate rules allow five days and deny seven.
Only `inclusive` allows six. Rule 4 of the neutral requirement supports
that choice. A policy using `strict` would prevent use of the last day.

`recommendation` uses the boundary annotation in the proposed controls,
the requirement file digest and the three adjacent examples.
`observed_match` describes only those three runtime observations.
When the referenced rule and controls agree, `reference_conflicts` lists
observations that contradict them, including a strict refusal at exactly six.
When `observed_match` is `neither`, both review commands withhold the
recommendation. Check `unexplained_controls` against the example IDs.
For example, rejecting five days with six remaining contradicts both rules.
In `replay-leave-rules`, inspect the counterexample's call sequence if the
same control failed. A previous request may have changed the result.
`referenced_boundary` records the bundled interpretation for discussion.

The review checks the requirement, expectation and probe digests against
the replay inputs before and after the probe. A mismatch, a stale reference,
conflicting proposed answers or an ambiguous comparison yields `withhold`. Read the cited text before deciding whether it applies
to your app. The annotation is a local interpretation without a signature.
Neither the recommendation nor a matching result changes approval.

The installed Gem includes the [spec advisor](.agents/skills/rubylemma-spec-advisor/SKILL.md).
Find its directory with
`ruby -e 'puts File.join(Gem::Specification.find_by_name("rubylemma").full_gem_path, ".agents/skills/rubylemma-spec-advisor")'`.

The Gem keeps offline installation independent of the demo toolchain. The
proof demos use Lean 4.36.0, selected by the Gem's included `lean-toolchain`
file. Install that toolchain with `elan toolchain install leanprover/lean4:v4.36.0`.
The extraction demos need Prism 1.9 or newer below 3.0 and RSpec 3.13 in the
host Ruby environment. Install them with `gem install prism --version ">= 1.9, < 3.0"`
and `gem install rspec --version "~> 3.13.0"`.
The `factory` demo also needs Active Record and SQLite in the host Ruby
environment.

`rubylemma discover DIR` runs the candidate, general-property, and RSpec
writeback demo. Its output identifies the reviewer choice as a scripted demo
fixture. Top-level `human_signed` and `normative_approved` remain false. The
scripted flags appear only under `demo_fixture`, not as user approval.
Do not use the demo signature, result, or generated RSpec example as evidence or
approval for another application.
`rubylemma factory DIR` runs the bounded FactoryBot and `let!` extraction demo.
Both commands compile their included Lean source module into a temporary
directory before checking the generated certificate, so they do not need a
RubyLemma source checkout or prebuilt Lean files. `rubylemma disambiguate DIR`
is a canned fixture that contains a scripted reviewer choice; do not use its
signature or result as approval for a real application.

Copy the whole advisor directory into your project's `.agents/skills/` and ask:

> $rubylemma-spec-advisor Read leave-evidence/review.json and report.json.
> Compare the differences with our local requirements, including minimum.json
> if present. Cite the applicable version and rule. Recommend a result for
> one disputed case and explain what would change for the requester.
> Keep the proposal unapproved.

For the neutral fixture, rule 4 allows an eligible manager to approve
exactly six days when ten were allocated and four used. A strict comparison
would leave the last day unusable. Retain the inclusive boundary unless the
applicable business policy explicitly requires a reserve. Check tenant and
self-approval restrictions separately. This example does not establish
which rule applies to another organization.

If a suite fails or is incomplete, the command reruns the property test
on the original bytes without the tracing wrapper. Inspect `pbt_rerun`
in `report.json` for its separate exit code and file hashes. A successful
rerun cannot clear the original failure. When available, `pbt.json` records
the seed, original inputs, reduced inputs and shrinking stop reasons.
A confirmed failure bound to the supplied file also produces `leave_spec.rb`.
The original property report retains the local shrink results.

For a confirmed postcondition failure, the runner also searches the finite
[RF36 contract](test/fixtures/rf36/pbt_contract.json) in argument declaration
order, with enum values in listed order and integers ascending. It saves
`minimum.json` only if the first violation of the same postcondition also
reproduces in a fresh process. The file records the input, result, digests
and counts of visited, tested and discarded inputs. For example, replacing
`requested <= total - used` with a strict comparison fails at total 1,
used 0 and requested 1. Minimality is relative to this ordering and assumes
a deterministic, stateless target. An interrupted search or failed replay
leaves the original regression intact and records an error in `pbt_rerun`.

For each saved minimum, the runner sends just the arguments to Quint and
Lean. See `pbt_rerun.minimum_models` in `report.json`. Each model reports
`agree` or `disagree` relative to the Ruby result, `execution_error` for
a nonzero process exit, or `incomplete` for missing tools, timeouts or
missing observations. A failed model does not suppress the other result.

When both models return the same allow or deny decision, `replay-leave`
also sends the minimum's arguments alone to a fresh RSpec process.
Inspect `pbt_rerun.minimum_rspec` and `minimum-rspec.log` for the example
count, failed index, observed Ruby decision and file digests. A mismatch
can reproduce the original policy error. If the models disagree, a decision
is missing or the minimum changed, this comparison remains incomplete.
These diagnostics never turn a failed replay into a pass.

The report links the minimum, generated sources, logs and Quint trace by
SHA-256. To replay the model inputs from the evidence directory, use
`quint run minimum.qnt --backend=typescript --seed=36 --max-samples=1 --max-steps=1 --out-itf 'recheck-{seq}.itf.json'`
and `lean --run Minimum.lean`. This comparison does not change the failing
suite status or grant approval.

The command does not save a copy of your implementation. To replay a
confirmed failure, put the exact implementation next to the generated
spec in the new evidence directory. Inspect the generated Ruby first.

```sh
cp ./my_policy.rb ./leave-evidence/neutral_policy.rb
ruby ./leave-evidence/leave_spec.rb
```

The original counterexample should fail with exit 1. After replacing the
copy with a repaired implementation, ordinary replay refuses target drift
(exit 2). Use `ruby ./leave-evidence/leave_spec.rb --verify-fix` to test the
repair explicitly. This checks the saved cases only. Rerun the full command
in a fresh directory to check all methods again.

### Plan verification and turn a Ruby failure into a regression

Run `rubylemma plan registry.json` from the project root. A registry lists
properties, their risks and any method claims. For example, this input
deliberately claims a pass without evidence.

```json
{"properties":[{"id":"auth","description":"check access","risks":{"authorization":"high"},"methods":{"normal_test":"passed"}}]}
```

The JSON plan marks that claim `unverified` and exits 1 for strict gaps.
Planning runs no application tests. To exercise the four methods locally,
[run the packaged Rails sample](#check-retries-in-the-rails-sample).

For a worked example, copy [the contract](test/fixtures/pbt/leave_balance_contract.json)
and [the Ruby target](test/fixtures/pbt/leave_balance.rb) into a scratch
directory. Use Git and Ruby 3.4+. Contract expressions and target code
execute as Ruby when you run a generated file. Review both first. Target
paths resolve relative to the generated file. Generation refuses to overwrite
existing files.

```sh
rubylemma generate-pbt leave_balance_contract.json check.rb
ruby check.rb > baseline.json
```

In the scratch copy change `requested > total - used` to `requested > total`.
Run the next commands individually. The property test and regression replay
should both exit 1. Inspect the failure report for the seed, arguments and
shrinking stop reason. A local minimum need not be globally minimal.

```sh
ruby check.rb > failure.json
rubylemma generate-regression leave_balance_contract.json failure.json balance_spec.rb
ruby balance_spec.rb
```

The generated file also runs under RSpec. Restore the original target.
Ordinary replay now rejects target drift. Use `ruby balance_spec.rb --verify-fix`
to check the repaired implementation against the recorded postconditions.
A generated regression does not certify the report's origin or establish a
Lean proof. The generator revision may be unknown outside a Git checkout.

### Replay saved SQLite counterexamples locally (#37 RF37.W3)

From the repository root, run the following command with the Rails example
dependencies installed. Choose a private report path outside the checkout.

```sh
ruby tools/counterexample_regression.rb verify --execute --timeout 120 --output ../rf37-report.json
```

Without `--execute`, the command validates the catalog only. Execution
checks the four shrinking tests and six verification tests, then replays
tenant isolation, double approval and a check/use race in SQLite. Each
record needs one passing RSpec example for the buggy behavior and one for
the repair. The checker rejects conflicting Minitest summaries, duplicate
JSON keys in observations and missing or misattributed examples. A verified
report covers these saved scenarios only. It grants no Lean proof or issue
closure.

### Start a ready local Apalache server for Quint (#33, #37)

On Windows, install the locked Quint package once with `npm.cmd ci` in
`tools/quint`. Apalache 0.62.4 must already be installed under
`%USERPROFILE%\.quint`. For TLC and Apalache verification, the opt-in wrapper
starts its own server, waits for gRPC reflection to answer, then runs Quint
with that endpoint and relays the genuine server log and Quint result. This
avoids Quint's five-second reflection deadline racing local server startup. A
supplied occupied endpoint is rejected without touching its listener. Other
commands pass through to Quint unchanged.

```powershell
tools/quint-readiness.cmd verify test/fixtures/quint/exploration_small.qnt --backend=apalache --max-steps=2
$env:QUINT_READINESS_INTEGRATION = '1'
ruby test/quint_readiness_wrapper_test.rb
```

Without the integration opt-in, the wrapper tests include a real TLC run of
the small finite model and check its reported reachable-state count:

```powershell
ruby test/quint_readiness_wrapper_test.rb
```

For Apalache, the log includes bounded checker output (for example, state
levels checked through `--max-steps`). The production bounded-output parser
reads those lines and reports the observed count. This is a bounded
exploration result, not a count of every reachable state and not an exhaustive
model-checking claim. The integration tests check the real server startup
banner, bounded checker log and parsed count, Quint result,
reachable-counterexample failure, and server cleanup. They are opt-in because
starting Apalache takes about a minute or more on a local checkout.

### Compare SQLite bindings locally (#197 W197.4)

Run `ruby tools/ml50_sqlite_pilot.rb` with the Ruby sqlite3 gem and Python
3.11+ (`PYTHON_BIN`). Run `ruby test/ml50_sqlite_pilot_test.rb --seed 197`
for the regression checks. The [fixed plan](test/fixtures/ml50/benchmark/sqlite-plan.json)
tests the absolute value of two adjacent signed 64-bit integers. One yields
9223372036854775807. The minimum integer must produce SQLite error 1.

The four observations are separate from the #108 benchmark. A missing
runtime leaves its two observations unknown and the command exits nonzero.
A successful exit covers the four answers only. Different source IDs or
compile options establish distinct builds. Matching metadata leaves engine
identity unknown because the recorded extension hashes identify bindings.
This development pilot carries no independent holdout or proof reuse credit.

For a separate W197.4 comparison on 64-bit Windows, use a trusted SQLite
DLL with the C API exported. In PowerShell, with Python 3.11+ on PATH:

```powershell
$env:PYTHON_BIN = (Get-Command python.exe).Source
$env:ML50_SQLITE_LIBRARY = Join-Path (Split-Path $env:PYTHON_BIN) 'DLLs/sqlite3.dll'
$env:ML50_SQLITE_SHARED_REPORT = Join-Path $env:TEMP ("sqlite-" + [guid]::NewGuid() + ".json")
ruby tools/ml50_sqlite_shared_test.rb --seed 197
```

Ruby Fiddle and Python ctypes run in separate processes. Each resolves the
loaded module handle to its file, checks file identity, calls
`sqlite3_initialize` explicitly and binds both signed 64-bit inputs.
The runner checks each file digest against the selected DLL and compares
results to the fixed plan. The optional report needs a fresh private path.
Run once per build. A missing DLL must fail without fallback. A failed
consumer leaves its two answers unknown and fails the run. This tests
direct API calls only. It does not establish which engine the ordinary
bindings use, or count as an unseen W197.5 evaluation.

For the [W197.5 development comparison](ml50/adr-197-sqlite.md), run
`& $env:PYTHON_BIN -I tools/ml50_sqlite_compare.py $env:ML50_SQLITE_LIBRARY`
in the same PowerShell session. Run `ruby test/ml50_sqlite_comparison_test.rb --seed 197`
for the accounting tests. The comparison prints private JSON containing local
paths. A missing observation, mismatch or missing memory metric gives exit 1.

### Read the local adoption assessment (#95 RF.95.C1)

The [local results and replay commands](rails_formal/evidence/rf95_c1_local_scope.json)
track the four Rails criteria from #50 separately from the six adoption
criteria in #95. Each priority language has its own payment test. The Rails
HTTP replay is a separate observation of the same 3,008 inputs. Count those
inputs once per consumer. Go and TypeScript have their own portability checks.

Use the recorded revision and Ruby version for each command. The payment
setup follows below. For the workflow suite use a filesystem that permits
symlinks. The 50-question offline study uses a pinned neutral source digest
and a rendered specification digest. Its 30 answers and 20 abstentions are
synthetic results. Human timing, external adoption and full ML50/USAP
completion remain unverified.

### Check Ruby and Python mixed operands (#95 C3)

Build with `lake build --wfail ML50.Proofs`, then run
`ruby test/ml50_mixed_operands_test.rb --seed 95` under Ruby 4.
Set `ML50_DOGFOOD_PYTHON` to Python 3.12 if it is not `python3`.
The test runs all ordered pairs of null, false, true, -1, 0 and 1 through
ten operators in both runtimes. Python uses integer floor division.
Each of the 720 observations is checked against the Ruby IR interpreter
and a generated Lean equality proved by reduction. The test checks native
exception classes before mapping them to the coarser ML50 errors.
For example, Ruby raises NoMethodError for `nil + 1` and TypeError for
`1 + nil`. Both map to `typeError`. This finite check excludes custom
operator implementations and does not prove exception-class preservation.

### Check signed division and remainder (#95 C3)

Run `lake build --wfail ML50.Proofs` and then
`ruby test/ml50_signed_division_test.rb --seed 95` from the repository root.
Use Ruby 4, Python 3.12 (`ML50_DOGFOOD_PYTHON`), Rust (`RUSTC`), Java 21 and
the pinned Kotlin 2.2.21 jars (`ML50_KOTLIN`). The test compares 46 signed
division and remainder outcomes with explicit expectations, the Ruby IR
interpreter and Lean. It covers negative divisors, zero and signed minima.
Rust panics on `i64::MIN % -1` even with overflow checks disabled. Kotlin
returns zero for `Int.MIN_VALUE % -1`. The C and C++ checks cover only the
model's undefined-behavior classification. These probes do not expand
the payment API domain or prove compiler correctness.

### Replay the payment policy through Rails (#95 W95.3)

Run `ruby test/ml50_rails_payment_test.rb --seed 95` with Action Pack 8,
Active Record 8, sqlite3, Rack, Prism, Python 3 (`PYTHON_BIN`) and the checkout's Lean toolchain.
This test uses an in-process Rails route and API controller. It posts
all 3,008 role/amount pairs as JSON and compares the responses with both
the Python oracle and the executable Lean model in
`formal/ML50/DogfoodPolicy.lean`. Seven invalid requests must return exact
integer HTTP 422 statuses, including `UINT32_MAX`.

The runner records actual method calls with TracePoint and resolves their
source spans with Prism. Changing the existing neutral Rails fee service in
a temporary copy yields a witness at role 2, amount 375. The fee rises from
40 to 42 and net from 415 to 417. The model theorem
`ML50.DogfoodPolicy.correct` covers the Lean decision function. The Rails
comparison is finite. The fixture treats a quote as a pure calculation.

Run `lake env lean --run formal/ML50/DogfoodPolicy.lean --abi` to print
the model's ABI observations. In `ML50.DogfoodPolicy`, `shared_fee`
proves agreement for amounts 0 through 750 and the output bound of 78.
`null_output` and `range_preserves` cover a missing output slot and
preservation of an initialized slot above the limit. `incompatible_751`
separates status 1 from the full decision for every role. `fallback_correct`
proves that the successful value or high-range arithmetic fallback
recovers the policy fee. `word_refines` proves the executable UInt32
calculation agrees with the natural-number model for every UInt32
input and optional output slot. It does not prove pointer safety,
foreign function conversions or compilation correctness.
Run `ruby test/ml50_shared_fee_runtime_test.rb -n /lean_abi/` to compare
754 rows against separately built C and Rust libraries and exercise
the changed threshold in both Rust and Lean.

The Rails fixture seeds the #98 SQLite schema with duplicate join keys and a NULL, then
checks ordered rows and aggregates through the Active Record connection
and a separate read-only connection. A SQL trace and change count on the
writer catch even a rolled-back update. At (2, 375), both a committed
update and a rolled-back update leave the response unchanged. Only the
commit changes the observed SUM from 2 to 4. The trace covers this connection
during the requests. It cannot rule out effects on other connections,
external services or unrelated applications.

### Produce a shareable local payment summary (#95 W95.4)

The local request portfolio, oracle revision checks and payment packet
runner ignore inherited Git repository and index overrides. Run them in
the intended checkout. A commit ID alone does not attest to a clean tree.

Use the same checkout and language prerequisites as the packet runner
below. Keep the output directory private and separate from the checkout.
Use a trusted checkout and run one task at a time per output stream.

```sh
ruby tools/ml50_payment_summary.rb W95.2.ruby "$PRIVATE_DIR"
```

Replace `ruby` in the task ID with `rust`, `python` or `kotlin` to
exercise another consumer. Each invocation runs the packet twice through
the existing independent recheck. It compares the second run's complete
decision rows with a fresh Python oracle. Only the JSON on stdout is
intended for sharing. Keep both run directories, logs and artifacts private.

The denominator is the Cartesian product of roles 0 through 3 and amounts
0 through 751. Each pair counts once, regardless of replay.
The `fee_boundary` section separates 3,004 inputs in the shared amount
range (0 through 750) from the four payment-only inputs at 751.
`at_750` and `at_751` list the replayed rows in role order. Each row
contains role, amount, allowed flag, approved flag, fee and net.
For role 2 the payment contract returns fee 78 at both amounts, while
approval changes from 1 to 0 and net changes from 828 to 0.
`w191_expected_at_751` describes the native contract's range error.
`w191_execution` remains `not_run` because this summary runs only W95.2.

For a direct W95.7 comparison, run
`ruby test/ml50_payment_boundary_test.rb --seed 95 --verbose` with the
four W95.2 consumer environments, GCC (`CC`) and Python with ctypes
(`ML50_DOGFOOD_PYTHON`). Each language test runs its W95.2 packet, checks
the ordered rows against the Python payment oracle, then builds the
W191.1 C fixture once per consumer. Install the Fiddle gem in the Ruby
test environment. Python ctypes and Ruby Fiddle each call the same binary
for all 3,008 inputs and a null output pointer. The test compares the
binary digests, ordered amounts, status codes and output values.
The 3,004 shared inputs must agree on the fee. At 751 each role must
retain the payment fee of 78 while the native call returns a range error
and leaves its output untouched. Two separate C builds change the fee
at 375 and the range check at 751 to test detection through both callers.
These are test harness calls. They do not establish that the consumer
packages link the library or that behavior agrees outside the finite domain.
The Rails requests include seven invalid role, amount and type cases; all
must return integer HTTP 422 statuses before any native call.

For the standalone W191.1 API check, set `PYTHON_BIN` to Python 3 and run
`ruby test/ml50_native_fee_test.rb --seed 191`. It probes NULL output with
amounts 0, 751 and `UINT32_MAX`, and rejects a native mutant that checks the
range before the NULL pointer.

To retain a private W95.7 record for G101 and G102, run from a clean checkout
with the same prerequisites. Use a new directory outside the checkout for
each consumer and each retry.

```sh
ruby tools/ml50_payment_boundary_evidence.rb ruby ../private-ruby-boundary
```

Repeat with `rust`, `python` or `kotlin` and a different destination.
For #95 G101, run all four consumers from one clean checkout with
`ruby tools/ml50_payment_boundary_evidence.rb --all ../private-payment-matrix`.
The parent must exist and the destination must be new. This runs each
consumer in turn, retains separate private records and prints a JSON
comparison with the W95.7 and W191.1 labels for each language. Exit 0
requires 12,032 inputs in total, including all 16 range errors at 751.
An incomplete run exits 1 without a combined result. The native observers
are ctypes and Fiddle for every consumer.

Run `ruby -w test/ml50_payment_contract_test.rb` from a clean checkout for
an independent G101 check. It starts a fresh four-language run in temporary
storage, recomputes each payment decision and checks every call from both
observers for the original library and the 375 and 751 mutations. It reports
the first differing role and amount. Use the separate `--all` command above
to retain private artifacts. Neither command grants approval.
Keep the whole directory private. It contains local paths, compiler logs,
the W95.2 packet and its test log, the Python oracle rows, native binaries
and calls, and the two mutated sources and their differing inputs.
In each `native.json`, compare `observations` (ctypes) with
`fiddle.observations` (Ruby). The latter includes the same final null
pointer probe. The collector checks both observers' library digests against
the saved binary and its recorded hash without loading it again.
The top-level `native` label in `evidence.json` describes
the ctypes path. Inspect `comparison` for the selected W95.2 consumer,
W95.7 payment contract and W191.1 native contract. The collector rechecks
3,004 shared fees and four range errors against both observers. It also
recomputes authorization, approval, fee and net amount for all 3,008
payment rows independently of the saved Python oracle. At 751
the payment policy computes a fee of 78 but denies the transaction.
The C API returns status 1 and leaves the output unchanged. An incomplete
run has a null comparison. This does not test a language-specific C binding.
`evidence.json` records the revision, initial dirty flag, command, exit,
file hashes, remaining gaps and next task. Exit 0 means the selected tests
ran and their workspace digests matched at collection. Exit 1 records an
incomplete comparison. Exit 2 indicates a setup or recording error.
Inspect `test.log` and the available per-build diagnostics before retrying.

The `--all` collector also records a separate Ruby/Rails G101 comparison
through `test/fixtures/ml50/dogfood/rails_payment.rb`. It runs the Rails
service's native quote path for the same 3,008 role/amount pairs and keeps
that bounded result under `ruby_rails_binding`; the four-language matrix
still reports 12,032 inputs. The record binds both the requested library and
the module path resolved by the running process to the saved binary digest.
Its negative checks load a fee-mutated library, reject a library with a
renamed ABI symbol, reject a binary that contains the ABI spelling only as
data from both Python ctypes and Ruby Fiddle, and show that the default Rails
quote path merely observes the native call without using its result. The four
rows at 751 retain payment fee 78 and denial while W191.1 reports its range
error. This adds finite
Ruby/Rails binding evidence only; it does not promote the criterion or grant
approval. Its G102 receipt binds the W191.1 C source to the saved native
observation, hashes the negative-case record, and lists the remaining scope
and next work ID.

For W95.5, use the relative `packet_records` entry to locate the original
`run.json` and independently pin its digest before replay. The local
manifest does not authenticate itself. Each language has its own payment
packet. The shared C observations provide no Rust or Kotlin native-binding
evidence and cannot authorize closure.

`random_calls`
counts the separate Ruby batch including duplicates and is null when
unmeasured. `mutation_inputs` lists the role and amount that expose each
deliberate change. Elapsed milliseconds include local replay. Setup time
and intervention counts are unmeasured. CI and production are not run.

Exit 0 records a tested finite domain. `ML50.DogfoodPolicy.correct`
covers the Lean decision model. Equivalence of arbitrary runtime code
remains unknown. The summary neither authenticates a submitted run nor
authorizes closure. Exit 1 reports an incomplete local comparison and
exit 2 reports invalid arguments. Neither publishes a partial pass count.
Run `ruby test/ml50_payment_summary_test.rb --seed 95` with all four setups.

### Resume a local payment comparison (#95 W95.5)

Use the language setup below for the consumer you want to run. From the
checkout, list the four local W95.2 tasks and select one by ID. Supply an
existing private output directory outside the checkout.

```sh
ruby tools/ml50_payment_packets.rb --list
ruby tools/ml50_payment_packets.rb W95.2.ruby "$PRIVATE_DIR"
```

The other IDs are `W95.2.rust`, `W95.2.python` and `W95.2.kotlin`.

To replay all four locally, run the following from the checkout after
the language setup below. Use Ruby 4.0.10 for the frozen Ruby consumer.
Set `ML50_DOGFOOD_PYTHON` to the absolute Python executable in the build
environment with flit_core 3.12.0. Set `ML50_KOTLIN` to the directory of
pinned JARs and `ML50_GRADLE` to the Gradle launcher. If using a separate
offline Gradle cache, set `GRADLE_USER_HOME` to its home directory.

```sh
ruby -v
ruby -r./lib/ml50/kotlin_runtime -e 'puts ML50::KotlinRuntime.jars.size'
ruby test/ml50_payment_recheck_test.rb --seed 95 -v
```

For Ruby alone, run
`ruby test/ml50_payment_recheck_test.rb --seed 95 -n test_ruby_replay`.
Replace `ruby` in the test name with `rust`, `python` or `kotlin` as needed.
If `local_replay_failed` occurs, run the affected packet directly as
above and inspect its private `run.log`. The test uses temporary directories
that are removed when each example finishes.

Each invocation creates a new directory. Repeat the same command after
fixing a missing dependency. No previous report or other language is
required. The Ruby task runs the frozen lock, full-domain comparison,
non-integer rejection and threshold mutations. It needs the local
`lean_ruby` executable. Each other task runs its payment test, including
the changed policy. Rust also checks a stale dependency lock.

The runner requires a single successful Minitest receipt matching the
packet's filter, seed and test count. A conflicting summary leaves the
packet marked `failed` even if the child process exits 0. Inspect `run.log`
for the original output.

Inspect `run.json` for the command, selected tests, checkout revision,
file hashes, paths to the combined log and language report, and its
`next_work_id`: a successful W95.2 packet advances to `W95.3`; a failed
packet points back to its own `W95.2.<language>` ID for retry. The packet hash
continues to bind the static command plan, independent of this per-run field.
The rechecker rejects a
missing or different next-work ID and rejects a receipt whose packet ID names
another language. Exit 0
means the selected tests ran without skips and wrote a nonempty file.
Exit 1 indicates a failed run. Exit 2 indicates invalid arguments.
The records are unsigned and may contain local paths. They cannot authorize
closure or establish that a submitted report is authentic. To exercise
failure and retry for each language, run
`ruby test/ml50_payment_packets_test.rb --seed 95` with all four setups.

### Recheck a payment packet locally (#95 W95.5)

Use a trusted checkout at the original revision and the same local
toolchain and paths. Keep the SHA-256 of the original `run.json` in a
separate trusted record when collecting the packet. A digest supplied
alongside an untrusted submission cannot establish its origin. Keep
the supplied folder and an existing private output directory outside
the checkout. Use the same task ID you intended to verify.

```sh
ruby tools/ml50_payment_recheck.rb W95.2.ruby "$RUN_DIR" "$TRUSTED_SHA256" "$PRIVATE_DIR"
```

The checker opens only `run.json`, `run.log` and the selected language's
JSON file in the supplied folder. It checks their digests, runs the local
packet from scratch, and compares test counts, source hashes, observations
and mutations. The fixed non-verbose Minitest log must contain one complete
successful run. The filter, seed, progress dots and counts must match the
local replay. Only timing measurements and CRLF versus LF may differ.
A second summary, even after a successful one, is rejected. The checker
never executes the submitted commands. For every language,
the checker requires all 3,008 role and amount pairs in order, with six
integers per row. For Ruby it also reconstructs the 4,096 calls from seed
125, checks each result against the corresponding exhaustive row, and
compares the Lean counterexamples. For the other languages it compares
command arguments with temporary directories normalized,
exit codes, input hashes and the oracle, model and batch output hashes.

Exit 0 means the observations were reproduced. Exit 1 rejects the submission
or indicates that replay failed. On rejection, read the JSON on stderr.
For example, `record_digest_mismatch` means the trusted pin differs from
the supplied record. `task_mismatch` means the record names another task.
`local_replay_failed` means the local test command failed. Inspect the new
run directory before retrying. Unknown fields in tool execution entries
are rejected. The diagnostic omits submitted paths, values and commands.

For a `decision_mismatch`, `input` is the smallest role/amount pair in
the fresh run whose row differs at the same position in the submission.
This can also indicate reordered rows. Ruby considers both batches when
selecting the smallest differing input. A different submitted row count
yields `domain_size_mismatch`. An incomplete or inconsistent local batch
yields `invalid_replay_domain`, even if the submission has the same defect.

Check `build` separately. Rebuilding can
change archive bytes and Cargo working paths. Original artifact hashes are
bound by the trusted pin. A `different_build_bytes_or_paths` result gives
no binary identity guarantee. Build diagnostics and timing can vary.
The checker cannot authenticate who ran the original tools or authorize
closure. Treat reports and logs as private. Run the integration tests with
`ruby test/ml50_payment_recheck_test.rb --seed 95`.

The bounded Ruby/Rails W191.1 binding has its own #95 W95.5 route. Collect it
without running the four-language matrix, pin `evidence.json` in a separate
trusted record, and replay it in the same trusted checkout:

```sh
ruby tools/ml50_payment_boundary_evidence.rb ruby-rails "$RUBY_RAILS_RUN_DIR"
ruby tools/ml50_payment_recheck.rb W95.7.ruby_rails "$RUBY_RAILS_RUN_DIR" "$TRUSTED_SHA256" "$PRIVATE_DIR"
```

The rechecker validates the saved artifact inventory and the complete payment
and native observations, then runs the Ruby/Rails binding again. A result of
`observations_reproduced` does not authenticate the original run or authorize
closure. The collector requires a clean checkout both before and after its
run to record `observed`; the recheck also requires the same revision and
input digests. Changed receipts and incomplete evidence are rejected.
`different_build_bytes_or_paths` keeps native build variation visible.

### Compare payment decisions across five runtimes (#95 W95.2)

Run from a checkout with Ruby, Python 3, Lean, rustc (2021 edition), Cargo 1.83+,
JDK 21, Go 1.22, Node.js and TypeScript 5.9. Set `ML50_KOTLIN` to the
directory containing the JARs listed in `adapters/ml50/kotlin/packages.sha256`
(default `.lake/kotlin137`). Override `rustc`, `python3`, `go` or `node` with
`RUSTC`, `ML50_DOGFOOD_PYTHON`, `ML50_GO` or `ML50_NODE`. If `tsc` is
outside PATH, set `ML50_TSC_JS` to the absolute path of TypeScript's
`lib/tsc.js`. Use absolute paths for tool overrides.

For the Python lane, select a Python 3.9+ build environment with venv,
pip 22.3+ and flit_core 3.12.0. For example, on POSIX:

    python3 -m venv /tmp/ml50-build
    export ML50_DOGFOOD_PYTHON=/tmp/ml50-build/bin/python
    "$ML50_DOGFOOD_PYTHON" -m pip install 'pip>=22.3' flit_core==3.12.0
    ruby test/ml50_policy_consumers_test.rb --seed 95

On Windows, set `ML50_DOGFOOD_PYTHON` to the build environment's
`Scripts/python.exe`. After setup, pip builds each wheel offline and
installs it into a fresh virtual environment. The consumer runs with
`-I` to exclude the source directory and user site. The test checks that
the policy is absent before installation and compares installed bytes
with the corresponding original or mutated source.

The Rust consumer builds its local policy dependency with
`cargo build --offline --locked` in fresh target directories. Set `CARGO` to
override the executable. The suite compares both builds (original and
mutated) against direct rustc builds and checks that a dependency version
change fails with the original lockfile intact.

For Kotlin, install Gradle (tested with 8.14.3) and JDK 21. Set
`ML50_GRADLE` to the absolute Gradle launcher path if it is outside PATH.
The suite passes the hash-checked compiler JAR paths to separate offline
Gradle projects for the original and changed policies. Each runs
`installDist`. The test copies the distribution to an isolated directory,
checks the standard library digest and compares both the generated
launcher and the installed JARs with a direct Kotlin compiler run.
No Gradle plugin download is required.

Run just the portability consumers with `-n '/python|go_|typescript/'`.
Lane A includes Rust, Kotlin and Python. Lane B includes Python, Go and
TypeScript. Both lanes also require the frozen Ruby run below. The older
`test/ml50_policy_test.rb` uses a different contract and remains separate.

Each test runs an isolated consumer outside the checkout and compares
all 3,008 rows with the independent Python oracle and executable Lean
model. The Python consumer uses its own policy module. Each line contains
a role (0 through 3) and amount (0 through 751) as canonical decimal
integers separated by one space. An empty batch or invalid row exits 2
before emitting results. Each output row contains role, amount, allowed,
approved, fee and net. At role 2 and amount 751 the policy returns
`[2,751,0,0,78,0]`. The separate #191 ABI rejects 751.

The tests replay reordered and repeated inputs, then change the approval
threshold in a temporary source copy. Only role 1 at amount 250 should
change, with net dropping from 280 to 0. Set `ML50_POLICY_REPORT_DIR`
to an existing empty private directory for one JSON file per language.
Each report includes local command paths, input and artifact hashes,
observations and the mutation difference. For Python the artifacts are
the two installable wheels. These unsigned records
cover the finite policy domain. Compiler correctness, native ABI behavior
and application approval remain outside this comparison.

### Check local language profiles (#88, #90, #123, #125)

Run `ruby test/ml50_conformance_test.rb --seed 88` with the native tools
on PATH. For a separate checkout, point `ML50_KOTLIN` and `SCALA_JARS`
at the directories containing the locked JARs in
`adapters/ml50/{kotlin,scala}/packages.sha256`. Use `LUA_BIN` for Lua 5.4.8,
`PERL_BIN` for Perl and `PYTHON_BIN` for Python. Put Go and TypeScript's
`tsc` on PATH for `ruby test/ml50_contract_ledger_test.rb --seed 90`.
The ledger replay needs a clean checkout and the pinned Lean toolchain.

Run `ruby test/ml50_profile_evidence_test.rb --seed 90` to check saved
reports. To collect fresh observations, run `ruby tools/ml50_go.rb` and
`ruby tools/ml50_ruby.rb` separately from the repository root and save
stdout privately. Use a full Go 1.22.12 SDK with 386 and amd64 support.
Build the Ruby tools described below first. The two reports from
`db0cd16e` cover 1,024 Go inputs and 1,096 Ruby inputs. Each includes
eight mutations. In the Ruby log, `$REPO` and `$RUBY` replace the checkout
root and Ruby executable before computing the published log digests.
The tests also reject two historical logs edited after hashing.
All ten criteria remain unverified for release.

### Run the frozen Ruby consumer (#95 W95.2)

Use Ruby 4.0.10, Bundler 4.1.0 and Python 3. Set `PYTHON_BIN` and
`ML50_DOGFOOD_PYTHON` to your Python executable. The full suite also
requires the two imported Lean modules as well as the executables.
From the repository root, build the targets before running the suite.
If you already have a matching RubyCore build, set `RUBYCORE_BIN` to its
absolute executable path and omit the vendor build below.

```sh
lake build lean_ruby ML50.RubyLeave ML50.DogfoodPolicy
(cd vendor/ruby-lean/ruby-lean && lake build rubycore)
export PATH="$PWD/.lake/build/bin:$PATH"
(cd test/fixtures/ml50/dogfood/ruby && BUNDLE_FROZEN=true bundle _4.1.0_ install)
ruby test/ml50_ruby_dogfood_consumer_test.rb --seed 95
```

The test runs Bundler in frozen mode on temporary copies of the
consumer. It compares 3,008 Ruby and Lean decisions with the Python
oracle. A separate negative control adds an existing transitive gem as
a direct dependency without updating the lock. Bundler must reject it
before the policy prints any rows. The original lock and the temporary
copy must remain unchanged. This run does not renew earlier W125.4
evidence recorded against a different lockfile digest.

For [#125 W125.4](rails_formal/evidence/w125_4_frozen_consumer.json), set `ML50_RUBY_MUTANT_REPORT` to a **new private file**
before running the suite. The threshold test writes its own observations
only. A report can exist even if another test fails. Use a fresh path
on each run and check the suite exit code separately.

The test generates 4,096 calls with replacement using seed 125. It checks
that order and repetition preserve each Python oracle result. It also
runs every pair in roles 0–3 and amounts 0–751 against each mutated Ruby
file, checks every output field and replays the smallest differing pair
in a fresh process. Minimum means role first, then amount. The report
includes both input columns in each generated row, source hashes and
the two isolated results. The test also recompiles both Ruby modules
after each mutation and compares all 3,008 generated Lean decisions with
the mutated Ruby run. In `RubyDogfood.SourceBinding`, the theorems
`authorization_counterexample` and `accounting_counterexample` prove
disagreement with the common model at (1, 251) and (0, 375), respectively.
Exhaustive comparison establishes minimality within the finite domain.
These checks do not prove the Ruby compiler correct.
Run `ruby test/neutral_rails_real_integration_test.rb --seed 125` separately
with the demo Rails dependencies for tenant and SQLite observations.

### Replay Ruby generated from the imported policy (#125 W125.5)

With the frozen consumer prerequisites above, run
`ruby test/ml50_ruby_dogfood_consumer_test.rb --seed 125 -n /authorization_source_lowers/`.
Set `ML50_REVERSE_REPORT` to a new private path to keep the input digest,
compiler and artifact hashes, generated Ruby results and guard observations.

The test compiles the imported authorization and accounting definitions
to Lean modules and converts both back to Ruby. It executes the generated
code on the 3,008 common inputs and 269 additional probes, including
negative and large integers. It compares these results with the original
Ruby, Lean and Python. A second accounting module emitted with
`--no-guards` demonstrates Ruby truthiness outside the RBS contract.
For example, passing 0 as the approval flag returns 12 for amount 10 and
fee 2 without guards. The guarded entry point raises `ArgumentError`.
A Date passed as an integer is rejected.

Run the separate date test with
`ruby test/ml50_ruby_dogfood_consumer_test.rb --seed 125 -n /generated_calendar/`.
Set `ML50_CALENDAR_REPORT` to a new private file for source and output
hashes, Lean dependency reports, observations and both sign mutations.
The test compares integer day shifts and retreats with Ruby Date 3.5.1
on 60 cases including the 1582 calendar change, leap years and a DateTime
with a UTC offset. Each generated method is corrupted separately and
the original is replayed after restoration.

The generated entry points accept a `RubyDateValue` containing the numerator
and denominator of `date.ajd` (astronomical Julian day). The Lean theorems
`Calendar.shift_days` and `Calendar.retreat_days` specify both fields.
`Calendar.retreat_shift` and `Calendar.shift_retreat` prove cancellation.
The comparison covers the instant only. It cannot establish preservation
of the original UTC offset, calendar settings or formatting. The integer
field guards alone do not establish a positive denominator.

The Lean theorems `generated_eq_model` and `generated_correct` concern
the imported Lean definitions. The printer, runtime and generated Ruby
are checked on finite observations. Local hashes do not certify provenance.

### Collect local Ruby evidence (#125 W125.5 and #92)

Use a clean checkout with the frozen consumer prerequisites and the
neutral Rails demo dependencies. Set `RAILS_RUBY_BIN` to the absolute
path of the Rails Ruby executable and `ML50_DOGFOOD_PYTHON` to the
absolute path of Python. Run this command with Ruby 4.0.10.

```sh
ruby tools/ml50_ruby_consumer_evidence.rb ../ruby-evidence-001
```

Choose a new private directory outside the checkout. It will contain
local paths, runtime output and fixture inputs. The command runs the
existing #92 Ruby contract, the frozen consumer suite and the Rails
integration test separately. Inspect `manifest.json` for the commit,
commands, exits, tool and file digests. A failed run can leave logs
without a manifest. Use another directory for the next attempt.

The #92 proposition hashes identify the original 36-case profile only.
The policy, date, legacy leave and Rails reports are unsigned observations.
They do not update the approval ledger or certify the other profiles.

### Check the shared fee ABI locally (#95 W95.3 and W95.7)

From the checkout, use Ruby with Fiddle, Python 3, GCC, GNU objdump and rustc.
Set `PYTHON_BIN` to the Python executable if `python3` resolves to a shim.
The tests compile the trusted C and Rust fixtures in temporary directories.
The full shared suite also requires JDK 21 on PATH and the Kotlin 2.2.21
JARs listed in `adapters/ml50/kotlin/packages.sha256`. Set `ML50_KOTLIN`
to their directory (default `.lake/kotlin137`). To run only the non-JVM
cases, pass `--exclude /kotlin/` to the shared suite.

```sh
ruby test/ml50_native_fee_test.rb
ruby test/ml50_shared_fee_runtime_test.rb
```

The shared runtime test also requires the Rails dependencies listed above.
Each of the 3,008 Rails requests calls the same C binary loaded by the Ruby
and Python probes. The controller records native status and output separately
and computes the response with the original Ruby service. Changing the C
threshold in a temporary copy makes the native fee 42 at amount 375 while
the Rails quote still reports 40.
Ruby Fiddle and Python ctypes load one shared binary for the role-independent
fee. They check amounts 0 through 750, range errors at 751 and UINT32_MAX,
and the null pointer error. At 751 the Ruby policy still reports fee 78
and net 0. The native API rejects that input. Renaming the exported function
must break both consumers. This check covers the C fixture only.

The dependency replay links a forwarding library to a separate build of
the same fee implementation. It checks the import table with objdump and
keeps the forwarding library byte-identical. Changing only the dependency
from `< 375` to `<= 375` changes the fee from 40 to 42 at amount 375 alone
in the Ruby, Python and Rails probes. The Rails probe posts all 751
common-domain amounts for role 2 before and after replacement. The Ruby
quote and the SQLite rows stay unchanged. Removing the dependency must
prevent all three loads. Set `ML50_DEPENDENCY_REPORT` to a fresh private
file path to retain both sets of observations, hashes and load failures.
The forwarding library digest alone cannot establish which fee rule ran.

For #198 W198.2, the same test also runs the neutral Rails controller
with `--native-quote`. In this mode the C return value drives the actual
response for amounts 0 through 750. For 751 the controller requires a
range error with an untouched output buffer before calling the Ruby
service. This preserves the separate #95 contract. Run both checks with
`ruby test/ml50_shared_fee_runtime_test.rb --seed 198 --name "/same_front|native_quote/"`.

The `native_quote` section of `ML50_DEPENDENCY_REPORT` records both
3,008-request runs, the static service rule, observed source spans,
binary hashes and differences against the Python oracle. An ABI success
code alone cannot establish the correct fee. The deliberately changed
backend returns 42 at 375, changing the role 2 quote from 415 to 417.
The test expects that discrepancy. It also checks that malformed status
or output combinations prevent a quote. These are local Fiddle calls
in a test fixture. Provider identity, native refinement and transitive
system dependencies remain unverified.

Run `rubylemma quote-impact REPORT.json` to compare the original and
mutated runs. For two separately generated reports use
`rubylemma quote-impact BASE.json HEAD.json`. This compares the original
(`before`) run from each revision, excluding the injected mutations.
The output groups changes by rule and input (role, amount). Response
arrays contain allowed, approved, fee and net. Missing source correlation
or backend observations are reported separately. These unsigned reports
cannot establish provider identity, dispatch or native proof. Exit 1
requests a full recheck even for identical results. Invalid input such
as duplicate quote rows exits 2.

Each side also has a `reference` section for the independent Issue #95
decision table (revision 1, with the Ruby source digest). Check
`base_reference_mismatch` and `head_reference_mismatch` even when the
top-level differences list is empty. Two builds can share a wrong fee
at 375. The comparison covers roles 0–3 and amounts 0–751, including
the Rails fallback at 751. It compares the recorded database snapshots
and ordered SQL lists separately from responses. It cannot establish
complete event capture, native correctness or business approval.
The `observations` section on each side lists native status/output
differences and Ruby method entry order differences. For each role it
also shows 374, 375 and 751 alongside the final fee. At 751 status 1
leaves the sentinel untouched before the Ruby fallback returns 78.
Older reports without method traces are marked as missing evidence.
Only the selected Ruby methods are traced, with no claim about event
order inside C or between concurrent requests.

The `recheck` section measures two evaluations of the #95 relation.
Within one CLI invocation, the incremental pass reuses comparisons for
identical input/response pairs under the same local checker and contract.
A fresh full pass must produce exactly the same counterexamples. Times
cover these calculations only. Neither run executes the application.
The runtime section maps changed recorded dependencies to affected
properties. Unresolved transitive dependencies require rerunning all
runtime properties, including on rollback. No execution evidence is reused.

To replay a runtime upgrade and rollback locally, set
`ML50_ALTERNATE_RUBY` to a second Ruby executable with Rails, SQLite,
Prism and Fiddle installed. Set `ML50_ALTERNATE_GEM_HOME` and
`ML50_ALTERNATE_GEM_PATH` if that interpreter uses a private gem set.
Pin both full `RUBY_REVISION` strings in `ML50_RUBY_REVISIONS` separated
by a comma, set `PYTHON_BIN` to Python 3 and `ML50_DEPENDENCY_REPORT` to
a fresh path, then run
`ruby test/ml50_shared_fee_runtime_test.rb -n /same_front/`.
The `runtime_replay` section records separate upgrade and rollback
processes against the same compiled libraries, including elapsed seconds
for the three replay calls. Without the alternate interpreter this
experiment is omitted. These runs compare installed environments.
Changes to activated gems and SQLite are reported alongside Ruby.
They do not attest to compiler provenance or isolate a VM-only change.

Run `rubylemma quote-impact --runtime-replay REPORT.json` to recompute
the upgrade, rollback and direct baseline-to-restored comparisons from
the three recorded runs. The CLI ignores saved comparison verdicts.
Inspect `issues` for runtime identity, rejection or isolation problems
and each comparison for response, ABI, method, database and dependency
changes. Exit 1 requires fresh runtime checks even if all rows match.
A missing replay section or incomplete quote domain exits 2.

The reference is cross-checked against Python, Rails and Lean by
`ruby test/ml50_rails_payment_test.rb` with `PYTHON_BIN` set to Python 3.

Run `ruby test/ml50_shared_fee_runtime_test.rb --name /751/` to check
the contract difference separately for all four roles. The full test
still runs all 3,008 input pairs.

The C11 fixture checks its function pointer type at compile time against
the consumer ABI. Run `ruby test/ml50_shared_fee_runtime_test.rb -n /abi_drift/`
to test incompatible C and Rust declarations without loading them. The C
cases cover signedness, input and output widths and, on x86-64 GCC, the
alternate Windows/System V calling convention. This check applies to builds
from this source. A symbol name alone cannot establish the ABI of a binary.

For the C build (#191 W191.1), set `PYTHON_BIN` to Python 3 and
`ML50_C_FEE_REPORT` to a new private file, then run
`ruby test/ml50_shared_fee_runtime_test.rb --name /one_binary/`.
This uses GCC (`CC`) and GNU `objdump` (`OBJDUMP`) on Windows or Linux
with readable `/proc/self/maps` on Linux. The report includes local paths,
the compiler target, observed binary architecture, build flags, export,
library hash and results from Ruby, Python and Rails. For each direct
import, it hashes the file resolved in the Ruby process while the library
is open. Several Windows aliases can resolve to one file. An ELF build
may have no direct imports. This records neither transitive dependencies
nor the modules loaded in the Python and Rails subprocesses.

For both C and Rust, `ruby_null_calls` records Ruby Fiddle calls with a
null output pointer for amounts 0 through 751 and UInt32.max. Status 2
must take precedence even outside the fee range. Run
`ruby test/ml50_shared_fee_runtime_test.rb -n /null_output_precedes/`
to check that separately compiled C and Rust mutants returning status 1
for out-of-range null calls are rejected.

For the separate Rust run (#95 W95.3, G102), set `RUSTC` if needed and run
`ruby test/ml50_shared_fee_runtime_test.rb --name /rust/`. Set
`ML50_RUST_FEE_REPORT` to a new private file to retain the source and
binary hashes, oracle, Ruby Fiddle and Python ctypes calls, and Rails
observations. For #191 W191.1 each build records the rustc version, target,
arguments, link command digest, Rust archive hashes, ABI and export.
The Rust fixture checks the exported function against an `unsafe extern "C"
fn(u32, *mut u32) -> i32` pointer at compile time. The `/rust/` tests also
change the calling convention, input width, pointer mutability and result
signedness separately and require a compiler type error for each change.
This checks the declaration at build time. It cannot recover types from an
arbitrary prebuilt binary.
This test requires GNU `objdump` (override with `OBJDUMP`) and either
Windows or Linux with readable `/proc/self/maps`. The private report
includes local paths. It hashes Rust archives listed by
`rustc --print link-args` and records direct import names from `objdump -p`.
While the cdylib is open, the test resolves those names in the Ruby
process and hashes the corresponding files. A module may already have
been loaded by another component. These observations do not establish
which component loaded it, cover transitive dependencies or verify an
approved dependency list.
Both Rust builds run against all 3,008 Rails inputs.
Changing `< 375` to `<= 375` in a temporary Rust source changes the
native fee from 40 to 42 only at 375 for each role. The Ruby quote
stays unchanged. Both builds reject 751 and UINT32_MAX without writing
the output and return status 2 for null in the Fiddle and ctypes probes.
This checks the neutral Rust cdylib on the local host. The Lean policy
theorem does not prove the compiled libraries or their memory safety.

To test Rust dependency replacement, set `PYTHON_BIN` as above and run
`ruby test/ml50_shared_fee_runtime_test.rb --name /replaced_rust/ --seed 95`.
This requires both the GCC and Rust toolchains. Set
`ML50_RUST_DEPENDENCY_REPORT` to a new private file to retain both builds,
the loaded module hashes observed in Ruby, the calls and the differing quotes.
The test compiles the C forwarding library once. It replaces only its
Rust backend, changing the threshold from `< 375` to `<= 375`.
Ruby Fiddle and Python ctypes see the changed fee at 375. Of 3,008 Rails
quotes, exactly four change, one per role. For role 2 the net rises from
415 to 417. At 751 the native call still reports a range error and the
Rails quote still returns fee 78 and net 0. These observations cover the
local fixture and its direct dependency. They do not establish the module
identity inside Python or general safety of library replacement.

Run `ruby test/ml50_shared_fee_runtime_test.rb --name /kotlin/` for the
W95.3 JVM comparison. The test enables JDK 21 preview foreign functions
and native access in its child JVM for these locally built fixtures.
Kotlin loads each C and Rust binary by absolute path. The digest and
754 calls per binary must match Ruby Fiddle and Python ctypes. Rails
uses the same binaries for 3,008 decisions each. Changing either the C
or Rust threshold must affect only amount 375. The Rust mutant runs in
all four consumers. Inspect `rust_mutant` for the shared binary digest
and observations. The separately compiled Rust export rename must fail
in Ruby, Python, Rails and Kotlin. See `failures.rust_export` for observed
diagnostics. A renamed C export, negative input and
uint32 overflow must fail before any rows are printed. Set
`ML50_KOTLIN_FEE_REPORT` to a new private path to retain observations
and failure statuses. Run `rubylemma fee-contracts REPORT.json` on this
file for a read-only comparison. The C and Rust backends have separate
library digests. Under each backend, `policy` shows the 3,008 Ruby,
Python and Rails decisions per runtime. At 751 the fee is 78 and net
is zero. The `abi` section covers Ruby, Python, Kotlin/JVM and Rails
calls to #191. At 751 status 1 leaves the output sentinel unchanged.
Only 0 through 750 are shared. Rails observes the native library
alongside the Ruby calculation in this experiment.

The CLI compares recorded rows with the #95 reference and ABI contract.
Inspect each caller's differences. Missing rows from a whole omitted
stream are marked `not_recorded`. Older reports may lack the Kotlin
digest or Ruby policy rows. Exit 1 requires review of unsigned data.
Exit 2 indicates malformed records, incomplete sequences or conflicting
binary identities.

For an independent local model run, install Lean 4.36.0 and use
`rubylemma fee-contracts --lean REPORT.json`. Set `LEAN_BIN` to a
trusted Lean executable if needed. The Gem runs its own bundled source
in a temporary directory. It never executes the report or loads its
libraries. Inspect `lean.runs` for commands, exit codes, output hashes,
theorem axioms and differences. `model_agrees` concerns the 3,008 policy
and 754 ABI rows compared with the reference. Each recorded stream
then reports `same_rows`, `different_rows` or `unavailable` against that
shared reference. The default is `not_run`. Missing tools or failed
model runs yield `incomplete` while preserving recorded differences.
Exit 1 still requires review. No observation establishes native code
equivalence or business approval.

Kotlin coverage here uses the JDK foreign function API only.
JNI, JVM semantics (#193) and holdout replay (#197) remain separate.

### Prepare an unsigned review for an application

From a RubyLemma checkout with the application dependencies installed, run
the first command only for a trusted app. It executes models and tests.
Keep both JSON files outside the app. The installed Gem can run the second
command on an existing report without loading Rails or running app code.

```sh
ruby tools/recover_app_rules.rb --allow-execution --root /path/to/rails-app > recovery.json
rubylemma review-bundle recovery.json > review.json
```

In the bundled leave example, generated RSpec examples retain separate
runtime IDs and each repeated assertion keeps its call ordinal. For the
request and audit `pluck` projections, the input includes the preceding
POST parameters, response status and an independent SQL snapshot.
Recovery rejects missing or mismatched observations. The Lean lookup
checks cover recorded inputs only. They do not prove general database
semantics or establish a business rule. Run the focused regression with
`ruby test/generated_rspec_observations_test.rb --seed 166`.

Give the [spec advisor](.agents/skills/rubylemma-spec-advisor/SKILL.md)
both files and the relevant local specifications. Ask it to compare candidate
rules using the witness inputs and cite the evidence for its recommendation.
The export preserves unknowns and binds the review to the parsed report.
Exit 0 means export succeeded, 1 means no items, and 2 indicates invalid
input or a read error. Inspect the recovery status separately. Export does
not authenticate the report, grant approval or establish merge safety.
A human signature is still required.


Exit 0 means the static scan completed with analyzed files and no unresolved
in-scope files. Exit 1 indicates incomplete analysis or a failed safety check.
Exit 2 indicates invalid arguments or an invalid target. Review the file
counts, out-of-scope entries and limitations before drawing conclusions.
This command does not prove application behavior.

### Trace a local result to its requirement (#33 and #36)

[Review current issue text against the catalog](rails_formal/assurance/sync_gate.md#review-selected-issues-before-importing) before relying on historical evidence. The read-only report lists changed conditions and work headings separately.
If import stops at a changed issue, use [the full migration review](rails_formal/assurance/sync_gate.md#review-all-scope-migrations)
to compare historical evidence with current conditions and identify contracts that need review.
[Prepare a private migration draft](rails_formal/assurance/sync_gate.md#prepare-a-private-migration-draft)
to inspect the proposed ledger with every result reset to `not_run`.

The [local RF33.W3 and RF36.W3 review for 183163cb](rails_formal/assurance/reviews/rf33_rf36_u2_183163cb.json)
records the HTTP contract run (15 cases), 32 generated retry sequences,
160 differential cases and the two-request concurrency check. It also
records 2,213 leave examples checked by RSpec and 1,883 discarded inputs.
The earlier mutation run stopped before testing a variant because its
temporary checkout lacked `checkout_git.rb`. All seven variants were
detected after restoring that input. Replace `PRIVATE` in each command
with a fresh private output directory. The 34 criteria link to related
runs for review only. The 15 gates remain unverified and no signature or
business approval is implied.

The [RF33.W3 and RF36.W3 review for edde959a](rails_formal/assurance/reviews/rf33_rf36_u2_edde959a.json)
tracks the eight conditions that needed independent contracts at capture.
Under `issues`, each condition links to fresh local `runs` and describes
what remains. Under `gates`, each of the 15 questions from #161 links to
the same runs where relevant. The review is unsigned and leaves closure
disabled. It grants no credit for the unexecuted request contract test.

For the shared-error controls, compare `runs.keys.shared_error` with
`runs.native.common_errors`. The former records the single JSON input
that exposed an error in both request adapters. The latter records four
Rust mutations with five leave witnesses. These are separate samples.
The scope command expects a private snapshot named `live486.json`.
Use a fresh output directory for each replay and preserve the original
capture separately. The hashes identify the recorded bytes, including
local paths in private logs, so a new run can have different hashes.

The [U2 review for 1305691d](rails_formal/assurance/reviews/rf33_rf36_u2_1305691d.json)
connects #33 and #36 to the 15 review questions in #161. Start with a
`gates` entry, follow its `runs` keys, then read the remaining `gap`.
The request and leave samples share this review, but results apply only
to the sample named by each run. Both U2 criteria were absent from the
catalog at capture. No gate is marked complete.

To repeat a run, use the recorded commit and the checkout root. Replace
relative output names with fresh paths outside the checkout. The snapshot
and raw logs remain private. New captures, build paths and timings can
change digests. Compare the input scope, method results and concrete
counterexamples before interpreting any new run.

For a local D08/D09 reproducibility check of the RF36 U2 neutral-policy
controls, run this from a clean checkout with `LEAN_BIN` set to the Lean
executable whose version should be recorded:

```powershell
ruby tools/usap36_u2_evidence.rb --reproduce
```

The command uses the invoking Ruby (`RbConfig.ruby`) and passes the resolved
`LEAN_BIN` to the test process. It invokes the test as
`ruby test/rf36_lean_test.rb --seed 36`, requires exactly 5 runs, 62
assertions, zero failures, errors and skips, and rejects nonblank output after
the single anchored Minitest summary. The report records version output and
SHA-256 digests for both the Ruby and Lean executables. One `git ls-tree`
response supplies the HEAD tree and blob IDs; the command checks the HEAD
commit, tree OID, and byte-level blob IDs for the seven named execution
dependencies before and after the replay. It does not inspect every tracked
file or rule out unrelated untracked files appearing during execution; the
initial and final porcelain status checks catch checkout dirtiness at those
points. Normal Git ownership rules apply. The report is local execution
evidence for this named replay only; it does not promote D08/D09, establish
gate applicability, or create provenance, signatures or approval. The
existing snapshot diagnostic remains available as
`tools/usap36_u2_evidence.rb SNAPSHOT`.

In the source checkout, the [review index for b4c4a293](rails_formal/assurance/reviews/rf33_rf36_b4c4a293.json)
maps 34 criteria to the commands, test names, input hashes and observations
available for that revision. Look up an ID under `criteria`, follow its
`runs` entries and read `limit` before interpreting the result. For instance,
`33.R5` covers typed evidence checks. The request simulation covers 32
sequences of five requests each, with no concurrent requests.

For `36.R5`, the installed gem and the separate Rust run agreed on the
same 2,213 generated calls in order. Those calls contained 2,088 distinct
inputs. The 1,883 discarded candidates received no execution credit.
The two ordered effect lists and eight SQLite controls have their own
scope. The business rule still awaits approval.

The index is an unsigned historical review. A matching criterion hash
only identifies the text. Six criteria lacked a catalog entry and two
had changed text. Use a fresh run for another revision. The private
reports and logs contain local paths and are excluded from this index.

### Replay a trusted Rails application (#198 W-RF01.2)

Start with `inspect-rules` and `inspect-specs`. Review the expected HTTP
and database behavior independently. In a **disposable copy** of a trusted
Rails application, supply `Gemfile`, `Gemfile.lock`, `config/environment.rb`
and `rails_formal_request_probes.json`. Install the locked bundle, including
SQLite and Prism, before running the command. Choose a new output directory
outside the app.

```sh
rubylemma replay-rails --allow-execution ./widget-app ./widget-results
```

See [the tested widget application and probe definitions](test/active_record_rule_replay_test.rb)
in `write_independent_probe_app` and `independent_widget_probes`. In the
probe file, `coverage` maps each controller action to expected scenarios.
The `probes` array supplies labeled requests including verb, path, user,
parameters, expected status and expected database changes. For example,
the member creates one widget with status 201. The manager receives 403
and writes nothing. Adapt both coverage and probes to your application.
Use `expected_body` to require a subset of the top-level fields in a JSON
object. For example, `{"error": null}` requires an explicit `error` field
whose value is null. A missing field or empty response fails this check.
Extra fields are allowed. Omit `expected_body` to skip the body check.
An observed response alone cannot establish an expected result.

The command boots the target in test mode with a temporary SQLite database
and a 300-second timeout. It executes application code, including initializers
and callbacks. Ruby socket guards block common TCP and UDP calls. They do
not isolate native code, external commands, other data stores or filesystem
writes. Use an offline environment without production credentials.
Keep the resulting `report.json` private.

* Exit 0 means the application and nonempty request probes matched within
  the recorded scope. It does not prove all routes, users or inputs correct.
* Exit 1 means incomplete coverage or a mismatch. Inspect
  `application_verification` and `request_replay.authenticated_replay.probes`
  even when the top-level model status is `matched_on_probes`.
* Exit 2 indicates invalid arguments, execution failure, timeout or a change
  to tracked inputs during replay. Use a fresh directory for the next run.

To diagnose a sequence-dependent failure, append `--minimize` after the
output directory. If the first failing probe has a concrete HTTP status
or JSON body mismatch, inspect `request_minimum.json`. Each attempt boots a fresh copy
of the tracked files with temporary SQLite, the original seeds, coverage
requirements and unchanged expectations. The search tries shorter ordered
subsequences first, ending at that probe. Earlier requests must match.
It checks the same authentication, database check outcome, HTTP status and
body difference twice before reporting `shortest_reproduced`. The target's
`body_difference` distinguishes missing fields, incorrect values, empty
responses and non-object JSON. A different wrong value cannot substitute
for a missing field. This is a local
observation for these inputs. It cannot establish full coverage or change
the original mismatch into a pass.

The search allows eight extra runs and 300 additional seconds. Treat
`budget_exhausted` and `incomplete` as inconclusive. To reproduce, write
the private `input` object as `rails_formal_request_probes.json` in a
disposable copy of the tracked application and rerun without `--minimize`.
The `indices` refer to the original zero-based request positions. Keep
the full regression spec for verification.

For a concrete request mismatch, open `request_regression.json` next
to the report. Each entry in `differences` gives the zero-based probe
index, label and HTTP status comparison. If both statuses are equal,
inspect the response body, database state and jobs in the full report.
Check the recorded hashes of the spec, report and original probe file.

After reviewing the generated code, run it with RSpec and RubyLemma
installed. Point `RF198_APP` at a trusted, disposable application copy.

```sh
RF198_APP=./widget-app rspec ./widget-results/request_regression_spec.rb
```

The generated spec starts as `not_run`. It replays the entire sequence
against a fresh database to retain dependencies between requests. It
accepts implementation fixes but fails if the probe file changed, even
when the new expectations would match. It also requires the application
replay to finish successfully. Empty or unknown observations produce no
regression spec. This procedure does not establish sequence minimality.

This command runs the Active Record and request probes. The following
sample uses a separate contract and adds PBT, Quint and Lean.

### Check retries in the Rails sample

The installed Gem includes the sample application, RSpec examples, Quint
model, Lean sources and Lake configuration. Install Git, the pinned Lean
toolchain, the [Rails bundle](rails_example/DEPENDENCIES.md) and Quint.
Set `QUINT_BIN` to the absolute path of the Quint executable. Run from
a trusted environment with a new output directory.

    rubylemma replay-request-sample --allow-execution ./retry-results

The command stages the packaged files in a temporary Git repository.
It builds and runs the sample there, then removes that repository.
The `sample_commit` in `retry-results/report.json` identifies the temporary
snapshot. It does not identify your application or an upstream release.
The command uses installed dependencies and never installs missing gems.
Keep the output private. Exit 2 indicates a usage or execution problem.
A missing report provides no verification evidence.

The driver and the portfolio runner independently reconstruct the seed-33
request sequence from the sampling rules. They check the key, requested days,
HTTP status, stored values, audit count and leave balance at each step.
The driver also checks the initial Quint state and every ITF cursor.
Matching Rails and Quint results from another seed cannot establish this run.

On success, `sample_artifacts` records the SHA-256 of five private files.
`observations.json` contains the 32 Rails traces and 160 original Quint
states. `conflict_replay.json` records all states of a deliberately broken
model and the 64 zero-based indices where a conflict changed from 409 to
200. Its `start_index` points into the flattened Rails traces. The two
requests at that position create a row and reuse its key with a different
payload. The first fresh request cannot conflict by itself.

`conflict_inputs.json` contains only the two inputs, in order. Each object has
a string `key` and an integer `days`. The key repeats and the day count changes.
The optional `conflict_review` in `report.json` compares that pair with an
unchanged retry from the same trial. For example, the sample returns 409 if
the second request changes the days. The deliberately mutated Quint model
returns 200, which could lead a caller to believe the new days were saved.
Use the source hashes and zero-based `start_index` to inspect the evidence.
The recommendation remains pending. An API that explicitly promises key-only
replay may need a different policy. This advice covers sequential calls by one
owner in the packaged sample only. It has no effect on strict verification.
Missing or inconsistent replay evidence can produce `withhold`.

Keep the original and mutated model responses outside the application under test.
For example, in an isolated Rails request spec with the sample route and a
fresh owner who has four unused days, pass the absolute file path in
`RF33_INPUTS` and run this inside an example:

```ruby
inputs = JSON.parse(File.binread(ENV.fetch("RF33_INPUTS")))
rack = Rack::MockRequest.new(Rails.application)
statuses = inputs.map do |input|
  params = { employee_id: owner.id, requested_days: input.fetch("days"),
             idempotency_key: input.fetch("key") }
  rack.post("/leave/requests", params: params, "example.current_user" => owner).status
end
expect(statuses).to eq([201, 409])
expect(LeaveRequestRecord.sole.requested_days).to eq(inputs.first.fetch("days"))
expect(LeaveAuditRecord.count).to eq(1)
expect(owner.reload.leave_used).to eq(0)
```

Use a clean test database. Adapt authentication, route, fields and database
assertions to your app. Check that its contract requires a 409 before adopting
this expectation. The sample report covers only the packaged app.

The sample accepts optional idempotency keys. A non-null JSON key must be
a string of 1 to 64 ASCII letters, digits, underscores or hyphens. The JSON
boolean `false` must return 400 without inserting a request or audit row.
The string `"false"` is valid and replays the original request. From
`rails_example` with a disposable test database, run
`bundle exec rspec spec/request_key_json_spec.rb --seed 33`. Its 15 examples
include 32 seeded single-character corruptions. Both `request-run` and
`replay-request-sample` now require this HTTP adapter contract. The Lean
retry theorems assume a string key.

Run `ruby test/rf33_request_key_test.rb --seed 33` from the checkout or
installed gem root for the separate [key model](test/rf33_request_key.lean).
It compares 144 input objects against Rails in a temporary SQLite app,
including every single ASCII character, omitted and null keys, both
booleans, and 64- and 65-character strings. The observations include HTTP
status, stored keys, audit count and leave usage for a fresh authorized
one-day request. The test also changes the Lean model to treat false as
absent and requires the boolean rejection proof to fail.

The test derives expected decisions from an explicit alphabet and length
bounds before comparing each runtime with the same expectations. A separate
#33 U1 negative control changes temporary copies of both input adapters
to treat JSON false as an omitted key. The Lean classifier and its proofs
remain unchanged. Both runtimes then agree on an unkeyed request, but the
independent control requires HTTP 400 and no writes. The test checks that
only false exposes this error across all 144 inputs, including null and
the string `"false"`. The faulty Rails copy returns 201 and creates one request
and one audit entry in a disposable database.

A second control uses seed 33 to generate a 96-character key. It tests all
97 prefixes and four suffix or invalid-character cases against the original
adapters and temporary copies that truncate keys before validation. The
shortest failing prefix has 65 characters. Both faulty adapters accept the
first 64 characters, and Rails stores that shortened key and one audit row
instead of returning HTTP 400 without writing. The test resets the database
between requests, so it demonstrates a collision in the stored key values
without claiming to test a concurrent retry.

In `Rails.RequestKey`, `boolean_rejected` covers both booleans,
`unkeyed_iff` characterizes omission and null, and `keyed_iff` requires
an unchanged string of 1 to 64 permitted characters. These statements
start from a parsed JSON value. They do not prove the JSON parser,
Rails parameter handling, database writes or equivalence for all requests.
The request sample CLI does not run this separate test.

After changing the controller, also run
`ruby test/proof_composition_test.rb --seed 165 --verbose` from the checkout.
Install the Rails example bundle, the Ruby `pg` driver and the pinned Lean
toolchain. Set `RAILS_FORMAL_POSTGRES_DSN` to a disposable PostgreSQL
database for the relational replay. Check for skipped tests when a dependency
is missing. The manifest in `rails_formal/proof_composition.json` binds the
controller bytes to the implementation replay. Review the source diff and
rerun the request-key controls before updating that digest. The Lean checks
cover the finite model. The Rails create and approve observations and
PostgreSQL query comparisons are runtime evidence only.

To exercise overlapping retries separately, run
`ruby test/rf33_concurrent_request_test.rb --seed 33` from the checkout
or installed gem root with the Rails bundle. Two Rack requests enter
the Rails controller on distinct SQLite connections before either
action proceeds. For one owner and key, identical payloads must return
201 and 200 with the same request ID. Different payloads must return
201 and 409. Either request may win. The test checks the winning payload,
one request, one matching audit entry and unchanged leave usage.

A temporary controller copy omits the payload check. The conflicting
request then receives a false 200 replay even though row counts remain
correct. This test covers the two observed schedules at the controller
boundary. It does not force simultaneous SQL writes or establish
serializability. The sequential `request-run` report excludes these runs.

To reproduce the two requests against Rails from a checkout, run
`ruby test/rf33_installed_request_test.rb --seed 33` with the dependencies
above. The test builds and installs the gem locally, runs the installed
wrapper, then sends the exported key and day counts to a temporary copy
of the packaged Rails app. A second run changes only the controller's
conflict response to HTTP 200. Each run uses a fresh SQLite database.
The installed test also restores the old Ruby truthiness check in a separate
run and requires the boolean example alone to expose a 201 and two inserts.
The test compares both responses and stored state with the corresponding
Quint traces. The changed controller returns 201 then 200 instead of
201 then 409, even though both runs retain one request and one audit row.
This replay covers the packaged sample and the selected two-request prefix.

The separate `proof_sources` map records SHA-256 digests relative to
`retry-results/proof/`. From a trusted local run, recheck the two statements
after the disposable repository is gone. Use the pinned Lean toolchain.
These commands write compiled modules under the proof directory.

```sh
(
  set -e
  cd retry-results/proof
  export LEAN_PATH="$PWD"
  lean -o Examples/Authorization.olean Examples/Authorization.lean
  lean -o Examples/PaidLeave.olean Examples/PaidLeave.lean
  lean -o Rails/RequestCreation.olean Rails/RequestCreation.lean
  lean test/rf33_request_contract.lean
)
```

The contract checks that an authorized retry with the same key, ID and days
preserves state and returns `replayed`. A different ID or day count for the
same key preserves state and returns `conflict`. Compare the printed axiom
dependencies with the theorem record. This checks the Lean model only.
Treat exported Lean source as executable code and keep the original report
in trusted storage.

Replay the saved two-request model from the results directory with Quint
0.35.0. Use the same Quint executable as the sample.

```sh
cd retry-results
"$QUINT_BIN" run conflict.qnt --main=request_retries --backend=typescript --seed=33 --max-samples=1 --max-steps=2 --out-itf 'prefix-{seq}.itf.json'
```

After the initial state, compare the two ITF states with `prefix_states`.
The saved mutant returns 201 then 200. Rails and the unmodified model
returned 201 then 409. This diagnostic covers the packaged sample only.
It does not change the strict verdict or prove application behavior.

To record the revision of a trusted RubyLemma source checkout instead, run
the following command from its root.

    ruby tools/verification_portfolio.rb request-run --output request-report.json

The command uses disposable SQLite databases, runs an ordinary RSpec example
and 32 generated retry sequences, compares 160 HTTP and database observations
with Quint, and checks two Lean theorem types and their axioms. It checks
authorized sequential retries for one owner and key per scenario. It does
not prove concurrent behavior or equivalence of Rails and Lean. Check the
exit code and `ci.strict_exit_code`. A saved report cannot certify a new run.
Inspect `properties[0].method_evidence` for the exact Lean contract file,
controller, generator, model and Gemfile.lock hashes. The generated comparison covers 32 sequences.
The `contract_test` receipt has its own HTTP `input_scope`, RSpec command,
report digest, 15 example IDs and outcomes, and all 49 HTTP calls with
their key fields and response codes. A filtered run cannot supply the full
receipt. The packaged sample also exports `key_contract.json` so you can
compare its SHA-256 with `contract_test.report_sha256`. The Lean conclusions use the hypotheses
in `test/rf33_request_contract.lean`. Each receipt identifies its driver and
version. Nested `commands` record RSpec and Quint arguments and versions,
including temporary paths that expire when the run ends. Use `request-run`
to recreate the inputs.

The generic `plan` and `ci` commands treat JSON-only claims as unverified.
Listing a missing method in `allowed_gaps` with a `gap_rationale` requests
review. Both ordinary and strict checks fail until required evidence exists.

For one locally declared Ruby/Minitest property, run the exact test method
through the property-bound runner:

```sh
ruby tools/verification_portfolio.rb verify-test \
  --root PATH --input registry.json --property PROPERTY_ID \
  --timeout 30 --output report.json
```

The registry property needs `normal_test_path`, `normal_test_name`,
`subject_path`, `subject_sha256`, and `spec_sha256`. The report records the
Minitest reporter counts, selected test, and source digests. A passing result
requires a real assertion and a Ruby method call originating in the declared
subject file while the selected test method is running; loading the file or
passing an unrelated assertion is insufficient. Timeout, skip, errors, and
stale test or subject files do not pass. A saved JSON report cannot replay the
runner's in-process execution token.

This is a local Ruby execution check. It does not authenticate the registry,
independently establish that the declared subject implements the specification,
or replace PBT, Quint, Lean, or other required methods. The tool and test code
run in the same Ruby process, so this receipt is not an independent attestation
against malicious test code or a modified local toolchain.

Run `ruby test/rf33_closure_test.rb --seed 33` to check the exact type and
axioms of `Rails.VerificationPortfolio.strict_closure_evidence_soundness`.
In the Lean model, a passing plan is nonempty and has unique property IDs.
Each required method has a record in the supplied evidence list with matching
method, property, specification, subject and artifact digests, a passing
result and valid metrics. The test removes each check in a temporary copy
and demonstrates which invalid record would then pass. Choosing adequate
methods, measuring the actual digests and running the tools remain external
obligations. The theorem does not establish that the Ruby evaluator
implements the Lean model.

`Rails.VerificationPortfolio.strict_closure_metric_witness` spells out the
metrics on the same bound record for each required method. For example,
a normal test has positive run and assertion counts with no failures, errors
or skips. A theorem record requires clean axioms, kernel verification and a
bound statement. The closure test removes each of the 20 metric conditions
individually in a temporary Lean file and checks which proof case breaks.
This covers the six modeled record types. The differential record models
case and disagreement counts. Ruby also checks a separate failure count.

Run `ruby test/verification_portfolio_33_test.rb --seed 33 -n /live_request_run/`
to check the live Rails retry sample against Lean. The test projects measured
records into a temporary Lean file. It recomputes artifact digests and checks
the five required methods (ordinary tests, PBT, model checking, the JSON
adapter contract and differential comparison), then adds the theorem as a
sixth obligation in a second plan. It changes one metric per record and
checks both plans with `by decide`.
Changing only the proof record leaves the five-method Lean plan satisfied.
The six-method plan rejects it. Ruby also rejects changes to the original
live registry, including optional records. The projection trusts the local
runner and does not authenticate submitted evidence.

Run `ruby test/rf33_ruby_mutation_test.rb --seed 33` to exercise the Ruby
evaluator separately. The test runs counterexamples B and C on a clean copy,
then on seven temporary variants. Five omit checks for method kind, property
identity, execution reuse, artifact digest or live execution. One accepts a
file solely because it exists. Another accepts reuse when only one of the two
properties appears in `covered_properties`. Counterexample B checks both
one-sided lists and the case where coverage is absent.
Each variant must trigger its expected assertion failures without errors or skips.

### Check the standalone Rails diagnostic package offline

Follow the [English installation guide](docs/rails_formal/INSTALL_EN.md) or
[Japanese installation guide](docs/rails_formal/INSTALL_JA.md) to prepare
the runtime and dependencies. From the repository root, exercise the
release cycle on a temporary copy of the neutral Rails application.

```sh
ruby test/gap_212_distribution_test.rb --seed 212 -n /upgrade/
```

The test diagnoses the same input on v1, v2 and the restored v1. It checks
that the verdict stays the same, the diagnostic settings survive and each
version change invalidates prior evidence. A corrupt update must leave
the active release, configuration and evidence intact and append a recovery
event. Both package versions are built from the current checkout. This
test does not establish compatibility with a historical release or enforce
OS-level network isolation.

For a comparison across source revisions, run the Linux integration test
from the repository root with a complete local Git history. It needs Bash,
Git, GNU tar and coreutils, Python 3 with SQLite, a prepared Ruby with
Prism and Psych, and util-linux with unprivileged user, mount and network
namespaces enabled. The test fails if isolation cannot be established.

```sh
bash test/integration/distribution_history.sh
```

The test builds v1 from commit `13b3abdaa4aa9f9a699321e914f93d5a3db50658`
and v2 from committed HEAD. These are local builds, not published binaries.
It stages the installation tools separately, hides the checkout and build
sources, and mounts a neutral Git repository with a SQLite database
read-only. Installation, upgrade, rollback and the installed Ruby entry
points run with only the loopback interface. A package requiring a file
from the build tree must fail. The test compares static inventory results
and target hashes. It does not boot Rails or prove runtime equivalence.

Keep the printed temporary directory private. It contains the packages,
revision IDs, runtime and interface logs, command exit codes, diagnosis
reports, target snapshots and checksums. The checksums detect changes
relative to that collection and do not authenticate it.

## Verification scope

RubyLemma distinguishes several kinds of evidence.

| Evidence | What it establishes |
|---|---|
| 🟢 Formal proof | A Lean theorem holds within its stated model and assumptions |
| 🔵 Runtime replay | Observed behavior matched expectations for specific executions |
| 🟡 Candidate specification | A hypothesized rule requires further validation |
| 🟠 Ambiguous | Multiple candidate rules remain consistent with existing evidence |
| 🔴 Counterexample | A concrete input demonstrates a discrepancy |
| ⚪ Unknown | Available evidence is insufficient |

A proof that a specification explains existing tests does not establish that the specification captures the intended business requirements.

A proof about a formal model also requires a justified connection to the actual implementation before its conclusions can be applied to that implementation.

The detailed technical reference for the underlying Lean → Ruby transpiler, its proof scope, and its limits is preserved in [docs/internals/ruby_lemma.md](docs/internals/ruby_lemma.md). The repository layout is described in [docs/STRUCTURE.md](docs/STRUCTURE.md).

## Technology

| Component | Responsibility |
|---|---|
| Ruby | Parsing, extraction, execution and testing |
| Rails / ActiveRecord | Application-level replay |
| Lean 4 | Formal specifications and proofs |
| Quint | State-transition modeling and exploration |
| AI-assisted generation | Candidate discovery and explanation |

## Project status

| Capability | Status |
|---|---|
| Restricted Lean → Ruby compilation | Verified (bounded subset); 0 `partial` across all 57 `LeanRuby/**/*.lean` files, direct E2E `compileExpr`→`printExpr`/`printExprTail`→parser→YARV bridge proofs, CRuby 3.4.13 220/220 `DEFINE_INSN` semantics, and higher-order `Array#map`/`select`/`reduce`, `Hash#transform_values`, mutual-recursion trampoline, and dictionary-passing polymorphism proofs; full unrestricted Lean/Ruby, impure closures, and C preprocessor/GCC TCB remain `unknown` |
| Multi-target Lean → Python / Java / Kotlin / Rust compilation & deep verification | Verified (bounded subset); 0-`partial` 5-target emitter with 28/28 live 5-way differential agreement (CRuby 3.4.13, CPython 3.12, OpenJDK 21, Kotlin 2.2.21, Rust 1.96.1 `#![forbid(unsafe_code)]`) plus per-language bytecode/borrow-checker/concurrency/FFI verification stacks; arbitrary polyglot equivalence, `int64` vs arbitrary precision, compiler/VM/LLVM TCBs, `eval`/Reflection/`unsafe`/opaque JNI & C extensions remain `unknown` |
| RSpec expectation extraction | Partial (bounded subset); nested `describe`/`context`, `before`/`after` hook order, static `shared_examples`/`it_behaves_like`, `subject`/`let`/`let!`, `FactoryBot` traits/overrides, bounded `allow(...).to receive(...)` assumptions (`AssumedContract → Property`), Rails request/controller status/JSON/DB-count specs, and restricted custom matchers verified with 1-to-1 RSpec 3.13 trace binding and Lean proofs; `allow_any_instance_of`, `receive_message_chain`, dynamic `include_examples`, runtime `it` loops, arbitrary matchers, and external Rack middleware remain `unknown` |
| Minitest extraction | Partial (bounded subset); `setup`/`teardown`/inheritance/duality and `assert_*` extractors verified with 1-to-1 trace re-binding and Lean proofs; arbitrary extensions remain `unknown` |
| Specification candidate generation | Partial (bounded OGIS + CEGIS); provider-abstracted LLM candidate & general-property proposal loop with Lean 4 subsumption/distinguishing-input/general-property proofs, interactive/scripted human disambiguation + automatic RSpec regression writeback (`bin/rubylemma discover`), Z3 + live runtime CEGIS, and cross-method stateful ActiveRecord SQLite WAL length-k sequence CEGIS; surviving hypotheses remain non-normative until explicitly human-signed (`normative_approved: false`) |
| Specification ambiguity detection | Partial (extended bounded); Lean proves all-input equivalence or concrete distinguishing witnesses for supported 1-var/2-var integer, rounding/piecewise, Boolean CNF, string, `BigDecimal` rounding-mode (`HALF_UP`/`HALF_EVEN`/`FLOOR`), DateTime/timezone boundary, and Array/Hash equality/merge predicates (plus unbounded-space impossibility); `NaN`/Infinity, DST/TZDB rules, and custom comparators remain `unknown` |
| Specification-only question answering & Spec-to-PBT sync | Partial (typed, digest-bound & measured on 3 external MIT OSS repos); multi-hop contract graphs, approved-spec-to-Ruby-PBT generator (500+ trials + shrinking) with deterministic `source_sha256`/`schema_sha256` `stale` auto-reverification & PR diff reports, live Cloudflare Workers AI GPU hallucination detection, and a 54-question measured benchmark across 3 real MIT repos (`blazer`, `pundit`, `devise`; 11,447 source lines, 0 hallucination); stochastic LLM generalization remains `unknown` and human evaluation remains `not_run` |
| Rails and ActiveRecord replay | Partial (multi-layer & live DBs); Rails 8 ActiveRecord callbacks/optimistic locks/associations/triggers/Outbox, live SQLite WAL, live PostgreSQL 18.7 SSI (`40001`), Cloudflare D1/DO/Queues, and direct Prism extraction on pinned MIT OSS repos (`blazer`, `pundit`, `devise`); uninstalled external MySQL/Redis/Kafka servers remain `blocked_not_installed` |
| Arbitrary Rails application verification | Research; fixed 7-layer Assume-Guarantee composition and bounded OSS extractions proved, while unconditional whole-app verification without specs/invariants remains formally impossible (`unknown`) |
| Fully automated business-rule recovery | Research; Ed25519-signed human review bundles and bug-vs-intent indistinguishability proved, while autonomous normative approval remains impossible (`normative_approved: false`) |

These bounded status labels reflect the machine-checked proofs and live runtime checks recorded through W242 while preserving strict honesty about unproved, open-world, TCB, and undecidable boundaries. A restricted Lean model preserves the expected literal, polarity, and argument of a Boolean `eq` expectation, records integer membership, symbol equality, table-driven symbol samples, unless symbol observations, multi-member include, Hash key include, Hash pair include, array symbol include, have_attributes, integer be_within, integer percent-within, Ruby truthiness, be_nil, integer change-by, integer change-from-to, integer eq compounds, integer odd/even, integer positive/zero, integer kind, all-odd collections, odd-even contain_exactly, yield-no-args, integer and finite-float between, integer range cover, integer greater-than, symbol Hash keys, Hash values, array size attributes, integer `be ==`, exact instance class, kind-class, thrown-symbol, yield-control, yield-once, yield-twice, yield-at-least, yield-at-most, yield-exactly, include-odd, attribute-eq, yielded-args, stdout, stderr, raise-message, integer change-at-least, integer change-at-most, integer change-to, integer change-from, exclusive integer between, class-name, prefix, empty, restricted substring-match, unordered collection-count contracts, and `be ==` as equality, and collection candidate generation keeps order unspecified unless an equality assertion pins it, and an independent Prism parse plus CRuby call is compared with the extractor. That is not a proof that Prism extraction is faithful to CRuby or RSpec. Full extraction faithfulness, arbitrary Rails verification and approved business-rule recovery remain unproved. Incomplete, unsupported and unknown results are not treated as success.

For candidate ambiguity, the supported integer predicate grammar (unbounded or bounded intervals intersected with one residue class) is compared over every `Int`, and Lean checks each pairwise equivalence or concrete disagreement witness. Unsupported predicate shapes remain `unknown`; this does not establish that the bounded candidate generator includes every possible business rule.

Recent verified subset increments (W143–W171) are recorded in the ledger without changing the conservative status labels above. These include recursive call-arity soundness and `compileExpr_preserves_callsValid` in the Lean frontend, `PureExpr`/`PureCond`/`PureLet` printer round-trips and `evalCore`/`evalRuby`/`execStraight` scalar/conditional bridges, LCNF constructor-lowering theorems and PC-indexed YARV control-flow refinement, strict 1-to-1 per-event `MinitestEvidenceVerifier` trace re-binding with `assert_raises`/`assert_same`/`assert_includes`/`within`/`change_by`/`respond_to`/`have_attributes` extraction-faithfulness theorems, universal string-predicate and string-length/enum-membership ambiguity checks (`all_strings_lean_checked`) with bounded candidate sets, typed `Bool`/`String`/`str_length` contract graphs with node evidence bindings, DFS cycle detection, and `ask --model-report` source-root provenance validation, and ActiveRecord `allow_nil`/`other_than` numericality, ASCII-only normalization, `dependent: :destroy`/`:restrict_with_error`/`:nullify`/`:delete_all` deletion replay, length/inclusion validation theorems, and a non-normative `capability_boundary_summary`. W155–W160 add the PR #286 `origin/main` sync preserving its extras-allowed literal include families and prior proofs/verifiers/docs, `LeanRuntime` arithmetic/guard laws plus array YARV ops and `Lower` call/ctor/bool-cases semantics, `or`/`not` string ambiguity equivalences with `SpecCandidateGenerator` ambiguity dispatch, independent evidence-verifier-backed contract graph bindings, ActiveRecord `dependent: :restrict_with_exception` and `has_one` deletion probes plus human review bundle export (`export_review_bundle`), and `spec_workflow --verify-evidence-integrity`. W162–W171 add tail-loop/trampoline and `Option`/`List`/`String` runtime-guard and cases-lowering proofs, a restricted Prism AST extraction soundness model with 1-to-1 RSpec trace claim uniqueness, `SpecAnswerabilityGate` zero-hallucination, sequential-elimination, witness-narrowing, and contradictory-gate proofs, `eqConst`/length/absorption string ambiguity proofs with a dedicated test suite, anchored exact format/`has_one :restrict_with_exception`/exclusion ActiveRecord replay, repo-root-confined and `source_sha256`-bound `model_replay` contract graph verification, Ed25519 human `review-bundle` export/verify/`--diff` and capability maturity auditing, RubyLemma `origin/main` syncs (PRs #287–#303) with `Rails.Gen01`/`Rails.Gen04` proof-audit integration, and Windows raw-byte `source_digest` and observer TracePoint portability. W172–W181 further add nine bounded capability modules (`Rails/Cap*.lean`, 54 kernel-checked theorems audited via `tools/cap_status_audit.rb`) covering 4-stage LCNF→Core→Ruby AST→total ADT/String/Let printer/parser→YARV refinement, scoped `describe`/`context`/`let` RSpec extraction with 1-to-1 RSpec 3.13 trace binding, Minitest `setup`/`teardown`/inheritance/duality extraction with 1-to-1 hook verification, multi-family version-space CEGIS convergence with non-normative hypothesis gates, 2-variable rounding/piecewise/linear/Boolean CNF ambiguity over all integers (including the `(101, 10)` discount witness) plus unbounded-space impossibility, digest-bound multi-hop spec-only QA with PR boundary diff detection, Rails 8 ActiveRecord callback/optimistic-lock/unique/rollback replay, compositional Assume-Guarantee 4-layer Rails verification with whole-app impossibility, and multi-source rule recovery with human governance sign-off and formal bug-vs-intent indistinguishability. W182–W187 further totalize the production `LeanRuby.Emit.printExpr` and `exprMentionsVar` definitions in `LeanRuby/Emit/Expr.lean` (removing `partial` via structural `sizeOf` termination) with direct kernel theorems in `LeanRuby/Emit/TotalPrintExprProofs.lean`, and expand verified bounded open-world subsets (`Rails/OpenBrokerSync.lean`, `Rails/OpenRaftPaxos.lean`, `Rails/OpenNonStructMatcher.lean`, `Rails/OpenSqlTriggers.lean`, 34 kernel-checked theorems audited via `tools/open_world_audit.rb`) covering a real TCP loopback + SQLite WAL durable message broker with separate OS publisher/consumer child processes (`exit! 85` crash redelivery, DLQ conservation, effectively-once inbox), 5-shard Raft election/log-matching and Single-Decree Paxos consensus on Rails 8 ActiveRecord across 5 SQLite WAL databases, restricted non-structural RSpec matchers (stateful non-idempotence, pure `satisfy`, whitelisted `respond_to?`, anchored ASCII regex, asymmetric `match_when_negated`), and restricted SQLite `BEFORE`/`AFTER` triggers with raw-SQL bypass guards and cyclic trigger nontermination witnesses. W188–W192 further add four deep verification modules (`Rails/DeepMonkeyPatch.lean`, `Rails/DeepCExtFfi.lean`, `Rails/DeepCrubyCVm.lean`, `Rails/DeepRailsFullstack.lean`, 24 kernel-checked theorems audited via `tools/deep_verification_audit.rb`) covering closed-world dynamic monkey-patching (`MethodTable`/MRO precedence, `alias_method` + reopen, inline-cache invalidation, and `Integer#+` BOP redefinition witness in an isolated CRuby child process), source-available C extensions/FFI (`VALUE` Fixnum tagging, `RB_GC_GUARD` vs UAF counterexample, bounded array memory safety, `rb_ensure` cleanup on `rb_raise`, verified with real `gcc -O2 -shared` DLL compilation and live CRuby `Fiddle 1.1.6`), direct CRuby `insns.def` C-to-YARV stack-pointer/frame refinement across live `RubyVM::InstructionSequence.compile` traces, and fixed Rails 8 7-layer Assume-Guarantee full-stack verification (Routing → Auth/CSRF → StrongParams → Policy → ActiveRecord → SQLite WAL constraints + `BEFORE INSERT` trigger → idempotent Outbox job consumer). W193–W198 further add five frontier verification modules (`LeanRuby/Emit/FullPrintExprProofs.lean`, `Rails/NativeRubyCExt.lean`, `Rails/DeepCrubyCVmExt.lean`, `Rails/FrontierConsensusMvcc.lean`, `Rails/FrontierRailsEval.lean`, 31 kernel-checked theorems audited via `tools/frontier_audit.rb`) covering extended direct proofs on production `LeanRuby.Emit.printExpr` / `bindLocal` / `printWorkerMethod` / `printProgramUnchecked` (comparisons, logic, string/option/array primitives, owned vs non-owned `arrayCons`, `Prod.new`/`dataField`, general ADT `caseIn`, `send`, collision-free local binding, and module/worker emission verified across 16 live Prism parses and CRuby 3.4.13 evaluations), real `#include <ruby.h>` native CRuby C extension `.so` compilation and isolated child-process `require` execution (`Init_*`, `NUM2LONG` `TypeError`, `RB_GC_GUARD` across `rb_gc_start()`, `rb_ensure` on `rb_raise`, and aliased buffer overwrite counterexample), extended CRuby C VM C-to-YARV refinement for multi-frame calls (`opt_send_without_block`), arrays/strings, rescue/ensure exception table unwind, and block closures (`invokeblock`), Multi-Paxos per-slot agreement over delayed TCP proxies, Raft snapshot compaction, Joint Consensus (`C_old,new`) reconfiguration safety, MVCC snapshot-isolation write skew counterexample, and SQLite `WITH RECURSIVE` CTEs, plus a complex Rails 8 evaluation harness (`has_many :through`, polymorphic associations, chained scopes, `GROUP BY ... HAVING`) paired with an honest external evaluation gate. W199–W203 further add four cloud/deep verification modules (`LeanRuby/Emit/TailAndNumPrintProofs.lean`, `Rails/CrubyInsnsDefParser.lean`, `Rails/CloudflareD1Sync.lean`, `Rails/CloudflareAiEval.lean`, 25 kernel-checked theorems audited via `tools/cloudflare_deep_audit.rb`) covering totalization of production `LeanRuby.Emit.printExprTail` (removing `partial` via structural `sizeOf` termination) plus direct kernel proofs for the remaining 10 numeric `RPrim`s (`natDiv`/`natMod`/`natPow`/`natShr`/`natShl`/`intEdiv`/`intEmod`/`intAbs`/`maxZero`/`maxZeroSub`) and `selfLoop`/`trampoline`/`localAssign`/`Bool caseIn` tail printing verified across 14 live Prism + CRuby 3.4.13 probes, a direct CRuby 3.4.13 `DEFINE_INSN` (`insns.def`) parser and stack-delta/semantics verifier cross-checked against live `RubyVM::INSTRUCTION_NAMES` and `InstructionSequence.compile`, real Cloudflare D1 edge SQLite semantics and execution via `wrangler.cmd d1 execute` (deterministic `--local` CI runs and live `--remote` ephemeral edge DB runs with automatic teardown and strict zero-PII/account-ID redaction), and a real Cloudflare Workers AI (`env.AI.run`) spec-only zero-hallucination LLM evaluation harness verified on live Cloudflare GPU inference (catching out-of-scope hallucinations deterministically while preserving `human_understanding_evaluation: "not_run"`, `llm_stochastic_generalization: "unknown"`, `normative_approved: false`, and zero PII/account-ID leakage). W204–W210 further add five formal verification modules plus a non-destructive worktree hygiene auditor (`LeanRuby/Emit/TailAnalysisProofs.lean`, `Rails/CrubyInsnsDefExtended.lean`, `Rails/CloudflareDoQueues.lean`, `Rails/PostgresqlLiveMvcc.lean`, `Rails/OssRailsBenchmark.lean`, 30 kernel-checked theorems audited via `tools/all_a_tracks_audit.rb`, and `tools/worktree_hygiene_audit.rb`) covering complete totalization of all remaining analysis helpers in `LeanRuby/Emit/Tail.lean` (reaching 0 `partial` across both `Expr.lean` and `Tail.lean`) with `ownedAccumulatorParams` and Core→Printer→Tail composition proofs verified on live Prism + CRuby 3.4.13, direct `DEFINE_INSN` (`insns.def`) parsing expanded to 12 CRuby 3.4.13 instructions (including variadic `newarray`/`opt_send_without_block`/`invokeblock`), Cloudflare Durable Objects SQLite actor linearizability and Cloudflare Queues retry/DLQ message conservation verified on live `wrangler.cmd dev --local` `workerd` with zero PII/account-ID leakage, live real **PostgreSQL 18.7** MVCC verification via `pg 1.7.1` and Rails 8 ActiveRecord (`REPEATABLE READ` write-skew counterexample vs `SERIALIZABLE` SSI `SQLSTATE 40001`, `SELECT ... FOR UPDATE`, `SAVEPOINT`, `CHECK` + PL/pgSQL trigger), a cleanroom OSS-architecture Rails 8 extraction and ActiveRecord replay benchmark (Discourse-pattern TrustLevel, Mastodon-pattern StatusVisibility, Redmine-pattern IssueWorkflow), and a non-destructive git worktree inventory auditor (`docs/worktree-hygiene-audit.md`). W211–W216 further add four formal verification modules plus legacy worktree archival/integration (`LeanRuby/Emit/EmitterTotalProofs.lean`, `Rails/ExternalBrokerMysqlSemantics.lean`, `Rails/RealOssRailsExtraction.lean`, `Rails/CrubyInsnsDef30.lean`, 24 kernel-checked theorems audited via `tools/opt_track1_audit.rb`, plus verified legacy worktree integrations `Rails/Gen02.lean`, `LeanRuby/IR/{Cfg,Numeric}.lean`, `Rails/ML50/{Concurrency,EffectState,Relational}.lean`, `ML50IR/*`, and GAP.37/GAP.211 strengthenings) covering totalization of the final 3 `partial` functions in `LeanRuby/Emit/Adt.lean` and `LeanRuby/Emit/Program.lean` (achieving **0 `partial` across all 15 `.lean` files in `LeanRuby/Emit/`**), MySQL InnoDB gap-lock / Redis RESP2 atomic `INCRBY` & `SET NX EX` / Kafka partition-offset rebalance semantics with a clearly labeled TCP RESP2 loopback probe while keeping uninstalled external MySQL/Redis/Kafka servers strictly `blocked_not_installed`, direct Prism 2.1.0 AST extraction and Lean verification on a pinned upstream MIT Rails repository (`ankane/blazer`, ephemerally cloned and auto-deleted with zero third-party files committed, including fail-closed detection of live dynamic `send`), lossless backup and cleanup of 22 legacy worktrees (`docs/worktree-hygiene-audit.md`), and expansion of the direct CRuby 3.4.13 `DEFINE_INSN` (`insns.def`) parser and operational semantics to 30 core instructions. W217–W222 further eliminate every remaining `partial` definition across `LeanRuby/Frontend/` (10 → 0) and `LeanRuby/RubyImport/` (55 → 0), achieving **0 `partial` across all 52 `.lean` files in `LeanRuby/`**, with 24 additional kernel-checked theorems (`LeanRuby/Frontend/FrontendTotalProofs.lean`, `LeanRuby/RubyImport/RubyImportTotalProofs.lean`, `Rails/CrubyInsnsDef60.lean`, `Rails/RealOssPunditDeviseExtraction.lean`, audited via `tools/opt_track2_audit.rb`) covering frontend/importer totality, expansion of the direct CRuby 3.4.13 `DEFINE_INSN` parser to **60 base instructions** (54.5% of all 110 base YARV opcodes), direct Prism 2.1.0 extraction and Lean verification on two additional pinned MIT upstream Rails repositories (`varvet/pundit` and `heartcombo/devise`, ephemerally cloned and auto-deleted with zero third-party source committed, detecting 13 real dynamic metaprogramming sites fail-closed), lossless archival and cleanup of 49 stale local git branches, and an additive audit CI workflow (`.github/workflows/formal_audit_suites.yml`). W223–W224 further complete the direct CRuby 3.4.13 `DEFINE_INSN` (`insns.def`) parser and operational semantics to **110/110 base instructions (100.0% exact set equality with `RubyVM::INSTRUCTION_NAMES`) plus 1:1 `trace_*` bijection = 220/220 instructions** (`Rails/CrubyInsnsDef110.lean`, 8 kernel-checked theorems with standard axioms only, `tools/cruby_insns_def_110.rb`, `test/cruby_insns_def_110_test.rb`), while preserving `full_cruby_c_macro_preprocessor: "unknown"`, `c_compiler_tcb_gcc_clang: "unknown"`, `unmodeled_vm_c_helper_calls: "unknown"`, and fail-closed `unknown` on opaque C builtin pointers. W225–W229 further expand the verification and transpilation platform natively to **Python 3.12**, **Java 21**, and **Kotlin 2.2.21** alongside Ruby 3.4.13 and Lean 4.36.0 (`LeanRuby/Emit/MultiTarget.lean` with 0 `partial`, `LeanRuby/Emit/MultiTargetProofs.lean`, `Rails/PythonDeepVerification.lean`, `Rails/JavaDeepVerification.lean`, `Rails/KotlinDeepVerification.lean`, 24 kernel-checked theorems with standard axioms only audited via `tools/polyglot_py_java_kt_audit.rb`, maintaining **0 `partial` across all 54 `.lean` files in `LeanRuby/`**), covering live 4-way differential execution (28/28 vectors exact agreement across CRuby 3.4.13, CPython 3.12.10, OpenJDK 21, and Kotlin 2.2.21), live CPython 3.12 `dis`/`ast`/`pytest`/`ctypes.CDLL`/`sqlite3` WAL/`threading.Lock` verification, live OpenJDK 21 `javac`/`javap -c`/`java` bytecode refinement + `int32` overflow/div-zero/lock-cycle counterexamples + Reflection/JNI fail-closed gates, and live Kotlin 2.2.21 `K2JVMCompiler` + `kotlinx-coroutines 1.8.0` `Mutex` conservation vs lost-update race counterexample + null-safety/sealed/`tailrec`/Java platform-type fail-closed gates, while keeping `full_arbitrary_polyglot_equivalence`, `arbitrary_python_eval_exec`, `cpython_c_vm_unmodeled_subsystems`, `hotspot_jit_c2_compiler_tcb`, `arbitrary_java_reflection_classloading`, `opaque_jni_native_library`, `kotlin_k2_compiler_and_jvm_tcb`, `java_platform_type_nullability_escape`, and `arbitrary_kotlin_reflection_and_bytecode_weaving` strictly `"unknown"`. W230–W235 further add five Track A + Track C verification modules (`LeanRuby/Emit/EndToEndBridgeProofs.lean`, `Rails/CompilerHigherOrderPoly.lean`, `Rails/RspecHierarchyRequestExtract.lean`, `Rails/StatefulMultiMethodCegis.lean`, `Rails/ExtendedDomainAmbiguity.lean`, 30 kernel-checked theorems with standard axioms only audited via `tools/track_ac_audit.rb`, maintaining **0 `partial` across all 55 `.lean` files in `LeanRuby/`**), covering direct E2E `compileExpr`→`printExpr`/`printExprTail`→parser→YARV bridge proofs verified across 22 live `lake env lean --run` / Prism 2.1.0 / CRuby 3.4.13 `InstructionSequence.compile` vectors, defunctionalized closures (`Array#map`/`select`/`reduce`, `Hash#transform_values`), mutual-recursion trampolines, and dictionary-passing polymorphism, nested RSpec `describe`/`context` + `before`/`after` hook order + static `shared_examples`/`it_behaves_like` + `subject`/`let` overrides + live Rails 8 request/controller status/JSON/`change(Model, :count)` extraction, cross-method stateful ActiveRecord SQLite WAL length-k distinguishing sequence CEGIS (`normative_approved: false`), and live CRuby 3.4.13 `BigDecimal` rounding-mode (`HALF_UP`/`HALF_EVEN`/`FLOOR`), DateTime/UTC-vs-JST boundary, and Array/Hash equality/merge ambiguity proofs while keeping unbounded Lean/Ruby, impure closures, dynamic `include_examples`/runtime `it` loops, external Rack middleware, opaque webhooks, `NaN`/Infinity, DST/TZDB rules, and custom comparators strictly `"unknown"`. W236–W242 further complete the end-to-end OGIS/LLM specification-recovery workflow and native **Rust 1.96.1** support (`Rails/OgisLlmSubsumption.lean`, `Rails/RspecFactoryStubAssumptions.lean`, `Rails/SpecToPbtAndStaleSync.lean`, `Rails/ExternalOssOgisBenchmark.lean`, `Rails/RustDeepVerification.lean`, `LeanRuby/Emit/RustTarget.lean` with 0 `partial`, `LeanRuby/Emit/RustTargetProofs.lean`, `bin/rubylemma`, `rubylemma.gemspec`, 36 additional kernel-checked theorems with standard axioms only audited via `tools/zenn_rust_complete_audit.rb`, maintaining **0 `partial` across all 57 `.lean` files in `LeanRuby/`**), covering provider-abstracted LLM candidate & general-property proposal with Lean 4 subsumption/distinguishing-input/general-property verification and automatic RSpec regression writeback, `FactoryBot` traits/overrides + `let!` + bounded stub assumption extraction, approved-spec-to-Ruby-PBT generation (500+ trials + shrinking) with `source_sha256`/`schema_sha256` `stale` auto-reverification & PR diff reports, a 54-question measured OGIS/QA benchmark across 3 real pinned MIT repos (`ankane/blazer`, `varvet/pundit`, `heartcombo/devise`, 11,447 measured source lines, 0 hallucination, zero third-party source committed), live `rustc 1.96.1` deep verification (borrow-checker `E0382`/`E0499`/`E0502`, `checked_add` vs `wrapping_add`, 8-thread `Arc<Mutex>`, `unsafe`/FFI fail-closed), and live **5-way differential execution** (28/28 exact agreement across CRuby 3.4.13, CPython 3.12, OpenJDK 21, Kotlin 2.2.21, and Rust 1.96.1 `#![forbid(unsafe_code)]`), while keeping `rustc_llvm_backend_tcb`, `arbitrary_unsafe_rust_and_ffi`, `any_instance_of_stubs`, `receive_message_chain_stubs`, `unparsed_llm_free_text_semantics`, `human_understanding_evaluation: "not_run"`, and `normative_approved: false` strictly enforced. Full unrestricted Lean compilation, full arbitrary Ruby grammar round-trip, unmodeled CRuby C VM subsystems/C preprocessor/C compiler TCB, opaque binary C libraries without source, unbounded external `eval` patching, uninstalled external MySQL/Redis/Kafka servers (`blocked_not_installed`), unbounded Cloudflare edge network partitions and eventual read-replica consistency without session bookmarks or cross-DO 2PC, asynchronous FLP liveness/Byzantine fault tolerance, arbitrary Ruby matcher equivalence, Turing-complete SQL triggers/UDFs, arbitrary unseen OSS/Rails applications without explicit specification/invariants, unverified stochastic LLM generalization and unrun human understanding studies (`not_run` / `unknown`), and autonomous normative business-rule approval (`normative_approved: false`) remain unproved (`unknown` / `research`); unsupported shapes remain `unknown` or `unsupported`.

### Review a proposed assurance ledger migration (#84)

For W84.4, the migration draft checks the 245 condition IDs of the 17
runtime-design issues (#84, #85, #95, #161 and #186 through #198) against
an independent inventory in `tools/assurance_migration_draft.rb`. If GitHub
adds or removes a condition, review the change before updating the inventory.
The check also compares revisions, body hashes and normalized conditions.
A work heading alone grants no execution credit. Historical replays using
a review clock before 2026-12-16 predate this inventory.

W84.4 also has a read-only proposal review. From a private temporary
directory, refresh a new snapshot and run the partial cohort review:

```sh
review=$(mktemp -d) &&
repo=$(gh repo view --json nameWithOwner --jq .nameWithOwner) &&
ruby tools/assurance_sync.rb refresh --repository "$repo" --snapshot "$review/issues.json" &&
ruby tools/assurance_proposal_review.rb "$review/issues.json" --partial-58
```

The command compares the three stale proposal plans with that snapshot and
the recorded baseline. It does not run proposed tests, grant approval, or
close issues. Keep the snapshot and output private because they contain issue
bodies and historical evidence.

Review the 28 pending conditions for #33, #36 and #95 in
`rails_formal/assurance/priority_contract_proposals.json`. Run
`ruby test/assurance_migration_draft_test.rb -n /priority_proposals/`
to check the requests against the recorded snapshot. Compare each request,
issue revision and body hash with the fresh draft below before review.
The listed tests are starting points for independent checks. The proposals
grant no approval, execution credit or permission to close an issue.

For the 29 Rails proposals, `tools/assurance_proposal_run.rb` records local
observations for selected issues. It repeats the exact proposal-scope review,
requires a clean checkout before and after execution, and accepts only its
independent fixed literal map of all 50 tracked proposal commands. It executes
the 48 standard Ruby Minitest commands with proposal seeds; `short` and
`history` are retained as `not_run` because they are nonstandard. Shared
checks run once and their counts, exits, and output digests are linked to each
criterion. Failure rows remain visible even when a child omits its stdout
summary; zero assertions, skips, duplicate summaries, trailing stdout, and false success fail.
Stdout alone is interpreted; stderr and source files are recorded by digest. The JSON always sets `close_allowed`,
`attestation`, and `promotion` to false; passing a check does not discharge its
negative control or remaining work.

```sh
ruby tools/assurance_proposal_run.rb /path/from/refresh/github_issue_state.json 55 56 57
```

The path must point to a fresh snapshot produced by the `assurance_sync` refresh. The command prints per-command and per-criterion JSON and exits nonzero for
failed or unrun selected checks, or invalid scope. Run it on a clean commit; it writes no proposal,
ledger, signature, or evidence files.

Run these commands from the repository root in Bash with authenticated
GitHub CLI access. Keep the output private because it contains issue bodies
and historical evidence.

```bash
review=$(mktemp -d) &&
repo=$(gh repo view --json nameWithOwner --jq .nameWithOwner) &&
ruby tools/assurance_sync.rb refresh --repository "$repo" --snapshot "$review/issues.json" &&
ruby tools/assurance_scope_review.rb "$review/issues.json" --partial-58 > "$review/partial.json" &&
ruby tools/assurance_scope_review.rb "$review/issues.json" --migration-review > "$review/review.json" &&
ruby tools/assurance_migration_draft.rb "$review/issues.json" "$review/review.json" "$review/draft.json"
```

For local `rails_formal_run_evidence`, the checker reconstructs `command`
from the recorded `argv` using Ruby's `Shellwords.join`. Missing or conflicting
arguments fail with `invalid_execution_argv`, even for a signed record.
This consistency check does not replace a trusted runner signature.

The partial, selected-issue and migration reports include `checkout_head`
and `ledger_sha256` for the catalog, resolutions, criterion contracts and
audit findings. The reviewer checks both again before returning a report.
Compare those values and `snapshot_sha256` before using reports together.
The commit identifies HEAD and does not attest to a clean working tree.

For #84.G102, list the downstream checks affected by changes to prerequisite
issues. For example, after changes to #33, #36, #95 and #191, run

```bash
ruby tools/assurance_scope_review.rb "$review/issues.json" --recheck-dependents 33 36 95 191
```

Each target criterion appears once with the affected immediate prerequisites
that led to it. The planner follows current `depends_on` edges transitively,
including cycles. It omits unrelated criteria in the same issue. Check the
changed issues themselves separately. The plan covers declared dependencies
only and remains `not_run` until separate execution evidence is collected.

To run the offline G5 checks on the same private capture, keep the digest
from collection and pass both values to the test process.

```bash
pin=$(ruby -rdigest -e 'print Digest::SHA256.file(ARGV.fetch(0)).hexdigest' "$review/issues.json") &&
RF_G5_SNAPSHOT="$review/issues.json" RF_G5_SNAPSHOT_SHA256="$pin" ruby test/g_gate_sync_test.rb
```

The digest detects changes after collection. It does not authenticate the
source. The default input remains the checked-in snapshot. Both paths
require the current repository identity and a capture at most 168 hours
old. A fresh capture can still fail when the ledger is behind GitHub.

Use `partial.json` to locate stale evidence for the 58 tracked issues.
In `draft.json`, compare `previous` with `candidate`. Each candidate issue's
`dependencies` lists references from its criteria, blocking prerequisites
and conditional dependencies. Consult `blocking_dependencies` and the
work-item criteria separately to determine what blocks closure.
On reimport, the importer parses the snapshot again and checks each
pending request against its criterion, including the body ID, normalized
hash, dependencies and mandatory flag. A pending request must retain
`requires_independent_contract`. Its criterion must remain `not_run` with no
linked evidence. A resolved issue or verified audit verdict conflicts with
a pending request and stops the import.

For the review gate on #36, #37 and #38, run
`ruby test/review_36_37_38_test.rb -n /test_s1/ --seed 36` to exercise the
historical and recorded snapshots locally. The gate requires the original
four conditions, R1 through R5, G1 through G4 and S1. When comparing a catalog, it also
checks later conditions, revision, body hash, order, dependencies and
mandatory flags. Matching requirements alone do not verify execution or
authorize closure.

The draft resets decisions to open and checks to `not_run`. It does not
update the live ledger or authorize closure. Regenerate the review after
a checkout or ledger change.

## Contributing

We welcome contributions from Ruby developers, Rails maintainers, formal methods researchers, and anyone interested in making software easier to understand.

Particularly valuable contributions include:

- Real-world examples of ambiguous specifications
- Unsupported RSpec patterns
- Minimal reproducible counterexamples
- Additional Lean proofs
- Independent evaluations on existing Rails applications

See [CONTRIBUTING.md](CONTRIBUTING.md).

## License

[MIT](LICENSE)
