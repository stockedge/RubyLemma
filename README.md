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

For boolean policy candidates, `tools/version_space_cegis.rb` can run a bounded witness-to-runtime feedback loop. It asks Z3 for a verified distinguishing input, executes the selected trusted Ruby method in an isolated subprocess, adds only the returned boolean as an observation, and resynthesizes. The report keeps candidate-space scope, source/input digests, runtime result hashes, and stop reasons. Opaque database constraints, assumptions, unsupported witness types, missing Z3, and budget exhaustion do not count as convergence. For example, `ruby tools/version_space_cegis.rb --allow-execution --spec test/fixtures/version_space/admin_policy.json --impl-file test/fixtures/version_space/admin_policy.rb --class AdminPolicy --method allowed?` discovers `admin=true, active=false` and removes the conjunction candidate based on the executed method result. A unique survivor remains a hypothesis over the supplied candidate set; the loop never approves a business norm.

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

```sh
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

### Run the neutral Rails consumer from a repository checkout

Install the locked bundle in `test/fixtures/rails_demo/neutral_rails_consumer`
first. Run this command from the repository root with the same Ruby.

```sh
ruby tools/rails_demo.rb --workspace ../private-demo --allow-execution --real-rails --format text
```

The command executes trusted local code in temporary copies. The neutral
consumer uses Rails, a test actor header, Rack requests and SQLite with a
fresh schema for each of 11 scenarios. The bundled `rails_example` still uses
its Ruby shim. Omitting `--real-rails` selects the lightweight driver for both.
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

```sh
rubylemma replay-leave --allow-execution ./my_policy.rb ./leave-evidence
```

Inspect `report.json`, the three suite logs and, when available,
`observations.json` in the output directory. The replay compares fixed
controls and generated Ruby decisions with Quint and Lean. For each valid
PBT call, a separate RSpec process receives only the arguments, runs the
supplied Ruby again and checks authorization and total usage. The `rspec`
summary in `observations.json` includes the input and target digests,
example counts and exit code. Each row preserves the RSpec result alongside
the PBT, Quint and Lean results in input order, including duplicates.
Missing RSpec dependencies prevent a complete run. For ordered effects use the separate command below.
Argument positions have Ruby tests only. The target revision is unknown
unless its committed Git blob matches the supplied bytes. Exit 0 means the
sample suites ran successfully. A failed or incomplete suite returns 1,
and usage or setup errors return 2. The independent expectation is pending
human approval. These logs provide local observations, not a signed
attestation or a proof of arbitrary application code.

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
allows another tenant's manager. In each case all three evaluations agree
on the wrong answer. The fixed controls expose both errors.

This check covers the decision in a test route. It does not exercise
authentication, persistent state or the complete set of native oracles.
The proposed controls still require human review.

#### Cross-check the leave decision with Rust (#36 U1)

From outside the checkout, use the installed Gem and a fresh directory:

```sh
rubylemma replay-native-leave --allow-execution ./native-leave
```

By default this runs the packaged neutral policy. To compare a trusted
single-file implementation of `Rf36NeutralPolicy.approve?` as well, run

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
The examples check authorization and the total usage limit.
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
and Lean run. The two shared errors must disagree with Rust. Changing
the Rust boundary in a temporary copy must also violate the exact-fit
control. Empty or malformed input and integers outside the signed 64-bit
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

The installed Gem includes the [spec advisor](.agents/skills/rubylemma-spec-advisor/SKILL.md).
Find its directory with
`ruby -e 'puts File.join(Gem::Specification.find_by_name("rubylemma").full_gem_path, ".agents/skills/rubylemma-spec-advisor")'`.
Copy the whole directory into your project's `.agents/skills/` and ask:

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
Planning runs no application tests. The four-method Rails sample still
requires the checkout and its dependencies (`ruby tools/verification_portfolio.rb request-run`).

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

### Replay the payment policy through Rails (#95 W95.3)

Run `ruby test/ml50_rails_payment_test.rb --seed 95` with Action Pack 8,
Active Record 8, sqlite3, Rack, Prism, Python 3 (`PYTHON_BIN`) and the checkout's Lean toolchain.
This test uses an in-process Rails route and API controller. It posts
all 3,008 role/amount pairs as JSON and compares the responses with both
the Python oracle and the executable Lean model in
`formal/ML50/DogfoodPolicy.lean`. Six invalid requests must return HTTP 422.

The runner records actual method calls with TracePoint and resolves their
source spans with Prism. Changing the existing neutral Rails fee service in
a temporary copy yields a witness at role 2, amount 375. The fee rises from
40 to 42 and net from 415 to 417. The model theorem
`ML50.DogfoodPolicy.correct` covers the Lean decision function. The Rails
comparison is finite. The fixture treats a quote as a pure calculation.
It seeds the #98 SQLite schema with duplicate join keys and a NULL, then
checks ordered rows and aggregates through the Active Record connection
and a separate read-only connection. A SQL trace and change count on the
writer catch even a rolled-back update. At (2, 375), both a committed
update and a rolled-back update leave the response unchanged. Only the
commit changes the observed SUM from 2 to 4. The trace covers this connection
during the requests. It cannot rule out effects on other connections,
external services or unrelated applications.

### Run the frozen Ruby consumer (#95 W95.2)

Use Ruby 4.0.10, Bundler 4.1.0 and Python 3. Set `PYTHON_BIN` and
`ML50_DOGFOOD_PYTHON` to your Python executable. The full suite also
uses the built `lean_ruby` and RubyCore executables. Put
`.lake/build/bin` on PATH and set `RUBYCORE_BIN` if needed.

```sh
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
the two isolated results. It is local evidence for the scalar policy.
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

The reference is cross-checked against Python, Rails and Lean by
`ruby test/ml50_rails_payment_test.rb` with `PYTHON_BIN` set to Python 3.

Run `ruby test/ml50_shared_fee_runtime_test.rb --name /751/` to check
the contract difference separately for all four roles. The full test
still runs all 3,008 input pairs.

For the separate Rust run (#95 W95.3, G102), set `RUSTC` if needed and run
`ruby test/ml50_shared_fee_runtime_test.rb --name /rust/`. Set
`ML50_RUST_FEE_REPORT` to a new private file to retain the source and
binary hashes, oracle, Ruby Fiddle and Python ctypes calls, and Rails
observations. Both Rust builds run against all 3,008 Rails inputs.
Changing `< 375` to `<= 375` in a temporary Rust source changes the
native fee from 40 to 42 only at 375 for each role. The Ruby quote
stays unchanged. Both builds reject 751 and UINT32_MAX without writing
the output and return status 2 for null in the Fiddle and ctypes probes.
This checks the neutral Rust cdylib on the local host. The dependency
replacement test covers C only. The Lean policy
theorem does not prove the compiled libraries or their memory safety.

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
and failure statuses. This covers the JDK foreign function API only.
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

### Check retries in the Rails sample

From a trusted checkout with Lean, the [Rails bundle](rails_example/DEPENDENCIES.md)
and Quint installed, set `QUINT_BIN` to the Quint executable and run:

    ruby tools/verification_portfolio.rb request-run --output request-report.json

The command uses disposable SQLite databases, runs an ordinary RSpec example
and 32 generated retry sequences, compares 160 HTTP and database observations
with Quint, and checks two Lean theorem types and their axioms. It checks
authorized sequential retries for one owner and key per scenario. It does
not prove concurrent behavior or equivalence of Rails and Lean. Check the
exit code and `ci.strict_exit_code`. A saved report cannot certify a new run.
The generic `plan` and `ci` commands treat JSON-only claims as unverified.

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
