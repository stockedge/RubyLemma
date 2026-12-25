# Evaluation and architecture report (EVAL-01, EVAL-02, ARCH-01)

Date: 2026-12-10
Branch: `agent/ruby-eval`
Base: `main` at `252a482`

This report separates **executed and kernel-checked** results from **synthetic
fixtures** and **external studies**. It is not a claim that arbitrary Ruby,
Rails, gems, or databases are verified.

## Commands and observed results

| Command | Result |
|---|---|
| `ruby -w test/evaluation_and_architecture_test.rb` | 25 runs, 151 assertions, 0 failures, 0 errors, 0 skips |
| `ruby -w test/rubycore_feature_inventory_test.rb` | 12 runs, 68 assertions, 0 failures, 0 errors, 0 skips |
| `ruby -w test/comprehension_protocol_test.rb` | 5 runs, 24 assertions, 0 failures, 0 errors, 0 skips |
| `ruby tools/rubycore_feature_matrix.rb matrix --ruby C:/Ruby40-x64/bin/ruby.exe` | 27/27 supported features matched; 10/10 unsupported boundaries fail closed; status `measured` |
| `ruby tools/evaluate_neutral_matrix.rb --output external_evaluations/neutral_matrix` | 6/6 applications `valid`; all six categories; status `valid`; claims `general_success: false`, `known_counterexample_only: true` |
| `ruby tools/architecture.rb comprehension --study test/fixtures/comprehension/protocol_v1.json` | `external_required`; `no comprehension claim` |
| `ruby tools/architecture.rb bidirectional --rails --output external_evaluations/bidirectional_demo/report.json` | exit 0; all three cores `verified_bounded`; Action Pack boundary `passed` (Rails 8.0.5.2, 10 requests) |
| `ruby tools/architecture.rb end-to-end --spec test/fixtures/evaluation/bidirectional/paid_leave.json --chain paid_leave_ruby_import` | exit 0; `bounded_with_contracts`; compiler-free and compiler-backed paths `equivalent`; Lean `passed`; `new_kernel_theorem: false` |
| `ruby -w tools/architecture.rb report` | exit 0; compiler levels `linked`; overall `linked_with_contracts`; composition `conditional` |
| `ruby -w tools/architecture.rb evaluation --input test/fixtures/evaluation/neutral_apps.json` | exit 0; status `synthetic` (not executed evidence) |
| `ruby -w tools/architecture.rb evaluation --input ... --require-valid` | exit 3; a synthetic matrix never passes the strict gate |
| `ruby -w tools/architecture.rb bidirectional --no-lean --require-verified` | exit 3; a runtime match without Lean is not "verified" |
| `lake build` | Build completed successfully (239 jobs) after a transient first-pass failure |

## RubyCore feature inventory and Ruby 4 differential

`rails_formal/assurance/rubycore_feature_inventory.json` now has 27 supported
features and 10 explicitly unsupported boundaries (candidate denominator 37).
Each feature records grammar, semantics, proof, and measured status plus at
least one positive and one negative fixture. The matrix:

- checks every listed grammar node against the running CRuby's Prism tree;
- links every semantics entry to a vendored Lean module file;
- executes each fixture on CRuby 4.0.10 and RubyCore (`vendor/ruby-lean`);
- records timeouts and out-of-fuel runs as `blocked`, never as matched;
- reports an unexpected acceptance of an unsupported boundary as a failure.

Recorded result: 27/27 matched, 10/10 fail-closed boundaries, status `measured`;
see `external_evaluations/rubycore_ruby4_matrix/report.json`. Proof status stays
`unproved_against_mri` for the dynamic features: the differential is measured
behavior, not a general MRI semantics proof.

## EVAL-01: method matrix

`lib/rails_formal/evaluation_matrix.rb` schema 2 adds:

- six required categories: `authorization`, `calculation`, `approval`, `sync`,
  `billing`, `concurrency`;
- a translation axis (`without_translation` / `with_translation`) for every
  method (`normal`, `pbt`, `model`, `theorem`);
- repeated seeds (`repetitions`, one run per seed), tool version, artifact
  digest, holdout provenance, and source pin;
- defect, mutation-score, semantic-extraction-accuracy, coverage,
  false-positive, unknown, timeout, unsupported, and not-run reporting;
- `not_applicable` cells for methods that do not apply in a mode (for example,
  theorem proving without the translation);
- a separate `novel_defects` field and `claims.general_success = false`; a
  report whose only detections are known counterexamples is labeled as such and
  never treated as success.

Pinned neutral fixtures exist under `test/fixtures/evaluation/neutral/` for all
six categories, and `test/fixtures/evaluation/neutral_apps.json` pins each by
SHA-256. The hand-authored exemplar is still **synthetic**: the fixture report
is `synthetic`, not an executed multi-app evaluation.

An **executed** neutral matrix now exists at
`external_evaluations/neutral_matrix/` (see its README and `report.json`):

- six applications, two seeds, two repetitions, pinned sources and artifacts;
- `normal` and seeded `pbt` on CRuby 4 and on RubyCore;
- Z3 checks for the `model` cells and Lean kernel checks for the `theorem`
  cells;
- three textual mutants per fixture: normal killed 13/18, PBT killed 14/18;
- all six applications are `valid`; `claims.general_success` is `false` and
  `known_counterexample_only` is `true` because the detected "defects" are the
  injected mutants.

A real OSS multi-application matrix still requires running the methods on
pinned checkouts (for example the already documented OSEM revision
`88e51877fd10fe6c5c6818ecfaac07b315ec88de`) and recording artifacts.
The matrix records an OSS revision pin but explicitly reports
`remote_checkout_verified: false`; it does not clone or execute the checkout.

Status: **partial** — the measurement/reporting contract, neutral fixtures,
executed neutral mutation study, and four-method matrix exist; the multi-app
OSS execution and independent human comparison remain external.

## EVAL-02: bidirectional value

### Ruby → Lean calculation core

- Source: `import_examples/paid_leave.rb` + `.rbs`.
- Generated: `ImportedExamples/PaidLeave.lean`; hand-written business proofs:
  `ImportedExamples/PaidLeaveProofs.lean`.
- Executed by `tools/architecture.rb bidirectional`:
  - 13 runtime vectors agree between the original Ruby and the generated Ruby
    path (compiler-free vs compiler-backed);
  - 3 generated runtime-precondition vectors (negative total, negative cap,
    non-Integer total) are rejected with `ArgumentError` on the generated path;
  - 13 Lean vector goals are kernel-checked with `by decide`;
  - the reduced-spec proof file builds with `lake env lean`.
- The same spec exposes the guarantee scope: the Ruby→Lean import frontend is
  tested, the Core-to-Ruby AST step is proved, and the printer/runtime remain
  tested boundaries.

### Lean → Ruby authorization core at the Rails boundary

- Lean source: `Examples/Authorization.lean` (15 named theorems).
- Generated: `rails_example/app/verified/authorization.rb`; the generated header
  theorem list is linked back to the Lean declarations.
- Executed by the same command:
  - 19 runtime vectors agree between an independent compiler-free Ruby
    reference and the generated Ruby module (`Authorization.authorize` and
    `Authorization.authorize_leave`);
  - 4 runtime-precondition vectors (plain String role, non-Boolean `archived`,
    negative approval amount, negative employee id) are rejected during the
    generated boundary guard;
  - 19 Lean vector goals are kernel-checked, and the existing
    `Examples/Authorization.lean` proof file re-builds.
- `--rails` additionally executed
  `rails_example/test/action_pack_test.rb` under Rails/Action Pack 8.0.5.2:
  10 real controller requests passed while loading the generated authorization
  and paid-leave cores. The boundary result is recorded in
  `external_evaluations/bidirectional_demo/report.json` as
  `rails_boundary.status = passed`.

### Ruby → Lean parking helpers

- Source: `import_examples/policy_features.rb`.
- Reduced properties are proved over the imported definitions in
  `test/fixtures/evaluation/bidirectional/PolicyFeaturesBusinessSpec.lean`
  (`grace_period_is_free`, `charging_is_surcharged`, `voucher_excludes_overstay`).
- 9 Ruby vectors and 9 Lean vector goals agree.

### Guarantee scope and comparison

Each spec lists transformation, runtime, and dependency-contract status.
Unsupported Ruby constructs, arbitrary CRuby behavior, Rails controllers,
ActiveRecord, database engines, and dynamic metaprogramming remain
`unsupported`, `contract`, or `unverifiable`. They are never promoted to
`proved`.

Assurance levels are recorded as `S2` for the compiler-free differential path
and `S3` for the compiler-backed path (kernel-checked core plus tested
printer/runtime, conditional on the listed contracts). Human/agent
comprehension and defect-detection mutation studies are marked
`not_measured`; they are **not** inferred from artifact size or from these
vectors.

Status: **partial** — execution and proof value are demonstrated on neutral
cores, but the non-translation comprehension/defect-detection comparison study
remains external.

## ARCH-01: boundaries and composition

`FORMAL_BOUNDARIES.json` now declares seven explicit layers:

1. `evidence`
2. `common_ir`
3. `formal_spec`
4. `verification`
5. `compiler`
6. `implementation_replay`
7. `comprehension`

`ruby tools/architecture.rb report` checks every layer artifact and every
theorem name. The result is `linked_with_contracts`, not an unqualified
`proved`, because the evidence/compiler/replay layers are tested and the
comprehension layer is unverifiable.

Three composition chains are recorded:

| Chain | Status | Unproved assumptions |
|---|---|---|
| `authorization_lean_to_rails` | `conditional` | 5 |
| `paid_leave_ruby_import` | `conditional` | 3 |
| `leave_sql_refinement_contract` | `conditional` | 3 |

Each chain lists the theorem, evidence artifact, and assumption ledger for
every segment. `claim_is_new_theorem` is `false`: the report composes existing
declarations and assumptions; it does not create a new end-to-end Lean theorem.
A chain only becomes `declaration_linked` after a kernel-replay artifact is
present for every theorem segment.

The same reduced specs are checked through both routes:

- compiler-free differential/reference execution (recorded vectors);
- compiler-backed generated Ruby and/or Lean kernel checks.

Both routes are compared to the same expected decisions. A mismatch, missing
result, or undetected precondition turns the report into `mismatch`/`broken`;
Lean being unavailable makes it `conditional`/`incomplete`, never
`verified_bounded`.

The bounded end-to-end report at `external_evaluations/end_to_end/paid_leave.json`
joins the `paid_leave_ruby_import` chain with the executed dual path. Its status
is `bounded_with_contracts`; the compiler-free and compiler-backed paths are
`equivalent` on the same vectors, Lean `passed`, three unproved assumptions and
the Rails/DB/encoding unsupported boundaries remain explicit, and
`new_kernel_theorem` is `false`.

Status: **partial** — the boundaries, assumption composition, dual-path checks,
and bounded end-to-end composition are implemented; the composition is
declaration-linked rather than a new kernel-proved end-to-end theorem, and
unsupported Ruby/Gem/DB behavior remains contractual.

## Comprehension protocol (#43)

The protocol fixture `test/fixtures/comprehension/protocol_v1.json` defines the
metric set, counterbalanced order, prior-experience control, task-based review
procedure, negative-effect reporting, and the ban on proof-count/line-count
proxies. The design gate and the external-evidence wrapper are exercised by
`test/comprehension_protocol_test.rb` and recorded in
`external_evaluations/comprehension_protocol/`.

- design-only protocol → `external_required`, `no comprehension claim`;
- results-shaped fixture without human provenance → `insufficient_evidence`,
  even when the design gate accepts the numbers;
- claimed human study without consent/artifact or with a stale artifact →
  `insufficient_evidence`.

`SpecViews::ComprehensionGate` itself does not yet require that provenance; the
needed change is recorded in the README for the owning workstream. A real study
needs participants, consent, and ethics approval and remains external.

## Remaining gaps / external blockers

- Run the six-category matrix against real pinned OSS checkouts and record
  artifacts, mutation operators, holdouts, and repeated seeds. The neutral
  six-category matrix and its mutation study are executed; OSS multi-app
  execution remains external.
- Run an independent human/agent comprehension study. The neutral mutation
  study is executed, but human comprehension and the non-translation comparison
  study remain `not_measured`/external.
- A full kernel composition theorem (rather than a declaration/assumption
  ledger) would need a new Lean file adding the chain to the axiom gate.
- Generated Ruby printer, LeanRuntime guards, Rails controllers, ActiveRecord,
  and database engines remain tested/contract boundaries.
