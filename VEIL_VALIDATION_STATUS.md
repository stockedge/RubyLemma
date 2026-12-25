# 2026-12-06 レビュー指摘の追跡状況

- RubyLeanはrepo内の追跡対象snapshotとSHA-256 digestで固定し、CI checkout時に検証する。
- Rails APIは非String idempotency keyを400で拒否し、配列/hash/数値のrequest testを持つ。
- Quint AST bridgeは宣言の一意性・`def`/`action` qualifier、init state、step候補、run call sequenceを構造検査する。RSpec負例は承認分岐本文へ余分な代入を加える形に修正した。
- fixture seedのRails createはEffect observer内で実測し、Quint seed traceと全体比較する。
- CIはRails 8 Gemfile.lockのAction Packを使い、npm lockfileとGemfile.lockを利用する。
- Leanはfixtureを含むscenario effect historyとeffect列の一致を証明し、scenario checkerで各入力へ適用する。scenario-wide Lean theoremはfixture seed prefix（status=201、used=0）へRails operation observation列を連結し、Quint historyとの一致を証明する。2 specの全抽出scenarioへLean checkerを適用した。Rails実測effect traceとの意味同値は依然としてselected replayの実行比較であり、形式証明ではない。
- Veil縮約model、ActiveRecord rows、rollback abstract machineの間に意味保存/refinement定理はない。SQLite実測とabstract rollback theoremは別の証拠。
- 直近確認: `scripts/verify_all.sh` がRuby 3.4.13 + `RUBY_BIN` Ruby 4.0.10で全ローカルゲート成功。536 theorem / 3054 generated lemma監査、Rails 8 bundle、6つのQuint/Rails replay、Veil proof、rollback trace、RubyCore Level 3 hash-splat bridgeを含む。GitHub Actions hosted runは未実施。

# Quint Lean / Veil validation status

## Review follow-up (2026-12-06)

The current Veil proof is over a mechanically derived state projection that
removes history variables and the RSpec `run` declaration. It does not prove
refinement to the Rails controller or ActiveRecord database. `ApplicationWorld`
does not include audit rows, and its rollback model is separate from the
selected SQLite rollback trace test. The runtime trace is evidence for that
fixture and adapter only.

The Rails approve endpoint distinguishes an unknown request (404) from a
known request denied to the actor (403), so authenticated callers can infer
whether an ID exists. That is the sample's current API contract; deployments
that require ID hiding must change the response contract and its Quint/Rails
tests together.

The full local `scripts/verify_all.sh` gate passed on 2026-12-06 using Ruby
3.4.13 for the Rails bundle and Ruby 4.0.10 for the vendored RubyCore bridge.
This includes the Lean scenario status/used history theorem instantiated on all
extracted scenarios, Rails 8 RSpec and ActiveRecord tests, all six Quint-to-Rails
replays, Veil model checking and Lean proof audit, observed rollback trace
checking, and RubyCore hash-splat execution against CRuby. No hosted GitHub
Actions run was observed.

## What is available

The installed Quint CLI is 0.35.0. It includes the `quint verify --backend veil` path and its
Lean embedding. The shipped embedding pins Lean 4.35.0 and Veil commit
`57447722e7f25f06c75cff8735d10d41697afc14`; this is a separate toolchain from this repository's
Lean 4.36.0 toolchain.

## Current validation results (2026-12-04)

The user installed Veil successfully. `quint veil status` reports:

```text
ready $HOME/.quint/veil/workspace-1f711585ad60c8a2
```

The package's Lean workspace uses Lean 4.35.0, while this repository uses 4.36.0. Initial attempts
used the Quint module name `core`, which collides with Veil-generated `Function.Theory` field
notation. Renaming the module to `rails_core` fixed the generated Lean elaboration. The checked-in
proof model at `rails_example/quint/rails_core.qnt` now passes both exhaustive Veil model checking
and `quint verify --backend=veil --proofs=...`; its Lean proof file disables SMT trust before
loading the model. Four invariants are audited: balance, usage accounting, closed transactions,
and the requirement that an approved request has a row.

The generator represents the two modeled approvers and idempotency keys as separate scalar fields,
so the full module no longer uses function-valued maps. A direct default-embedding proof of that
module still fails in Lean lowering (`incorrect number of universe levels Array` and `Ord`); the
`smt := true` embedding avoids those types but exceeds Lean's recursion-depth limit while elaborating
the full module. Exhaustive exploration also does not finish because the full model retains unbounded
history lists; that attempt was stopped after about two minutes.

CI now derives a proof projection mechanically from the same generated Quint source: it removes only
history/log state variables, their assignment clauses, and the deterministic `run` test declaration.
It preserves the state variables and transition clauses used by approval, rejection, authorization,
request creation, idempotency, and the five invariants. Veil's `smt := true` embedding proves all five
invariants for that projection, with `veil.smt.trust` disabled and the standard-axiom audit enabled.
The unprojected module is independently typechecked and its RSpec `run` scenario is executed by
Quint; CI also replays the extracted scenario and counterexample traces through Rails. The Lean proof
does not cover the erased observation histories or establish equivalence to Rails, SQL, or database
isolation behavior. The projection is derived by deleting instrumentation from the generated model,
not by an independently verified refinement theorem.

An early Veil error from the colliding module name was:

```text
Invalid field `Theory`: The environment does not contain `Function.Theory`
the kernel declaration has metavariables `core.instLocalTheoryPropTrue`
```

That error is avoided by using a non-colliding module name. CI now has a separate Veil job that
installs the pinned Quint version and builds Veil, typechecks the history-bearing RSpec model, runs
the generalized five-invariant Lean proof for its state projection, and exhaustively checks and
kernel-audits the checked-in four-invariant scalar abstraction. The GitHub-hosted job has not yet
run in this workspace; the same proof script and scenario/replay commands pass locally, but hosted
CI remains pending.

## Local rerun with temporary clone (2026-12-05)

The existing 2.5 GB Veil workspace under the user's home directory was left
untouched. A copy-on-write clone was made under `/private/tmp` and selected
through `QUINT_HOME`, allowing Quint to write its generated cache and Lean build
artifacts within the writable temporary root. With that workspace, the following
checks completed locally:

- The RSpec-derived five-invariant proof projection: all five invariants proved,
  SMT trust disabled, 1,291 Lean jobs built, and the Lean proof audit passed.
- The checked-in scalar model: Quint typecheck passed, exhaustive Veil checking
  explored 8 states with no violation, and all four invariants passed the Lean
  proof audit with SMT trust disabled.
- The selected RSpec-to-Quint create/approve/retry scenario: Quint typecheck and
  scenario test passed, followed by a Rails/ActiveRecord replay with HTTP 200,
  usage 2, and the expected two audit events.

These local results do not change the stated proof boundary: the RSpec-derived
projection removes observation histories and is not connected to the full
Rails/SQL semantics by a refinement theorem. Hosted CI remains unobserved.

## Rerun with the installed user workspace (2026-12-05)

After the Lean proof additions, `mise exec ruby@3.4.13 -- bash
tools/verify_rspec_quint_proofs.sh` was rerun with Quint's default `QUINT_HOME`.
The five generated projection invariants again passed, Veil built 1,291 jobs,
and its Lean proof audit passed. This run wrote the generated proof cache under
`~/.quint/veil/workspace-1f711585ad60c8a2/Quint/Cache`; unlike the earlier
temporary-clone run, the existing user workspace was therefore updated. The
Lean proof audit also passed for the repository sources: 266 user theorems and
1,937 generated lemmas, with only the three listed standard axioms.

## Independent rerun after the RSpec helper report (2026-12-05)

From the repository root, the exact user-reported RSpec command completed with
6 examples and 0 failures. The root `.rspec` loads
`rails_example/spec/rails_helper.rb`; this resolves the earlier `initial`
NoMethodError caused by running without the DSL helper.

The full default Lean build completed all 185 jobs, and
`lake env lean test/verify_proofs.lean` audited 266 user-written theorems plus
1,937 compiler-generated lemmas with only `[propext, Classical.choice,
Quot.sound]`. The five-invariant RSpec projection proof was also rerun with
`QUINT_HOME` pointed to the writable temporary clone; Veil proved all five
invariants with SMT trust disabled and built 1,291 jobs.

At the time of this rerun, the interleaved whole-prefix state correspondence
was still unfinished. It was completed in the later section below. Hosted CI
has not been observed.

## Mixed-prefix semantic simulation completed locally (2026-12-05)

`Rails/ScenarioIR.lean` now proves
`checkedScenario_executeActions_semanticRun_correspondence` for arbitrary
create, approval, and expectation interleavings, then derives
`checkedScenario_full_execution_semanticRun_correspondence` from canonical
fixture initialization for every successful full Rails Lean execution. This
closes the former gap in composing semantic usage/approval state with accepted
rows, rejected IDs, and checked chronology. The theorem is conditional on
successful `executeActions`; it does not prove Ruby-emitted Quint action bodies
or the actual Rails/SQL implementation equivalent to this Lean model.

After this addition, `lake build --wfail` passed all 185 jobs and
`lake env lean test/verify_proofs.lean` passed: 270 user-written theorems plus
1,941 compiler-generated lemmas use only `[propext, Classical.choice,
Quot.sound]`. `git diff --check` and the `sorry`/`admit` scan of
`Rails/ScenarioIR.lean` also passed. Hosted CI is still unobserved.

The Rails source RSpec command passed with 6 examples and 0 failures;
`test/rspec_to_quint_test.rb` passed 30 tests / 282 assertions. The generated
five-invariant RSpec Quint proof projection passed again under the temporary
Veil home, with SMT trust disabled and all 1,291 Lean build jobs successful.
`lake test` also exited successfully for all registered Lean test targets.

## All source-example proof projections (2026-12-05)

The proof script was run separately for all six checked-in RSpec examples:
two approval-only scenarios and four Rails create/approval scenarios. Each
generated projection passed Quint typechecking and Veil proved all five
invariants with SMT trust disabled. The CI workflow now runs those same six
proof invocations instead of proving only the representative mixed Rails
scenario. These remain proofs of per-example projected models; they do not
prove the projection preserves erased histories or that generated full Quint
actions refine the Rails/SQL implementation. Hosted CI has not yet run.

## Joint action state/effect theorems (2026-12-05)

`Rails/QuintCorrespondence.lean` now adds
`fixed_policy_application_approval_contract_matches_template_action` and
`fixed_policy_application_create_contract_matches_template_action`. They pair
the finite Rails app state/status projection with the ordered abstract effect
labels selected by the corresponding generated Quint approval/create branch.
They depend on finite actor, balanced state, positive request, existing-row
and checked key/ID consistency premises as applicable. The full Lean build
passed all 185 jobs; the standard-axiom audit passed for 272 user theorems and
1,941 compiler-generated lemmas. This connects the Lean transition and effect
models; it still does not parse emitted action bodies or prove their history
assignments or SQL behavior.

While extending the create theorem, the effect flags initially treated
`hasKey` as “a row already exists for this key.” The source subset instead
requires every create request to carry a key; row replay is represented by the
separate `replay` flag. That mismatch dropped the `request_read` label from a
fresh keyed rejection. The theorem now fixes `hasKey = true` for admitted
creates, so its rejection branch includes the lookup and agrees with the
generated helper's effect trace.

After correction, `lake build --wfail` passed 185 jobs and the axiom audit
passed for 272 user theorems plus 1,941 generated lemmas. The converter suite
passed 31 runs / 339 assertions. The generated over-balance create scenario
typechecked, passed its Quint test, and replayed twice through Rails/ActiveRecord
with status 422 and the expected `request_read` event.

## Finite runtime collection equality correction (2026-12-05)

Review of `Rails/QuintAst.lean` found that the raw AST interpreter previously
returned `false` for every collection equality, even though Quint sequence
equality is ordered and Quint set equality is extensional. The admitted Rails
state represents sets and histories as collections of scalar identifiers,
statuses, strings, and counters. The interpreter now compares those scalar
sequences in order, compares scalar sets by membership in both directions, and
returns `none` for collection operations over nested collection values outside
that finite representation. This prevents unsupported nested values from
being silently assigned a false equality result.

Kernel-checked theorems cover order-insensitive finite set equality, ordered
sequence equality, set equality through the `eq` operation, and explicit
rejection of nested collection operations. `lake build --wfail` passed all 188
jobs. A further theorem states that any successful `eq` operation returns a
Boolean value. Conditional expressions now reject nested collection values in
either branch instead of allowing them to escape the finite representation.
The finite-value subset lemmas also establish that appending a scalar and
unioning flat scalar sets preserve the element-domain predicate. The proof
audit now passes for 365 user theorems and 2,473 generated lemmas,
using only `[propext, Classical.choice, Quot.sound]`. The complete local
`scripts/verify_all.sh` run passed, including the 6-example RSpec-to-Quint
conversion suite, all Rails replays, Quint typechecking, 8-state exploration,
and Lean proofs of the four checked-in invariants.

This corrects the interpreter's finite scalar collection semantics; it is not
a proof that the interpreter implements all Quint collection values. Nested
collections remain outside the admitted runtime domain. The previously stated
gaps between emitted full Quint AST execution, the Rails/SQL implementation,
and the finite abstraction/refinement theorem remain open. Hosted CI has not
been observed.

## Proof-relevant accepted-AST contracts (2026-12-05)

`Rails/QuintAst.lean` now packages the accepted leaf AST checks into
`LeafAstContractEvidence`: supported decoding, exact guard lists, exact
business and history assignment projections, and the fact that all discovered
writes name modeled state. `test/quint_ast_bridge_check.lean` constructs this
evidence from the same Boolean gates before interpreting representative leaf
actions. The converter regression suite, including malformed-AST mutations,
passed 37 tests / 411 assertions; `lake env lean test/verify_proofs.lean`
passed for 365 user theorems and 2,473 generated lemmas.

## Total assignment extraction and runtime write-frame proof (2026-12-05)

The old static `rawAssignments` used `partial def`, while runtime write
validation used a separate fuel-bounded target extractor. Static and runtime
checks could therefore not be related by kernel reduction. `rawAssignments`
is now a total structurally recursive extractor with the same 4096 expression
fuel bound as the JSON decoder; argument-list width is traversed structurally
without consuming expression-depth fuel. Runtime write validation derives its
allowed target names directly from this same total assignment list.

New Lean theorems establish that every successful `evalRawAction` update has a
matching assignment in `rawAssignments`, and that when a parsed leaf action
has `LeafAstContractEvidence`, every update from a successful action run names
a modeled state field. The bridge constructs this evidence before interpreting
the parsed AST. The full build passed 188 jobs; the axiom audit passed for 365
user theorems and 2,473 generated lemmas with only standard axioms. The AST
mutation regression suite passed 37 tests / 411 assertions.

This closes the mismatch between static and runtime write-target extraction.
The assignment-list value semantics are now proved for literal `actionAll`
lists, including the post-state value of each assigned field. The remaining
gap is lifting that theorem through guarded/nested leaf control flow and
deriving its per-branch values from `LeafAstContractEvidence`, then connecting
the resulting AST transition to Ruby/Rails/SQL behavior.

## AST bridge wiring and claim-boundary audit (2026-12-05)

The reusable `tools/verify_rspec_quint.sh` pipeline now parses every emitted scenario
module to Quint JSON and runs `test/quint_ast_bridge_check.lean` before Quint typechecking,
scenario execution, or Rails replay. The six scenario runs in `scripts/verify_all.sh` therefore
check the generated `approve`/`createRequest` dispatchers and leaf AST guards, business writes,
history writes, modeled-field frame, plus representative parsed-AST executions. Mutation tests
also reject changed dispatchers, business assignments, history assignments, effects, malformed
assignments, unknown writes, unsupported AST nodes/opcodes, and changed guards. This is an
executable bridge gate over each generated AST; it is not a Lean theorem proving Ruby's emitter
correct for all inputs.

`tools/verify_rails_effects.rb` now reports `static_subset_and_typecheck_only`. The Rails
notification adapter and RSpec helper describe their output as observed SQL traces compared to
Lean's abstract trace. This wording reflects the formal boundary: Lean proves properties of its
finite transition/effect model; Rails integration tests observe selected ActiveRecord SQL traces.
Neither establishes equivalence for arbitrary Rails callbacks, transaction rollback, external
side effects, concurrency, or database isolation.

The regenerated local full gate passed after this wiring: Lean build (188 jobs), standard-axiom
audit (365 user theorems and 2,473 generated lemmas), importer and differential suites, 37
RSpec-to-Quint tests / 411 assertions, six generated Quint AST bridge checks, Quint exploration
and proof checks, Rails/ActiveRecord RSpec and replay tests, and the RubyCore 4.0.10 bridge.
`git diff --check` is checked separately after documentation changes. Hosted CI remains unobserved.

### Requirement-level proof status

| Property | Evidence now available | Status / remaining gap |
| --- | --- | --- |
| Bounded AST decoding | Total fuel-bounded Lean decoder; malformed and unknown forms return `none`; converter integration mutation tests | Proved for the decoder. This does not prove all Ruby RSpec source forms are parsed or rejected by Ruby code. |
| RSpec source conversion domain | Prism-backed Ruby parser validates literal arguments, fields, ID/key bounds, ordering, and rejects unsupported constructs; converter tests include malformed/mutated inputs | Runtime-tested for the finite DSL. Ruby parser/emitter code is outside Lean's kernel; there is no theorem for all possible byte strings. |
| Exact finite action shape | Lean checks generated Quint AST dispatchers, guard order, business/history assignment projections and modeled targets; invoked for every checked-in scenario | Verified per generated fixture. No universal theorem relates the Ruby implementation of `emit_quint` to these AST predicates for every input. |
| Runtime update framing and value semantics | Lean proves successful raw actions write only extracted/modeled targets; successful arbitrary-length literal `actionAll` assignment lists evaluate each RHS in the common pre-state and leave each assigned field with that value; `rawAssignmentListTree_success_path_correspondence` lifts this to arbitrary finite binary `ite` trees with assignment-list leaves, and `rawAssignmentListTree_success_leaf_assignments_observed` proves each selected RHS is readable in the resulting state | Proved for the explicit `RawAssignmentListTree` grammar with `tree.height + 2 < fuel`. `acceptedLeafAction_tree_execution_path_writes_match` joins its selected target list to `LeafAstContractEvidence.pathWritesMatch` when an explicit tree representation witness and matching fixed decoder/runtime fuel are supplied. Deriving that representation witness from accepted syntax remains open. |
| Ruby/Rails ↔ Quint observations/effects | Lean finite-model correspondence for selected create/approve cases; Rails observed SQL traces compare in integration tests | Selected contract correspondence plus testing only. No theorem for actual controller/ActiveRecord/SQL executions. |
| Transaction behavior | Lean generic store machine proves commit/rollback results; Rails injects a failure after three real writes and checks the captured ordered trace and restored SQLite rows | Proved for the generic store abstraction and observed for one Rails failure path. No theorem connects ActiveRecord/SQL writes to the abstract store; callbacks, isolation, and adapter-wide behavior remain outside the proof. |
| Proof projection | Six generated fixtures pass Lean action/invariant reconstruction, retained state-type comparison, history-to-count typing, and six Veil invariants | Per-output structural validation only. A general semantic projection/refinement theorem is absent; effect/history contents are erased from the proof projection. |
| Finite abstraction | `Rails/ScenarioIR.lean` proves every successful finite scenario execution from its canonical fixture state remains related to the state-returning semantic evaluator, including usage, approvals, accepted idempotency-key rows, rejected IDs, and balance; separate theorems relate application transitions to Quint template actions | Proved for the checked finite scenario IR and modeled application state. No theorem refines arbitrary Rails/SQL executions or the entire generated history-bearing Quint state into this abstraction. |
| Reproducibility | Seeded differential tests, sync/diff checks, converter structure tests | No Lean proof that Ruby/Quint generation is deterministic for every accepted input, nor proof that toolchain versions/configuration are irrelevant. |

The converter regression suite now also runs each of `json`, `quint`, and
`proof-quint` twice in fresh Ruby processes and compares the resulting bytes.
This concrete sample reproducibility test passed (1 test / 9 assertions); it
does not quantify over every accepted RSpec file or replace the missing
determinism proof.

## History-count projection simulation (2026-12-05)

`Rails/QuintCorrespondence.lean` now defines full approval/create history events,
their list-valued history transition, and the corresponding operation-only
counter transition. `projectQuintHistory_run_is_count_run` proves for every
initial history and every finite event sequence that projecting the final full
history to field lengths equals running the matching counter transitions.
`full_history_alignment_after_any_event_trace` derives the alignment invariant
for all finite traces from empty history. The proof is kernel checked and the
full Lean build passed all 188 jobs; the axiom audit passed for 368 user-written
theorems and 2,493 generated lemmas with only the standard allowlist.

This proves preservation for the formal `QuintHistory`/count abstraction. It
does not prove the Ruby `emit_proof_quint` regex transformation implements this
projection for every generated Quint source, and it does not establish that
erasing effect values preserves the Rails/SQL semantics or the full Quint
transition system. The end-to-end projection refinement obligation remains
open.

## Verification rerun and evaluator update uniqueness (2026-12-05)

`Rails/QuintAst.lean` now proves `runtimeUpdatesUnique_of_pairwise_fields`:
for any runtime update list whose target fields are pairwise distinct, the
evaluator's duplicate-target gate succeeds. It also proves pairwise-distinct
full and projected update targets from distinct history fields and the
supported history/counter pairing. A structural lemma for the total static
assignment extractor proves every generated `actionAll` append target occurs
in its extracted assignments. `finite_history_append_batch_actionAll_simulation`
now derives all four evaluator gates internally; callers only provide the
pre-state relation, supported/present history fields, scalar term premises,
and pairwise-distinct history fields.

The exact command reported by the user, run from the repository root with Ruby
3.4.13, passed the checked-in six Rails RSpec examples. The shared runner
`mise exec ruby@3.4.13 -- env RUBY_BIN=.../ruby/4.0.10/bin/ruby
scripts/verify_all.sh` then passed all local gates: Lean build and standard
axiom audit (406 user theorems and 2,616 generated lemmas), Ruby/Lean importer
and differential checks, 39 RSpec-to-Quint tests / 433 assertions, all six
Quint AST/proof/replay scenarios, exhaustive 8-state Quint exploration, four
Veil invariants, Rails/ActiveRecord tests, RubyCore bridge checks, and
unsupported-syntax rejection. This is local CI coverage; hosted GitHub Actions
has not been observed.

The reported `NoMethodError: undefined method 'initial'` did not reproduce in
the latest workspace state. The exact command now completes with 6 examples / 0
failures. The specs call `initial(total: ..., request_days: ...)`, and
`rails_helper.rb` defines the DSL method. The root `.rspec` loads that helper;
CI and `verify_all.sh` also pass an explicit `--require`. The captured failure
is consistent with an invocation that did not load the helper, rather than a
Quint/Lean counterexample.

This audit keeps the original goal active: multiple requested general properties remain unproved.

## Latest full local verification (2026-12-05)

The latest `RUBY_BIN=$HOME/.local/share/mise/installs/ruby/4.0.10/bin/ruby ./scripts/verify_all.sh` run completed with exit code 0. It rebuilt Lean with `--wfail` (194 jobs), audited 435 user theorems plus 2,711 generated lemmas against the standard-axiom allowlist, passed the Ruby/Lean importer (5,014 assertions; 4,793 agreeing vectors) and differential/security suite (23,596 assertions; 2,233 fixed and 2,700 seeded vectors), Rails integration (348 assertions), the 39-case RSpec-to-Quint suite (433 assertions), all six Quint-generated scenario tests and Rails replays, Quint typechecking, an 8-state Veil check, the generated Lean proof audit, and the RubyCore bridge gates. The direct RSpec command with Ruby 3.4.13 also passed 6 examples / 0 failures.

These are local equivalents of the checked-in workflow commands; no hosted GitHub Actions run was observed. They do not close the requirements-table gaps: the Ruby parser/emitter is not kernel-verified; generated leaf AST contracts are checked structurally but full evaluation is not proved equivalent to ActiveRecord; rollback correspondence is a selected runtime trace plus a generic Lean store proof, not a database refinement theorem; no general concrete-to-finite Quint refinement or universal determinism theorem has been established. The active proof effort must continue against those obligations rather than treating a green local gate as proof of the full objective.

The current gap between leaf AST checking and formal execution is narrower than a
missing transition model: `evalRawAction` is a Lean interpreter, successful
updates are proved to target extracted assignments, and the append-only history
fragment has a multi-step evaluator simulation. `test/quint_ast_bridge_check.lean`
also executes all admitted leaf names on representative environments and
compares status, usage, history, and effect labels. What remains missing is a
general theorem deriving the expected business/effect transition from accepted
AST contract evidence for every admitted environment and selected branch; the
representative executable checks are not a substitute for that theorem.

The source rejection boundary now has regressions for invalid UTF-8 (both an
invalid first byte and an invalid byte inside an RSpec declaration) and a NUL
byte. The converter CLI rejects all three with diagnostics and no output. A
seeded 128-input arbitrary-byte probe also found no unexpected exceptions. The
RSpec-to-Quint suite passed after these additions: 41 runs / 451 assertions.
These tests exercise malformed byte handling but do not replace a Lean proof
of the Prism/Ruby frontend's behavior for every possible byte sequence.

## Raw action post-state update theorem (2026-12-05)

`Rails/QuintAst.lean` now proves that applying any finite update list with
unique field targets leaves each listed field holding the value in its update
pair. This covers the interpreter's fold-based implementation of simultaneous
`actionAll` updates: the first matching write cannot be overwritten by a later
write because the uniqueness invariant excludes duplicate targets. A companion
theorem packages a successful `evalRawAction` result into a successful
`runRawAction` and the corresponding post-state lookup.

`lake build --wfail` passed all 194 jobs. The standard-axiom audit passed for
438 user theorems and 2,711 generated lemmas, with only
`[propext, Classical.choice, Quot.sound]`. This is a generic evaluator
post-state lemma; deriving update uniqueness and expected update values for
every accepted generated leaf AST and every admitted finite environment is
still required before it establishes full Rails/Quint branch correspondence.

## Successful evaluator batches imply unique write targets (2026-12-05)

The `evalRawAction` boundary now checks both target membership in the static
assignment extraction and `runtimeUpdatesUnique`. Therefore the kernel proves
`evalRawAction_success_unique` for every successfully evaluated action
expression, not only direct `actionAll` forms. The post-state lookup theorem
now derives its uniqueness condition from that success premise. The stricter
gate agrees with Quint's simultaneous assignment semantics and explicitly
rejects any duplicate-target batch that reaches the outer evaluator.

The complete Lean build passed all 194 jobs, and the standard-axiom audit
passed for 439 user theorems plus 2,711 generated lemmas with only the standard
allowlist. After this runtime-gate change, `scripts/verify_all.sh` passed all
local gates: Ruby/Lean importer and differential/security suites, 41
RSpec-to-Quint tests / 451 assertions, six Quint scenario conversions and
Rails replays, Quint typecheck and Veil proof checks, Rails/ActiveRecord RSpec
and rollback trace checking, Action Pack tests, and RubyCore bridge checks.
The accepted AST to branch-specific Rails/SQL value correspondence remains an
open theorem obligation; hosted GitHub Actions has not been observed.

## Generated proof-projection AST reconstruction gate (2026-12-05)

`Rails/QuintAst.lean` now contains a total, fuel-bounded structural projection
for the supported history-bearing action ASTs. It removes effect-trace writes,
maps operation-history appends to their integer counters, maps `length(history)`
to the corresponding counter, and rejects unsupported history assignment
shapes. Runtime Lean predicates compare the reconstructed action expressions,
invariant expression, and projected state declarations with Quint-parsed ASTs.
The accompanying soundness lemmas extract exact AST equalities from successful
checks.

`tools/verify_rspec_quint_proofs.sh` runs Quint parsing and this Lean contract
check on each generated full/proof model before asking Veil to prove the
projection invariants. A Minitest mutation changes a counter increment from 1
to 2 and another changes the projected `used` variable from `int` to `str`;
both are rejected. A total fuel-bounded Lean decoder now compares all retained
state variable types: business types must remain identical, each history must
map to an integer count, and `effectTrace` must be absent. The mutation test
passed (1 test / 13 assertions). The updated axiom audit passed for 371
user-written theorems and 2,561 generated lemmas, using only
`[propext, Classical.choice, Quot.sound]`; `git diff --check` passed.

All six CI proof-projection invocations were rerun locally with this stronger
type contract. For every approval-only and Rails create/approval scenario, the
Lean AST contract passed and Veil proved all six invariants, including
`observation_histories_aligned`; the final script exited 0. The earlier full
local gate also exited 0, with the checked-in model exploring 8 states and its
four invariants passing Veil's kernel-checked proof audit.

This improves per-output evidence: the actual generated projection ASTs in the
checked-in fixtures are structurally reconstructed and compared, including
all retained variable types. The general semantic projection/refinement
theorem is still absent: this is not a theorem that the Ruby text emitter or
Quint parser is correct for all accepted inputs, and it does not establish
value-level transition simulation between Rails, the full Quint AST
interpreter, and the proof projection. The finite abstraction/refinement
obligation and a universal generation determinism proof remain open. Hosted CI
has not been observed.

## Collection denotation and projection-value lemmas (2026-12-05)

Extending the AST check to its finite evaluator exposed two semantic gaps.
First, `length` and `size` were accepted by the decoder but not implemented by
`evalRawOperation`; scalar sequences and sets now evaluate those operations.
Second, a Quint set is represented as a list internally, so returning the list
length for `size` counted duplicate elements incorrectly. `runtimeSetCardinality`
now counts distinct scalar members, and a kernel-checked example confirms
duplicate entries do not increase the cardinality.

Lean proves that a history sequence's `length` evaluates to its related integer
counter, that the AST projection maps this expression to that counter, that a
history append projects structurally to a counter increment, and that the
source append and projected addition evaluate to a sequence and integer whose
length/count both increase by one. It also proves length-after-append and
size-of-union behavior for the flat scalar domain. The complete build passed
188 jobs; the standard-axiom audit passed for 382 user theorems and 2,601
generated lemmas with only `[propext, Classical.choice, Quot.sound]`. The
RSpec-to-Quint suite passed 39 runs / 433 assertions. The mixed Rails
create/approve/retry proof pipeline passed AST reconstruction and all six
Veil invariants (1,291 Lean jobs, SMT trust disabled).

The evaluator still deliberately rejects nested collection operations, and
these lemmas cover the supported expression patterns rather than establishing
a whole-program semantic refinement from arbitrary Rails/SQL behavior to the
Quint proof projection. The full abstraction/refinement theorem, universal
emitter correctness, and universal determinism remain open.

## One-field history/count transition simulation (2026-12-05)

`Rails/QuintAst.lean` now defines `runtimeHistoryCounterRelatedAt` and proves
`finite_history_counter_projection_step`. For a scalar history sequence in a
finite one-field environment, the theorem combines four facts: the structural
projection rewrites the append assignment to a counter increment; the raw
term evaluator returns the appended sequence and incremented natural number;
and applying those updates yields environments related by
`history.length = counter`. The proof audits the updated `applyRuntimeUpdates`
implementation, not only the mathematical list-length functions.

The complete Lean build passed 188 jobs and the standard-axiom audit passed
for 384 user-written theorems and 2,601 generated lemmas with only
`[propext, Classical.choice, Quot.sound]`. The projection mutation test passed
(1 run / 13 assertions), and `git diff --check` passed.

At the time this first result was added, only the one-field local simulation
had been proved. The later sections record the subsequent multi-field and
arbitrary-length state-relation proofs.

This is a one-field local simulation with a canonical single-field initial
environment. It does not prove preservation for the full `actionAll` update
set, arbitrary additional Rails state, effect traces, or the actual SQL
implementation. Those remain necessary to establish the requested general
finite abstraction/refinement theorem.

## Finite history/count relation preservation (2026-12-05)

The environment relation now generalizes from one pair to a finite list of
history/counter pairs. `runtimeLookup_runtimeSet_of_present` proves that
setting an already-present key makes lookup return the new value; the existing
frame theorem proves unrelated keys are preserved. `historyCounterPairs` uses
the supported history vocabulary, and Lean proves that appending the same
`"Count"` suffix is injective. From this, `historyCounterPairs_unique_at`
shows each selected field has exactly its corresponding counter among the
supported pairs.

`historyCounterPairs_append_update` proves that appending to any selected
history and incrementing its counter preserves the relation for every pair in
the supported vocabulary, given a related pre-state and the current history
list. This handles unaffected pairs through the frame theorem. The complete
Lean build passed 188 jobs; the standard-axiom audit passed for 392 user
theorems and 2,602 generated lemmas with only
`[propext, Classical.choice, Quot.sound]`. Rails RSpec passed 6 examples / 0
failures, and `git diff --check` passed.

This remains a local state-update result. At this point in the work, the term
evaluator and projection simulation theorem covered a single append assignment;
later sections extend the evaluator and update relation to arbitrary finite
lists under explicit premises. General conditional/failure correspondence,
effects, and Rails/SQL transaction refinement remain unproved.

## Two-field `actionAll` history simulation (2026-12-05)

The proof now connects the projection, evaluator, and state invariant for a
two-assignment `actionAll`. `project_actionAll_two_history_appends` proves
that two distinct supported history appends project to their two counter
increments. `evalRawAction_actionAll_two_assignments` proves that the finite
evaluator evaluates both right-hand sides in the same pre-state, rejects
duplicate targets, and returns the ordered update list. The combined
`runtime_actionAll_two_history_appends_preserve` theorem composes those facts
with `applyRuntimeUpdates` and the multi-pair state relation, showing that both
selected histories and every other supported history/count pair remain
related after the transition.

Verification passed: full Lean build (188 jobs), standard-axiom audit (395
user-written theorems and 2,610 generated lemmas; only
`[propext, Classical.choice, Quot.sound]`), and projection mutation test (1
run / 13 assertions). This remains a two-assignment theorem with explicit
successful term-evaluation premises. General `actionAll` lists, conditional
branches/failure correspondence, effect traces, and Rails/SQL transaction
refinement remain unproved.

## Arbitrary-length assignment evaluation and append batches (2026-12-05)

`evalRawActionCore_actionAll_assignment_list` now handles an arbitrary finite
list of assignments. `RuntimeAssignmentsEvaluate` records the per-assignment
target correspondence and successful right-hand-side evaluation in the common
pre-state. Given a unique update list, the evaluator returns that ordered list;
`evalRawAction_actionAll_assignment_list` additionally takes the explicit
assignment-target guard used by `evalRawAction`.

Separately, `applyRuntimeHistoryAppendBatch_preserves_relation` proves by
induction that applying any finite list of pairwise-distinct history appends
preserves the relation for every supported history/counter pair. Each append
must be a supported pair and its recorded sequence must match the full
pre-state. This proof composes the single-pair update theorem with the frame
property for later append fields.

The full Lean build passed 188 jobs; the standard-axiom audit passed for 400
user-written theorems and 2,616 generated lemmas with only
`[propext, Classical.choice, Quot.sound]`. The projection mutation test passed
(1 run / 13 assertions). The arbitrary-length AST projection and derivation of
successful full/proof-side term evaluations from scalar append premises are
completed in the following section. Conditional/failure behavior and Rails/SQL
refinement remain open.

## Arbitrary-length history `actionAll` simulation (2026-12-05)

`projectProofExprFuel_history_append_batch` proves the transformer maps any
finite list of supported history append assignments to the corresponding
counter increments. `runtimeHistoryAppendBatch_evaluation_relations` derives
the general assignment-evaluator premises from the concrete pre-state relation,
successful scalar item evaluation, and scalar sequence conditions.

These results are composed in `finite_history_append_batch_actionAll_simulation`:
the arbitrary-length source action projects to the proof action; both actions
evaluate to their ordered update lists; and applying those lists preserves the
relation for every supported history/counter pair. Preconditions are explicit:
the starting states satisfy the relation, each history field is present and
has a scalar sequence, append terms evaluate, fields are pairwise distinct,
both output lists are unique, and the static assignment-target guards pass.
The last two evaluator guards are still premises; a structural proof that they
always hold for generated append batches is not yet established.

The full Lean build passed with `--wfail` (188 jobs). The standard-axiom audit
passed for 412 user-written theorems and 2,620 generated lemmas with only
`[propext, Classical.choice, Quot.sound]`; the projection mutation test passed
(1 run / 13 assertions), and `git diff --check` passed. This finite history
simulation does not prove Rails/SQL transaction refinement, effect traces,
conditional failure correspondence, unrestricted Ruby semantics, or
reproducible artifact generation.

The `actionAll` theorem now derives both duplicate-target checks and both
source/proof assignment-target checks structurally. Its remaining conditions
are semantic input conditions for the finite history abstraction, rather than
the evaluator's internal acceptance gates.

`FiniteHistoryAppendChain` now composes these checked batch transitions over
any finite number of steps. `finite_history_append_chain_preserves_relation`
proves that if the full/projection history-counter relation holds initially,
then it holds after every batch in the chain. Each batch carries explicit
premises that its fields are supported and present, item expressions evaluate
in that step's source pre-state to scalar values, and that the source
`actionAll` was accepted by the runtime. A new theorem extracts pairwise
distinct source fields from that successful evaluation's internal
`runtimeUpdatesUnique` gate; callers no longer assume distinctness separately.
The source-success premise also implies the projected counter action succeeds
and yields a related post-state. This is a multi-step simulation for the finite append-only
instrumentation fragment; it does not yet establish that every branch/action
emitted for an RSpec scenario decomposes into such a chain, nor cover resets,
business-state updates, failures, or SQL effects.

The updated action theorem rebuilt all 188 Lean jobs and passed the standard
axiom audit for 412 user-written theorems plus 2,620 generated lemmas. The
six Rails RSpec examples passed again (6 examples / 0 failures); `git diff
--check` passed. The earlier full local verification run covered all six
Quint-generated scenarios and Veil invariants before this theorem-only
strengthening. Hosted CI remains unobserved, and the broader Rails/SQL,
failure-path, finite-abstraction, and reproducible-emitter obligations listed
in the requirement table remain open.

## Modeled failure atomicity (2026-12-05)

The approval model now proves `non_ok_approval_preserves_state`, and the
application layer lifts it to `non_ok_approval_preserves_application_state`.
Forbidden, balance-rejected, and missing-row approval outcomes preserve the
modeled rows, used-day count, and approved-ID set. Request creation proves
`non_created_create_preserves_state`; the application-level theorem lifts this
to replay, conflict, policy rejection, and forbidden outcomes preserving the
request rows and owner usage. These are kernel proofs about the finite model.

The term “atomicity” here concerns the modeled business state only. A
balance-rejected approval in the actual controller deliberately inserts a
`leave_approval_rejected` audit row inside the transaction and commits it; the
Lean effect trace includes that `audit_insert`. Therefore the persisted audit
log changes even though the business state is preserved. The business-effect
contract still excludes rollback events from its allowed alphabet. A separate
rollback regression was added later: it injects an exception into one real
ActiveRecord request, records the SQL event sequence, checks that the three
selected writes were undone, and validates the event classes and rollback
result with `LeanRuby.Effect.RailsTrace`. This is selected runtime evidence plus
a generic store-machine proof, not a universal ActiveRecord/SQL refinement.
Callbacks, external side effects, and database isolation remain outside the
proved contract.

The complete 188-job Lean build and standard-axiom audit passed after these
failure theorems: 416 user-written theorems and 2,623 generated lemmas use only
`[propext, Classical.choice, Quot.sound]`. Rails RSpec passed 6 examples / 0
failures, and `git diff --check` passed at that point. The transactional store
semantics and selected Rails rollback trace correspondence were added in the
following section below.

## Transactional store machine (2026-12-05)

`LeanRuby.Effect.Transaction` adds an executable generic store state machine:
`begin` snapshots the committed value, `write` changes only the working value,
`commit` publishes the working value, and `rollback` restores the snapshot.
Lean proves for every finite write list that rollback returns the initial
committed store and commit publishes the final staged value. Writes outside a
transaction and nested begins are rejected. A second theorem proves every
successfully executed command trace that ends outside a transaction passes
the effect IR's `transactionSafe` checker, including both commit and rollback
closures. The module is imported by `LeanRuby.lean`, so its theorems enter the
standard-axiom CI audit.

The effect IR regression file now evaluates multi-write commit, multi-write
rollback, rejection of an out-of-transaction write, and the event-class trace
for the staged Rails failure. The ActiveRecord request test injects an
exception after the real approval controller has updated the employee and
request and inserted the audit row. It checks the exact ordered trace
`request_read, employee_read, begin, employee_read, request_read,
employee_update, request_update, audit_insert, rollback`, writes that trace as
JSON in CI, and confirms all three writes were undone.
`test/rails_rollback_trace_check.lean` parses that actual JSON, rejects unknown
labels, maps each supported label to an effect command, checks the exact
event-class ordering and transaction closure, and executes the trace in the
generic machine. Its execution result must end outside the transaction. Lean
separately proves that the matching staged writes followed by rollback restore
any initial store value.

The label decoder and the expected-label correspondence now live in the
audited library module `LeanRuby.Effect.RailsTrace`, rather than only in a test
file. Kernel theorems establish the exact decode result for this observed
rollback fixture, reject every label outside the finite alphabet, check the
transaction trace, and prove rollback restores any starting store. The
repository's full local verification script also passes the runtime JSON
through this Lean checker.

The generic machine still defines the contract an effect handler would need
to implement; it is not wired into `LeanRuby.Effect.run` or ActiveRecord. The
Lean checker abstracts all writes to a placeholder value, so it verifies the
observed control/effect ordering but does not establish which SQL values were
written or prove database isolation, callbacks, or adapter behavior. The
ActiveRecord integration assertions check that these concrete rows were
restored in this selected runtime scenario. This is stronger than comparing
independent examples, but remains a selected runtime correspondence test, not
a universal Rails/SQL refinement theorem. Ordinary business rejections still
close with COMMIT and preserve the rejection audit row.

## Deterministic artifact regeneration (2026-12-05)

CI now runs the Ruby emitter twice into separate temporary directories and
compares both outputs byte-for-byte. It does the same for the Ruby-to-Lean
importer, in addition to comparing the first output with the checked-in
artifacts. `scripts/verify_all.sh` uses the same repeated-output comparisons.
Both pairs were regenerated locally and compared with no differences. This
establishes reproducibility for the exercised repository inputs and toolchain;
it is not a theorem that every possible source file or environment is
deterministic.

## Conditional action execution semantics (2026-12-05)

`Rails/QuintAst.lean` now proves the finite action interpreter's `ite`
behavior at the evaluator boundary: a successfully evaluated Boolean `true`
or `false` condition runs exactly its corresponding branch, and a
successfully evaluated non-Boolean condition is rejected instead of selecting
the false branch. These kernel theorems close a local ambiguity in the
interpreter semantics. They do not prove that every admitted generated guard
has the same value as Rails in every concrete execution, nor that the complete
generated dispatcher and leaf action compose to the Rails/SQL transition.
The post-change local verification gate passed: `lake build --wfail` completed
194 jobs; the standard-axiom audit checked 442 user theorems and 2,711
generated lemmas; RSpec-to-Quint passed 41 tests / 451 assertions; the six
scenario conversions and Rails replays passed; Quint typechecking, 8-state
exploration, and the checked-in invariant proof passed; the observed rollback
trace was accepted by Lean; and `scripts/verify_all.sh` ended with
`All local verification gates passed.` Hosted GitHub Actions was not run.

The accepted-guard result is now also composed with conditional execution:
`recognized_leaf_guard_selects_true_branch` and
`recognized_leaf_guard_selects_false_branch` prove that for every guard in an
accepted leaf contract, the independent guard specification's Boolean result
selects the same `ite` branch in the finite raw-AST interpreter. After these
two theorems, `lake build --wfail` again passed all 194 jobs and the
standard-axiom audit passed for 444 user-written theorems plus 2,711 generated
lemmas. This composes a single admitted guard with a single `ite`; it still
does not prove path-sensitive execution of a whole nested leaf AST or its
refinement to controller/database behavior.

## Guard-to-branch mutation found and rejected (2026-12-05)

An AST mutation moved the explicit `not(request.in(approved))` guard from the
false branch of `approve` into the true retry branch. The old flattened guard
list and flattened assignment projections still matched, so the bridge
incorrectly accepted the mutant; an already-approved retry would then fail.
This exposed that guard presence and assignment presence did not establish
which branch required a guard.

The bridge now extracts `rawActionGuardPaths`, preserving true/false
`ite`-branch placement and conjunction across `actionAll`, and compares those
paths against an explicit per-leaf path contract. The proof-relevant
`LeafAstContractEvidence` now carries this path correspondence. The discovered
mutation is a regression test and is rejected with the guard-to-branch path
contract error, while the unmodified generated AST passes. The path contract
also covers create retry by key/slot and fresh creation/rejection cases.

`lake build --wfail` passed all 194 jobs; the standard-axiom audit passed for
446 user theorems and 2,712 generated lemmas. The focused AST mutation test
passed (1 test / 43 assertions). The full RSpec-to-Quint suite passed (41
tests / 456 assertions), including all six generated scenario bridge checks
and Rails replays; Quint/Veil checking and proof, rollback trace checking, and
the RubyCore checks also passed. `scripts/verify_all.sh` ended with `All local
verification gates passed.` Hosted GitHub Actions has not run.

## RSpec helper loading and full local gate (2026-12-05)

The user-facing command initially failed because the RSpec examples depended
on `.rspec` to load `rails_helper.rb`; when that config was not resolved from
the invocation directory, the `initial` DSL method was unavailable. Both
spec files now load the helper relative to themselves. The RSpec-to-Quint
parser accepts only this exact top-level `require_relative "rails_helper"`
form and excludes it from the abstract scenario, while continuing to reject
other unsupported top-level expressions. The documented command now passes
with 6 examples and 0 failures.

After the parser adjustment, the complete local `scripts/verify_all.sh` gate
passed with CRuby 4.0.10 supplied through `RUBY_BIN` for the RubyCore dynamic
bridge (its desugarer requires CRuby 4.0 or newer). This includes Lean build
and standard-axiom audit (447 user theorems plus 2,712 generated lemmas),
RSpec-to-Quint (41 tests / 456 assertions), all six Quint/Rails scenario
replays, Quint typecheck and invariant proofs, Rails database and rollback
checks, and the dynamic bridge. The full run ended with `All local
verification gates passed.` Hosted GitHub Actions was not run. The semantic
scope limits stated above remain: local gates do not establish universal
Ruby/Rails/SQL refinement or prove all properties in the overall goal.

## Single-assignment value semantics (2026-12-05)

`Rails/QuintAst.lean` now proves `evalRawActionCore_assign_success` and its
validated-boundary corollary `evalRawAction_assign_success`: whenever a finite
`assign(field, rhs)` succeeds, its sole update is exactly `(field, value)`,
where `value` is the result of evaluating `rhs` in the pre-state. This adds a
value-level assignment fact to the existing write-target/frame theorem and is
the local premise needed by the assignment-list/`actionAll` simulation.
`lake build --wfail` passed all 194 jobs, and the standard-axiom audit passed
449 user-written theorems plus 2,712 compiler-generated lemmas. `git diff
--check` passed. The full local integration suite immediately before this
theorem also passed with CRuby 4.0.10 selected for the RubyCore bridge.

This result is for one assignment node in the Lean interpreter. It does not
yet derive expected leaf business values for all branches from
`LeafAstContractEvidence`, and it does not prove equivalence to Ruby/Rails/SQL.
Those broader requirements remain open.

The value-level result has now been generalized to an arbitrary finite
assignment list. `evalRawActionCore_assignment_mapM_success` inverts the
component evaluation, and `evalRawAction_actionAll_assignment_list_success`
proves that any successful `actionAll` over literal assignments evaluates
every RHS in the same pre-state and returns those values in source order.
`runtimeAssignmentsEvaluate_member` identifies the emitted update for any
source assignment, and `runRawAction_actionAll_assignment_lookup` lifts the
result through the update fold to prove the post-state contains the evaluated
value at that field. The evaluator's successful unique-target check rules out
duplicate writes. The full Lean build passed 194 jobs; `lake test` passed;
the standard-axiom audit passed 454 user-written theorems plus 2,712
compiler-generated lemmas, and `git diff --check` passed. The broader task of
deriving all concrete leaf business/effect values from accepted AST evidence,
including path conditions and Rails/SQL refinement, remains open.

## Conditional assignment branch state theorem (2026-12-05)

`evalRawActionCore_ite_assignment_branch_lookup` now composes conditional
branch inversion with arbitrary-length `actionAll` assignment evaluation and
the unique-update post-state lookup theorem. For a successful finite-runtime
conditional whose branches are literal assignment lists, and for an assignment
in either branch list, it proves that the evaluated condition selects that
branch and that, if the assignment belongs to the selected list, the assigned
field in the resulting state contains that branch's RHS evaluated in the
shared pre-state. The membership premise is branch-local; the same assignment
need not occur in both branches.

The theorem does not yet derive branch assignment lists or branch membership
from `LeafAstContractEvidence`, handle arbitrary nested conditionals and other
accepted AST nodes compositionally, or establish Ruby emitter / Rails SQL
refinement. The full `scripts/verify_all.sh` run after adding the path-value
contract ended with `All local verification gates passed`, including 41 RSpec
converter tests / 456 assertions, Rails integration (348 assertions),
Quint/Veil checks, differential and security checks, and the RubyCore dynamic
bridge. The current axiom audit covers 461 user-written theorems and 2,714
compiler-generated lemmas, using only the standard allowlist. Hosted GitHub
Actions remains unobserved.

The bridge now has a total, fuel-bounded `rawActionPathAssignments` extractor
that pairs each enumerated guard path with the writes performed along that
path. `LeafAstContractEvidence` now also requires the ordered field names for
each path to match an independent per-action contract table, in addition to
the exact flattened RHS projections and guard paths. A further per-path RHS
contract partitions those flattened business/history expectations by each
path's field counts and an explicit path-to-outcome group map. The generated
AST has three `createRequest` guard paths but two syntactic result groups; the
map `[0, 0, 1]` records that the two replay paths share the same write group.
An initial naive split incorrectly assigned the create result to the second
replay path; the exact generated-AST comparison caught it, and the grouped
partition now passes. `leafActionPathValuesRecognized_sound` packages this
per-path RHS agreement into the proof-relevant AST evidence. At that point,
the extractor soundness and selected-path evaluator connection remained open;
the later conditional path-to-runtime section below closes a restricted
literal-assignment case.

## Shared path enumerator and guard projection proof (2026-12-06)

The AST bridge previously maintained separate recursive definitions for
guard-path extraction and path-indexed write extraction. The latter is now the
single fuel-bounded path enumerator; `rawActionGuardPaths` is defined as its
guard projection. Kernel theorems establish this projection for expressions
and argument lists. This removes the possibility that the two extractors
silently disagree about branch ordering or grouping. The existing generated
AST contracts still compare the resulting paths and per-path writes with the
independent expected contracts.

The decoder also has `parseRawExprFuel_rejects_unknown_opcode`: under the
actual JSON field conditions for an application node, any opcode outside the
finite allowlist yields `none` at the fuel-bounded parser boundary. This
complements the lower-level `parseRawApp_rejects_unknown_opcode` lemma and
makes explicit rejection visible at the decoder entry point.

`lake build --wfail` passed all 194 jobs, and the standard-axiom audit passed
for 463 user-written theorems plus 2,714 compiler-generated lemmas, using only
`[propext, Classical.choice, Quot.sound]`. After adding the parser theorem, the
targeted audit again passed for 464 user-written theorems plus 2,724
compiler-generated lemmas. `scripts/verify_all.sh` passed all
local gates when run with `RUBY_BIN` set to CRuby 4.0.10: RSpec-to-Quint (41
tests / 456 assertions), all six generated AST checks and Rails replays,
Quint typechecking and model checking, all four Veil invariants, Rails RSpec
(6 examples), rollback trace checking, Ruby/Lean differential and importer
checks, and the RubyCore dynamic bridge. The first invocation without
`RUBY_BIN` stopped at that bridge because the default Ruby was 3.4; the
configured rerun completed successfully. Hosted CI remains unobserved.

This proves the correspondence by construction: the public guard-path list
is projected from the same extractor that enumerates paths and writes. It
does not independently prove that the extractor follows every possible
Quint/Ruby control-flow semantics, or that a selected syntactic path matches
the finite evaluator's transition for arbitrary ASTs, emitted Ruby, Rails SQL,
database isolation, or external Rails effects. Those properties remain open.

## Literal conditional path-to-runtime correspondence (2026-12-06)

`rawArgsActionPathAssignmentsFuel_literalAssignments` proves that an arbitrary
length `actionAll` list made of literal assignments extracts one empty-guard
path with exactly the source assignments in source order. The theorem
`rawActionPathAssignments_ite_actionAll_assignments_exact` composes this for
both branches of a conditional and verifies the true guard and negated false
guard in the extracted path list. Finally,
`evalRawActionCore_ite_actionAll_path_lookup` connects that extracted path to
the finite runtime: if the conditional action succeeds, the condition's
selected branch is present in the path summary, and every assignment in that
branch has its RHS value at the corresponding field in the post-state.

After these additions, `lake build --wfail` passed all 194 jobs, the
standard-axiom audit passed for 467 user-written theorems plus 2,748
compiler-generated lemmas, and the Rails RSpec suite passed (6 examples, 0
failures). `git diff --check` passed. The full local gate had passed
immediately before these theorem-only additions. Hosted GitHub Actions remains
unobserved.

This closes the path-to-evaluator link for a conditional whose branches are
literal `actionAll` assignment lists, in the finite `RawExpr` runtime. It does
not yet establish a compositional theorem for arbitrary nested `ite` and
`actionAll` trees, prove every accepted leaf AST reduces to this form, or
connect the runtime transition to emitted Quint execution, Ruby, ActiveRecord,
SQL transaction isolation, or external Rails effects. Those requirements
remain open.

## RSpec invocation and extractor fuel alignment (2026-12-06)

The user-provided `bundle exec rspec rails_example/spec` run reported six
`NoMethodError: undefined method 'initial'` failures. Inspection showed the
spec calls used `initial(total: 2, request_days: 2)`, which Ruby parses as a
call to a method named `initial` with a hash argument; it does not call the
helper's `initial(total:, request_days:)` keyword method. The examples now use
the helper's intended keyword-call form `initial total: 2, request_days: 2`.
The exact user command passes with 6 examples and 0 failures.

The same review found an off-by-one in the fuel accounting of
`rawActionPathAssignmentsFuel` and `rawAssignmentsFuel`: the parent consumed
one expression-depth unit and then passed the already-decremented fuel to the
argument-list traversal, which consumed another unit before evaluating the
first child. The calls now pass the parent's remaining fuel into the argument
list, aligning child depth with the JSON decoder. The literal `actionAll`
assignment and conditional path correspondence proofs were updated to match
the corrected recursion equations.

After the correction, `lake build --wfail` passed all 194 jobs, and the
standard-axiom audit passed for 486 user theorems plus 2,821 generated lemmas.
The converter suite passed 41 tests / 456 assertions. The complete local
`scripts/verify_all.sh` gate, run with CRuby 4.0.10 for the RubyCore bridge,
ended with `All local verification gates passed`: this included Rails RSpec
(6 examples), all six generated Quint/Rails scenario replays, Quint typecheck,
8-state model checking and four invariant proofs, rollback-trace checking,
Ruby/Lean differential and importer tests, and RubyCore bridge checks.
`git diff --check` passed. Hosted GitHub Actions has not run.

The fuel correction aligns the two static extractors' depth budget with the
decoder for the covered recursion rules. It does not establish general
compositional semantic correspondence for arbitrary nested control trees or
equivalence of emitted Quint/Ruby actions with Rails/SQL behavior; those
obligations described above remain open.

## Arbitrary-depth singleton actionAll correspondence (2026-12-06)

`rawActionPathAssignmentsFuel_nested_actionAll_assign` proves by induction on
the nesting depth that a write is retained by the path/write extractor through
any number of singleton `actionAll` wrappers. The companion theorem
`evalRawActionCore_nested_actionAll_assign` proves that the finite action
interpreter returns the same field with the RHS evaluated in the environment;
`nested_actionAll_path_runtime_correspondence` packages both results together.
The RHS evaluation fuel is parameterized separately, so the theorem states the
control-tree fuel requirement without assuming that arbitrary expressions
inside an RHS have a particular size.

`lake build --wfail` passed all 194 jobs and the standard-axiom audit passed
for 470 user-written theorems plus 2,751 generated lemmas, using only
`[propext, Classical.choice, Quot.sound]`. `git diff --check` passed. These
new theorems cover arbitrarily deep unary `actionAll` nesting around one
assignment. They do not yet prove path selection for arbitrary nested `ite`
trees, multi-child action lists with mixed branches, or a refinement from
accepted generated ASTs to Quint/Ruby/Rails/SQL execution. The complete local
integration gate passed immediately before these Lean-only additions; hosted
GitHub Actions remains unobserved.

## Arbitrary-depth conditional true-path correspondence (2026-12-06)

`nestRawIteTrue` describes a conditional chain that follows its true edge at
each level and executes the same assignment on a false edge. The theorem
`rawActionPathAssignmentsFuel_nestRawIteTrue_member` proves that the all-true
guard sequence is present in the extracted path/write summary at any nesting
depth. `evalRawActionCore_nestRawIteTrue_assign` proves that, when the condition
evaluates to true at every fuel level reached and the RHS evaluates, execution
returns the assignment with that RHS value. The combined theorem
`nested_ite_path_runtime_correspondence` joins the extracted path and runtime
result. `nested_ite_literal_true_path_runtime_correspondence` supplies a
concrete literal-true condition and discharges those repeated condition
evaluations from successful RHS evaluation's positive-fuel premise.

The new condition theorem keeps term-evaluation fuel explicit: for a general
condition it requires the condition to evaluate to true at each tested fuel
at or above the RHS fuel. It does not assume a fuel-monotonicity theorem for
arbitrary `RawExpr` terms. The proof covers this repeated true-edge chain; it
does not prove all selected paths for arbitrary branch trees, path/value
soundness for mixed `actionAll` children, or equivalence to emitted Quint and
Rails/SQL transitions.

After this addition, the complete local `scripts/verify_all.sh` gate passed
with CRuby 4.0.10 selected for the RubyCore bridge. The Lean audit covered 474
user-written theorems and 2,757 generated lemmas with only
`[propext, Classical.choice, Quot.sound]`. The gate passed importer and
differential suites, RSpec-to-Quint (41 tests / 456 assertions), six Quint to
Rails/ActiveRecord scenario replays, Quint typechecking, 8-state model checking
and four invariant proofs, Rails RSpec (6 examples), rollback trace checking,
and the RubyCore Level 3 bridge. Hosted GitHub Actions remains unobserved.

## History/count abstraction loses event identity (2026-12-06)

`runtimeHistoryCounterRelatedAt_forgets_history_contents` is a Lean-checked
counterexample to injectivity of the finite projection: histories `[1]` and
`[2]` are both related to the same projected count `1`, while their concrete
runtime lookups differ. This makes the abstraction boundary explicit. The
append-batch and finite-chain simulation theorems establish preservation of
history length under the admitted scalar append actions; they do not prove
properties that inspect which events appear in a history, their order, or
correlations between history contents and other state fields.

`runtimeHistoryCounterRelatedAt_length_observation` also derives equality of
`length(history)` observations directly from the representation relation and
the scalar-history premise. The theorem audit now covers 476 user-written
declarations plus 2,757 compiler-generated lemmas, with only
`[propext, Classical.choice, Quot.sound]`. The complete
`scripts/verify_all.sh` gate passed after the non-injectivity theorem; the
additional length-observation lemma then passed `lake build --wfail Rails`,
the theorem audit, and `git diff --check`. The complete gate included
deterministic repeated generation, Ruby/Lean differential and
unsupported-syntax checks, 41 RSpec-to-Quint examples / 456 assertions, six
Quint-to-Rails scenario replays, Quint typecheck, 8-state exploration and four
proof obligations, Rails RSpec (6 examples), ActiveRecord/Effect checks, and
counterexample replay. The gate's Ruby importer emitted its existing warnings
that `PropMid` and `PositiveQuantity` refinements are not enforced by Ruby
boundary guards. Such refinement enforcement remains outside the proved
history/count abstraction. Hosted GitHub Actions has not been run or observed.

## Mixed-polarity conditional spine correspondence (2026-12-06)

`nestRawIteDecisions` represents a conditional spine with an arbitrary finite
sequence of true and false branch choices. The new theorem
`rawActionPathAssignmentsFuel_nestRawIteDecisions_member` proves the exact
ordered path, including inversion of each false guard to `not condition`.
`evalRawActionCore_nestRawIteDecisions_assign` proves that when every guard is
successfully evaluated to its selected Boolean and the leaf RHS evaluates,
the runtime reaches the leaf and emits the corresponding field/value update.
`mixed_conditional_path_runtime_correspondence` joins both results for the same
arbitrary finite decision sequence. Existing branch inversions reject missing
and non-Boolean guards rather than selecting a false branch implicitly.

This expands the previous arbitrary-depth proof from only all-true chains to
mixed true/false paths. It still models a conditional spine whose unselected
side terminates at the leaf; it does not prove arbitrary branching subtrees,
multiple nested `actionAll` batches within each branch, or derivation of the
spine shape from every accepted JSON contract. The standard-axiom audit now
covers 479 user-written theorems plus 2,762 generated lemmas, using only
`[propext, Classical.choice, Quot.sound]`. The complete
`scripts/verify_all.sh` gate passed after these additions, including all six
RSpec/Quint/Rails replays, Rails RSpec (6 examples), Quint's 8-state exploration
and four invariant proofs, the ActiveRecord rollback trace check, and RubyCore
bridge tests. `git diff --check` passed. Hosted GitHub Actions remains
unobserved.

## Arbitrary finite conditional-tree path correspondence (2026-12-06)

`RawSingleWriteTree` models an arbitrary finite binary tree of `ite` nodes with
single-assignment leaves. The theorem
`rawSingleWriteTree_success_path_correspondence` is proved by structural
induction over that tree: whenever the finite runtime successfully evaluates
it, there is an extracted guard path and leaf assignment such that (1) path
length accounts exactly for the consumed action fuel, (2) the guard/write pair
occurs in `rawActionPathAssignmentsFuel`, (3) the leaf RHS evaluates in the
common pre-state, and (4) the emitted update is exactly the resulting
field/value pair. Both true and false branches may contain independent nested
trees; false edges contribute the negated guard. A failed or non-Boolean guard
cannot satisfy the successful-run premise.

This closes the arbitrary branching-shape gap for the explicit
`RawSingleWriteTree` grammar. It does not yet show that every AST admitted by
`LeafAstContractEvidence` is represented by this grammar, and it excludes
multi-assignment `actionAll` leaves and side effects. The theorem audit covers
480 user-written theorems plus 2,785 generated lemmas using only
`[propext, Classical.choice, Quot.sound]`. After the theorem was added,
`scripts/verify_all.sh` passed: all 194 Lean targets, Rails build, deterministic
artifact checks, Ruby/Lean importer and semantic differential suites,
RSpec-to-Quint (41 tests / 456 assertions), all six Quint-to-Rails replays,
Quint typecheck, 8-state invariant exploration and proof, Rails RSpec, the
ActiveRecord rollback-trace Lean check, and RubyCore dynamic-bridge tests.
`git diff --check` passed. Hosted GitHub Actions remains unobserved.

## Arbitrary conditional trees with assignment-list leaves (2026-12-06)

`RawAssignmentListTree` adds finite `actionAll` assignment lists at every leaf.
`rawActionPathAssignmentsFuel_assignmentListLeaf_exact` proves that the
literal list maps to one empty-guard path while preserving assignment order;
`rawAssignmentListTree_leaf_path_exists` composes leaf paths through
independently nested true and false subtrees. The main theorem,
`rawAssignmentListTree_success_path_correspondence`, now connects successful
runtime evaluation to the extracted path and ordered leaf assignment list.
Every RHS is related by `RuntimeAssignmentsEvaluate` at one shared
pre-state, and the returned updates are exactly the evaluated list. It also
returns the true/false decision sequence for every branch, proves each
condition's actual Boolean result at its runtime fuel, and proves the emitted
guard path is exactly that sequence mapped to positive or negated guards. Its
fuel precondition is explicit: `tree.height + 2 < fuel`; path extraction uses
the same expression with `fuel + 2` to account for the extractor's own depth
recursion.

Two follow-on theorems close the state-observation step for this grammar.
`rawAssignmentListTree_success_updates_unique` derives duplicate-free update
batches from the actionAll merge rule and selected branch. Then
`rawAssignmentListTree_success_leaf_assignments_observed` combines path/value
correspondence with update uniqueness: every assignment in the selected leaf
has its pre-state RHS result in the emitted update batch and the same result is
readable from the updated runtime state.

`acceptedLeafAction_tree_execution_path_writes_match` now connects that
selected assignment list to the branch-local target table recorded in
`LeafAstContractEvidence.pathWritesMatch`. It requires the checked expression
to equal `tree.toRawExpr` and the runtime path-extraction fuel plus two to
equal `rawExprDecodeFuelBound` (4096). The theorem then proves that the
executed leaf's target list is one of the accepted target lists for that
action. The explicit tree representation and fuel alignment are premises;
the current AST evidence does not itself construct the tree or prove that all
accepted action expressions have this representation.

## Rollback trace distinguishes write stages (2026-12-06)

The Rails rollback trace decoder previously mapped every observed database
write to the same abstract store value (`0`). That let the generic rollback
machine accept the trace without demonstrating that its private working store
had changed. `LeanRuby/Effect/RailsTrace.lean` now maps employee update,
request update, and audit insert to distinct event tokens (`1`, `2`, `3`),
and request insert to `4`. These tokens identify write stages only; the SQL
observer does not expose row values.

`expectedRailsRollbackPrefix_reaches_audit_write` proves the observed prefix
reaches an in-transaction working value of `3` while preserving the original
snapshot. `expectedRailsRollbackTrace_discards_audit_write` proves the final
rollback restores that snapshot. The updated modules pass `lake build --wfail
Rails` and the standard-axiom audit (488 user theorems plus 2,822 generated
lemmas), using only `[propext, Classical.choice, Quot.sound]`. A fresh
ActiveRecord failure-injection run produced the actual SQL event trace, and
`test/rails_rollback_trace_check.lean` accepted it. The full
`scripts/verify_all.sh` gate then passed, including the Rails RSpec suite, all
six Quint-to-Rails replays, Quint typechecking and proofs, the ActiveRecord
rollback trace check, and RubyCore dynamic-bridge tests. `git diff --check`
also passed. This strengthens the abstract rollback check but still does not
prove that arbitrary ActiveRecord adapters, callbacks, or concurrent
transactions refine this store machine. Hosted GitHub Actions remains
unobserved.

The other open end-to-end obligations remain: deriving the assignment-tree
grammar from every accepted `LeafAstContractEvidence`, proving the Ruby
converter/emitter against Lean AST semantics, and refining concrete
ActiveRecord/SQL effects and transactions into the finite model.

## Lambda-wrapped action execution bridge (2026-12-06)

Inspection of a fresh RSpec-generated Quint AST showed that operation
declarations (`approve`, `reject`, `createRequest`, and peers) are represented
as lambda expressions. The previous tree bridge required the entire decoded
expression to equal `tree.toRawExpr`, so it could not be applied to those
generated declarations. `acceptedLeafAction_lambda_tree_execution_path_writes_match`
now accepts the decoded lambda with its body represented by a
`RawAssignmentListTree`. It accounts for the lambda's one-step runtime fuel
consumption and the corresponding one-step path-extractor fuel consumption,
then relates the successful selected leaf, guard decisions, modeled targets,
RHS results, and post-state lookups to `LeafAstContractEvidence`.

The theorem compiles in `lake build --wfail Rails`; the standard-axiom audit
passes for 489 user theorems plus 2,827 generated lemmas using only the
standard allowlist. The tree representation itself is still an explicit
premise. A general proof that every accepted lambda body can be constructed as
this tree from the AST contract evidence remains open, as do the Ruby emitter
and concrete ActiveRecord/SQL refinement obligations.

After adding this theorem, the full `scripts/verify_all.sh` run passed its
Lean build/audit, importer and differential checks, 41 RSpec-to-Quint tests,
six scenario replays, Quint model check/proofs, and Rails effect checks, but
the wrapper exited at its Rails RSpec invocation with an `unexpected EOF`
shell diagnostic attributed to line 127. `bash -n scripts/verify_all.sh` and
the same six RSpec examples invoked directly both pass. The actual ActiveRecord
rollback trace was regenerated and accepted by Lean; Action Pack and the
RubyCore dynamic-bridge suite also passed when run individually with CRuby
4.0.10 selected. The aggregate wrapper should be rerun or its transient shell
diagnostic explained before claiming a clean end-to-end gate after this theorem.

## Finite Rails history trace composition (2026-12-06)

`Rails.QuintCorrespondence` now defines projections for each abstract history
event's ordered effect labels, status, used-day count, and operation name.
`runQuintHistory_append` proves that executing a concatenated event trace is
equivalent to running its prefix and suffix in sequence.
`runQuintHistory_effectTrace` and `runQuintHistory_observations` prove that
every finite abstract event sequence appends exactly its ordered effect and
observation values to the initial histories. The full Lean build passes all
194 jobs, and `test/verify_proofs.lean` audits 532 user-written theorems plus
3,048 generated lemmas using only `[propext, Classical.choice, Quot.sound]`.

The complete `QUINT_HOME=/private/tmp/lean-ruby-quint-home
VERIFY_RAILS_DB=1 RUBY_BIN=/private/tmp/rubylean-toolchain-bin/ruby
./scripts/verify_all.sh` gate also passed after the RubyCore hash-splat
decoder fix: importer checks (5,014 assertions; Ruby and Lean agree on 4,793
vectors), differential/security checks (23,596 assertions; 2,233 fixed and
2,700 random vectors), Rails integration (348 assertions), RSpec-to-Quint
(41 tests / 460 assertions), six Quint/Rails scenario gates, the 8-state
Veil exploration and four invariant proofs, and the RubyCore Level 3 bridge.
The latter checks hash-splat ordering/nil/duplicate-key behavior against
CRuby 4.0.5, unsupported-syntax rejection, and privacy-preserving coverage
reports. `git diff --check` passed. The abstract event sequence theorem does
not construct events from Ruby/RSpec or prove whole-trace equality with
measured Rails effects. Hosted GitHub Actions remains unobserved.

## Extracted scenario effect-history correspondence (2026-12-06)

`Rails.ScenarioIR.lowerRunActions_history_effects_match` preserves an exact
invariant between the accumulated Rails effect list and the effect labels in
the Quint observation history across create, approval, and expectation steps.
`lowerScenarioState_history_matches_effects` lifts it across fixture seeding
and every successful checked scenario. `test/scenario_ir_check.lean` now
instantiates this theorem on every JSON scenario emitted by the Ruby RSpec
extractor. This proves equality between the Lean scenario lowerer's effect
history and the modeled Rails transition effects; SQL measurements remain
outside the kernel.

The complete `scripts/verify_all.sh` gate passed with this theorem enabled:
194 Lean build jobs; 534 user theorems and 3,050 generated lemmas audited with
only `[propext, Classical.choice, Quot.sound]`; importer (5,014 assertions,
4,793 Ruby/Lean vectors equal); differential/security (23,596 assertions,
2,233 fixed and 2,700 random vectors equal); Rails integration (348
assertions); RSpec-to-Quint (41 tests / 460 assertions); all six scenario
replays; Quint's 8-state exploration and four invariant proofs; and the
RubyCore Level 3 dynamic bridge, including CRuby hash-splat behavior. Snapshot
verification and `git diff --check` passed. Hosted GitHub Actions remains
unobserved.

## Lean-predicted and measured Rails effect traces (2026-12-06)

`test/scenario_ir_check.lean` now emits the effect trace from each lowered
scenario after applying `lowerScenarioState_history_matches_effects` to the
Ruby extractor's JSON. `tools/verify_rspec_quint.sh` saves this certified
output and supplies it to `tools/replay_leave_trace.rb`. The replay runner
collects the ordered effect arrays measured inside Rails/ActiveRecord for each
fixture and operation, concatenates them, and rejects any difference from the
Lean-predicted whole-scenario trace. This comparison passed for all six
configured Quint/Rails scenarios, including fixture creation, authorization
denial, over-balance rejection, idempotent retry, and mixed create/approve.
Per-step Rails contract checks remain enabled as well.

The final full local gate passed after this integration: Lean audit 534 user
theorems and 3,050 generated lemmas with standard axioms only; Ruby importer
5,014 assertions / 4,793 matching vectors; differential/security 23,596
assertions / 4,933 matching fixed and random vectors; Rails integration 348
assertions; RSpec-to-Quint 41 tests / 478 assertions; all six measured Rails
effect-trace comparisons; Quint/Veil exploration and proofs; RubyCore Level 3
bridge. The source snapshot verifier and `git diff --check` passed. The
whole-trace comparison is executable evidence for these selected scenarios,
not a kernel proof of the Rails controller or SQL implementation. Hosted
GitHub Actions remains unobserved.
