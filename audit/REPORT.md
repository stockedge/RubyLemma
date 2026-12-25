# Quint translation proof audit

## Status

**Not fully proved.** The repository already contains Lean proofs for the
abstract Rails state transitions, ordered effect contract, transaction safety,
and a Lean-checked Quint proof projection. It does not yet contain a formal
proof that the Ruby RSpec parser/emitter is total or that its emitted full Quint
program is bisimilar to the Rails controller. Those are different claims from
the existing invariant proofs and remain outside Lean's verified kernel.

## Existing formal evidence

| Property | Evidence | Limitation |
|---|---|---|
| Balance preserved on approval | `Rails/ApprovalWorld.lean`: `approved_decision_fits_balance`, `approve_preserves_balance`; `Rails/ApplicationWorld.lean`: `approve_preserves_balance` | Assumes `allowNegative = false`; abstract leave policy inputs |
| Retry and unauthorized state preservation | `Rails/ApprovalWorld.lean`: `retry_does_not_consume`, `unauthorized_preserves_state`; `Rails/RequestCreation.lean`: retry/unauthorized/rejected/create theorems | Lean definitions, not a proof of Rails execution |
| Effect transaction safety | `Rails/LeaveApproval.lean`: `approval_effect_trace_is_transaction_safe`, `creation_effect_trace_is_transaction_safe` | Effect alphabet is an abstract application contract, not SQL semantics |
| Retry has no writes | `Rails/LeaveApproval.lean`: `idempotent_creation_has_no_database_writes`, `approved_retry_has_no_database_writes` | Same abstract effect-contract limit |
| Small status lowering | `Rails/LeaveApproval.lean`: `emitted_step_matches_lean`, `compile_operation_correct`, `operation_trace_correct` | The named emitted step is a Lean mirror; generated Quint text is not imported into this theorem |
| Finite approval guard correspondence | `Rails/QuintCorrespondence.lean`: `fixed_policy_approval_observation_matches_quint` | Proves the core approval scalar observation for IDs 10/11, fixed policy, positive requests, and balanced starting states; request-row existence is an outer precondition |
| Approval state transition correspondence | `Rails/QuintCorrespondence.lean`: `fixed_policy_approval_transition_matches_quint`, `fixed_policy_application_approval_transition_matches_quint`; `Rails/ScenarioIR.lean`: `checkedScenario_approval_matches_quint_after_prefix` | Proves equality of the full modeled approval state and status for finite actors, balanced usage, positive stored request sizes, existing and missing rows; the scenario theorem derives these conditions at every successful prefix |
| Approval lowerer step correspondence | `Rails/ScenarioIR.lean`: `lowerApprovalTransition`, `lowerApprovalTransition_matches_rails`, `lowerApprovalTransition_matches_application` | The run lowerer uses the shared Quint approval transition. The theorem gives full ApplicationWorld step equality under finite actor, balanced usage, and positive supported-row assumptions |
| Generated approval dispatch correspondence | `Rails/QuintCorrespondence.lean`: `quintApprovalTemplateAction`, `quintApprovalTemplateAction_matches_quintApplicationApprovalStep`, `fixed_policy_application_approval_matches_template_action`, `fixed_policy_application_approval_contract_matches_template_action`; `Rails/ScenarioIR.lean`: `lowerApprovalTransition_matches_rails`, `lowerApprovalObservation_matches_rails`, `lowerRunActions_approval_row_present`, `lowerRunActions_rejects_approval_without_row` | A Lean transcription of the emitted peer-deny, manager-retry, balance-approved, and rejected branches is proved equal to the finite application transition. The new joint contract theorem pairs that full modeled state/status step with the exact ordered effect-label contract for an existing request row. The transcription also represents Rails' missing-row 404, but emitted Quint actions require `request.in(requestRows)` and are disabled when the row is missing. This does not import generated action-body text into Lean; CI pins the dispatcher and its projected business clauses |
| Generated create dispatch correspondence | `Rails/QuintCorrespondence.lean`: `quintCreateTemplateAction`, `quintCreateTemplateAction_matches_quintCreateTransition`, `fixed_policy_application_create_matches_template_action`, `fixed_policy_application_create_contract_matches_template_action`; `Rails/ScenarioIR.lean`: `lowerCreateTransition_matches_rails`, `lowerCreateObservation_matches_rails` | A Lean transcription follows the emitted existing-row → `createRequest`, fresh-and-within-balance → `createRequest`, otherwise → `rejectCreate` branches. Given checked global key/ID consistency, the new joint contract theorem proves full modeled state/status and ordered effect-label equality for same-payload retries, fresh accepted creates, and balance rejects. It still does not import emitted action-body text or prove the observation histories |
| Quint AST bridge | `Rails/QuintAst.lean`: dispatcher soundness/semantics, `recognizedApprovalDispatcher_outcome_matches_quint`, `recognizedCreateDispatcher_outcome_matches_quint`, `recognized_leaf_action_guards_match_runtime`, `leaf*Recognized_sound`, and `evalRawGuard_*` | Lean decodes generated dispatcher ASTs, requires exact expression equality, evaluates branch order, and proves selected outcomes equal finite Quint transitions. It provides a fuel-bounded evaluator for the admitted term/action fragment: `actionAll` checks guards and gathers non-conflicting updates against the same pre-state, `ite` selects a branch, and `runRawAction` commits the updates. Accepted leaf guards are proved to agree with that evaluator. The AST bridge executes parsed emitted leaf bodies in approval/create/retry/rejection cases and checks statuses, usage, rows, Effect traces, and selected observation-history fields. The remaining gap is a kernel theorem deriving each parsed leaf body's complete state/effect result from the recognition contracts, plus a refinement theorem for the external Quint runtime |
| Create state transition correspondence | `Rails/QuintCorrespondence.lean`: `fixed_policy_application_create_matches_quint`, `fixed_policy_application_create_matches_template_action`; `Rails/ScenarioIR.lean`: `lowerCreateTransition_matches_rails`, `scenario_create_step_precondition`, `checkedScenario_create_precondition_after_prefix`, `checkedScenario_create_matches_quint_after_prefix` | Proves same-payload idempotent replay, fresh accepted creation, and balance rejection for the checked scenario domain. Key/fixture invariants derive its precondition at successful prefixes. Conflicting key/ID payloads are rejected by validation and are not covered by this Quint correspondence theorem |
| Create observation correspondence | `Rails/QuintCorrespondence.lean`: `fixed_policy_application_create_observation_matches_quint`; `Rails/ScenarioIR.lean`: `lowerCreateObservation_matches_rails` | Proves the visible `(usedDays, HTTP status)` pair for authorized creates in the finite Rails/Lean and Quint transition models and uses it in the scenario simulation; it does not yet lift this equality to the emitted full Quint action/runtime |
| Finite approval effect correspondence | `Rails/QuintCorrespondence.lean`: `fixed_policy_approval_effects_match_quint` | Proves ordered abstract effect labels for authorized/unauthorized, retry, accepted, and rejected branches; effects remain an abstraction of Rails/SQL |
| Scenario effect accumulation | `Rails/ScenarioIR.lean`: `lowerRunActions_effects_safe`, `seedFixtureRuns_effects_safe`, `lowerScenarioState_effects_safe`; `Rails/LeaveApproval.lean`: `effectTraceSafe_append_of_safe` | The typed effect sequence built for each fixture and action is transaction-safe when accumulated over the full successful scenario lowering; its labels are serialized into the emitted `effectTrace` assertion |
| Scenario action/history indexing | `Rails/ScenarioIR.lean`: `runOperationCount`, `executeActions_observationCount`, `lowerRunActions_actionIndex`, `seedFixtureRuns_actionIndex`, `lowerScenarioState_actionIndex`, `checkedScenario_lowered_actionIndex_matches_observations` | Proves the Rails Lean executor records one observation per approval/create; the Quint run lowerer advances the history index by one per fixture/action; and, when both succeed on a checked scenario, their final history positions agree exactly |
| Whole-run lowerer state and observation simulation | `Rails/ScenarioIR.lean`: `seedFixtureRuns_matches_initialState`, `lowerRunActions_world_matches_executeActions`, `lowerScenarioState_world_matches_executeActions`, `lowerCreateObservation_matches_rails`, `lowerApprovalObservation_matches_rails`, `lowerRunActions_approval_row_present` | For a checked scenario and successful Lean execution/lowering, fixture seeding plus each create/approve transition produce the same final `ApplicationWorld` and the same ordered `(status, used)` observation list. A successful Lean approval lowering requires its input world to contain the request row, matching Quint's action guard. The Ruby converter also checks chronology, but that Ruby check is not kernel-proved. Fixture setup is excluded from observations. Generated Quint module semantics and runtime effect-trace equality remain outside this theorem |
| Fresh create guard correspondence | `Rails/QuintCorrespondence.lean`: `fixed_policy_create_matches_quint_guard` | Assumes fresh finite request ID and idempotency key; replay/conflict cases rely on the separate general creation theorems and static converter restrictions |
| Effect label serialization | `Rails/QuintCorrespondence.lean`: `quint_approval_effect_labels_match_emitter`, `quint_creation_effect_labels_match_emitter` | Proves the Lean effect alphabet maps to the literal strings used by the Quint trace contract |
| Finite ID decoding | `Rails/QuintCorrespondence.lean`: `quint_request_id_roundtrip`, `quint_request_decoder_rejects_other_ids`; `Rails/ScenarioIR.lean`: `checkedScenario_create_action_supported` | Proves validated create IDs are the two modeled request identities and create employee/actor IDs are owner 1; Ruby/Prism enforcement before normalized JSON remains outside the kernel |
| Finite Quint label abstraction | `Rails/ScenarioIR.lean`: `quintRequestName_matches_finite_request`, `quintActorName_matches_finite_actor`; Ruby/Lean run-expression comparison in `test/rspec_to_quint_test.rb` | Proves Lean's emitted request labels preserve the two admitted request identities and its actor label preserves the modeled authorization role; CI compares the resulting call expressions byte-for-byte with Ruby output |
| Normalized RSpec IR validation/execution | `Rails/ScenarioIR.lean`: `decodeDocument`, `decodeDocument_rejects_invalid_field_set`, `parseScenario_rejects_invalid_field_set`, `parseAction_rejects_unknown_kind`, `parseAction_rejects_invalid_field_set`, `validScenario`, `executeDocument`; bridge tests in `test/rspec_to_quint_test.rb` | Lean rejects malformed/out-of-subset JSON. Kernel theorems prove unknown action kinds and document, scenario, and action objects with missing/extra fields return errors; it executes every current source scenario against `Rails.ApplicationWorld`. It does not prove Prism or Ruby emitted the JSON correctly |
| Scenario key/fixture validation lemmas | `Rails/ScenarioIR.lean`: `createMapConsistent_pair_sound`, `fixtureKeysConsistent_disjoint`, `fixtureRequestIds_disjoint_createdRequestIds`, `collectFixtureRequestIds_preserves_accumulated`, `collectFixtureRequestIds_contains_requested_not_created`, `approval_request_without_create_is_fixture`, `chronologyValid_approval_requires_prior_create`, `chronologyValid_approval_has_prior_create_or_fixture`, `semanticSequenceWalk_approval_not_rejected`, `semanticSequenceWalk_rejected_request_cannot_be_approved`, `semanticSequenceWalk_rejected_create_blocks_later_approval`, `semanticSequenceWalk_approval_step`, `semanticFreshCreate_matches_rails`, `semanticReplayCreate_matches_rails`, `semanticFreshCreate_preserves_correspondence_of_valid_prefix`, `semanticReplayCreate_preserves_correspondence_of_valid_prefix`, `semanticCreateStep_classifies_request`, `semanticCreateStep_preserves_pair`, `semanticCreateStep_preserves_rejected_id`, `executeActions_preserves_semanticCreateStateCorresponds`, `checkedScenario_prefix_semanticCreateStateCorresponds`, `semanticRejectedStateCorresponds`, `semanticApprovalStateCorresponds`, `semanticApprovalStateStep`, `applicationApproval_preserves_semanticApprovalStateCorresponds`, `createdRequestIds_eq_nil_of_approvalOrExpectation`, `approvalOnly_action_is_fixture`, `executeActions_approvalOnly_preserves_semanticApprovalStateCorresponds`, `checkedScenario_approvalOnly_matches_semanticApprovalState`, `checkedScenario_prefix_fixture_findable`, `checkedScenario_approval_findable_from_prefix`, `checkedScenario_approval_findable_from_prefix_of_not_rejected`, `checkedScenario_approval_row_or_rejected_after_prefix`, `fixtureRows_find_request`, `initialState_find_fixture_request`, `applicationApprove_usedDays_monotone`, `approve_preserves_semanticRejectedStateCorresponds`, `semanticFreshCreate_preserves_semanticRejectedStateCorresponds`, `semanticReplayCreate_preserves_semanticRejectedStateCorresponds`, `executeActions_preserves_semanticCreateAndRejectedStateCorresponds`, `checkedScenario_prefix_semanticCreateAndRejectedStateCorresponds`, `initialState_semanticRejectedStateCorresponds`, `initialState_rows_supported`, `approve_preserves_row_support`, `create_preserves_row_support`, `executeActions_preserves_row_support`, `executeActions_preserves_balance`, `repeated_fixture_approval_seeds_one_row`, `checkedScenario_executeActions_semanticRun_correspondence`, `checkedScenario_full_execution_semanticRun_correspondence` | Proves global ID/key consistency, fixture-key and fixture-ID separation, that an approval-only request is seeded as a fixture, and that chronology requires a prior create when that request is created somewhere in the scenario. `chronologyValid_approval_has_prior_create_or_fixture` packages this as a two-way source theorem for each approval position. `semanticSequenceWalk_rejected_create_blocks_later_approval` proves that a fresh balance-rejected Create followed by an approval of the same ID makes the semantic suffix invalid. The `semanticRejectedStateCorresponds` invariant states that every semantically rejected ID has no Rails row and remains over balance. The strengthened `executeActions_preserves_semanticCreateAndRejectedStateCorresponds` prefix induction now classifies every previously executed create ID as either accepted or rejected, while preserving accepted rows and rejected-ID state. `checkedScenario_prefix_semanticCreateAndRejectedStateCorresponds` derives that classification from canonical fixture initialization for any successful prefix. `checkedScenario_approval_row_or_rejected_after_prefix` combines it with chronology to prove that each approval target either has a findable, correctly sized row or is recorded as rejected. The new full `semanticRunStateCorresponds` induction closes these gaps for successful checked runs: it uses whole-scenario semantic validity to exclude rejected approval targets and links approval usage/IDs to the evaluator through arbitrary interleavings. `semanticSequenceWalk_approval_step` decomposes a successful semantic approval suffix, and `applicationApproval_preserves_semanticApprovalStateCorresponds` proves one Rails step matches that update for an existing supported row. `executeActions_approvalOnly_preserves_semanticApprovalStateCorresponds` lifts approval usage/ID correspondence through a successful approvals-and-expectations suffix when each approval row is findable in the current Rails state. `checkedScenario_approvalOnly_matches_semanticApprovalState` derives row availability from fixture seeding when a checked scenario has no create actions. The new `checkedScenario_executeActions_semanticRun_correspondence` composes the full invariant across arbitrary checked create/approval/expectation interleavings, and `checkedScenario_full_execution_semanticRun_correspondence` derives it from canonical initialization for every successful complete Rails Lean execution. |
| Scenario `run` lowering comparison | `Rails/ScenarioIR.lean`: `lowerScenarioRun`; `test_lean_run_lowering_matches_ruby_quint_emitted_run_expressions` | Reconstructs each scenario run expression in Lean from a `CheckedScenario` and checks exact equality with Ruby output in CI; this is a differential check, not a kernel proof of Ruby or Quint semantics |
| Quint invariants | `tools/verify_rspec_quint_proofs.sh`, Veil/Lean proofs in CI | Each of the six checked-in source examples now gets a separately generated five-invariant proof projection; all six passed locally with SMT trust disabled. These proofs do not cover erased history variables or establish projection refinement to the full model, and hosted CI has not run yet |
| Axiom hygiene | `test/verify_proofs.lean` and CI | Audits imported project Lean theorems, not Ruby/Quint semantics |

## Findings

### Fixed: approval could synthesize a missing request row

The emitted Quint `approve` action previously unioned the target request into
`requestRows` in the same transition that approved it. The Rails controller
looks up the request before authorization/approval and returns 404 when it is
missing; it never creates the row during approval. The Quint transition could
therefore mask a missing-row defect and make `approved_has_request_row`
vacuously true for approvals. The emitter now requires the request to already
be in `requestRows` for approve/reject/retry/deny and leaves that set unchanged
during approval. Request creation remains the only modeled operation that
inserts a request row. A converter regression test checks these conditions.

The Lean reference now also has
`Rails.ApplicationWorld.approve_missing_request_is_not_found`, proving that an
absent request leaves state unchanged and returns `notFound`.

### Fixed: scenarios could assert before producing an observation

The Ruby converter accepted expectations before any operation and also accepted
approval before a request created later in the same scenario. The former
generated an invalid negative history index; the latter had no request fixture
because the generator assumed the later create would supply the row. The
converter now rejects both orders with explicit errors. Tests pin these cases.

### Fixed: duplicate example titles made scenario selection ambiguous

The CLI selects a Quint scenario by its RSpec `it` title. Duplicate titles in
one source file selected multiple scenarios, after which single-module Quint
emission could not identify one source example. The Ruby parser now rejects
duplicate titles explicitly, and the Lean normalized-JSON boundary independently
rejects duplicate scenario names. Regression tests cover both boundaries.

### Added: checked Lean scenario intermediate representation

`Rails.ScenarioIR` decodes the converter's `rails-quint-scenarios/v1` JSON with
exact document/scenario/action field sets, validates the finite IDs, actors,
numeric bounds, ASCII idempotency keys, key/ID consistency, and operation
chronology, then executes accepted operations against `Rails.ApplicationWorld`.
The converter test now sends both repository RSpec files through Ruby JSON,
Lean decoding, and Lean execution, and checks all source status/used assertions.
It also mutates an actor ID in normalized JSON and confirms Lean rejects it.

The IR's public `executeScenario` entry point now validates the scenario before
executing it. The document path executes only `CheckedScenario` values. A
regression test also injects an approval after a rejected create and verifies
that the semantic subset validator rejects the trace before execution; this
guards against accepting a trace whose missing row would otherwise surface as
a later 404.

### Fixed: create key could collide with an implicit fixture

Approval-only requests receive deterministic fixture keys such as `fixture-1`.
A create for the other modeled request could reuse that key, causing Rails to
return 409 while the Quint branch inserted a second row. The Ruby parser and
Lean IR validator now reject such collisions. A regression reproduces the
409/201 mismatch and checks rejection at both boundaries.

### Fixed: repeated approvals duplicated an implicit fixture in Lean state

The Ruby run lowerer seeds approval-only request fixtures from a deduplicated
request ID list, while `Rails.ScenarioIR.initialState` previously filtered the
raw approval ID list and could create duplicate rows for repeated approvals of
the same request. That disagreed with Quint's set-valued `requestRows` state.
Lean initialization now uses the same deduplicated fixture list, and
`repeated_fixture_approval_seeds_one_row` proves that two approvals of one
fixture request initialize exactly one request row.

### Fixed: over-balance fixture setup was blocked by the request policy

Approval-only scenarios seed an existing request before running the approval
action. The generator previously represented this setup as a business
`createRequest`; its balance guard blocked the fixture whenever
`request_days > total`, so the later 403/422 approval branch could not execute
in Quint even though Rails already had the row. The emitter now uses the
separate `seedRequest` test-harness action, which inserts the pre-existing row
without applying request policy. Lean models that transition explicitly and
proves it preserves usage. A regression builds, typechecks, and runs an
over-balance approval scenario through Quint, then replays its 422 response
through the real Rails router and ActiveRecord.

### Fixed: real Rails replay loaded JSON before Bundler

The Quint-to-Rails replay harness required `json` before `config/boot` ran
`bundler/setup`. On Ruby 3.4, that selected the globally installed JSON 3.2.0;
Rails 8's Active Support JSON encoder passed `quirks_mode`, which that version
rejects, so successful approvals committed but returned HTTP 500. Loading the
Rails boot file first lets Bundler select the runtime's compatible JSON
version. All six extracted scenarios now pass through Quint and the actual
Rails router/ActiveRecord replay, including successful approval, idempotent
retry, unauthorized 403, and rejected-create 422 paths.

### Added: Lean reconstruction of scenario run expressions

`lowerScenarioRun` reconstructs the Quint `run` expression from a checked
scenario, including fixture rows, action calls, history indices, and ordered
effect labels from the Lean effect contract. A regression test compares this
string byte-for-byte with Ruby's emitted expression for every example in both
RSpec files. The comparison found and corrected effect-parameter errors for
fixture creation and keyed create/retry branches. This ties normalized input
to the emitted `run` expression in CI; the static Quint action template and
Ruby source parser remain outside the kernel proof.

The renderer first executes the checked scenario against `Rails.ApplicationWorld`
and rejects false source observations before producing a run expression. A
mutated-expectation regression test covers this guard.

### Added: full approval step correspondence

`quintApprovalTransition` models the complete core approval state update,
including approved request identities, and `quintApplicationApprovalStep`
adds the request-row lookup and missing-row 404 case. Lean now proves the
abstract `Rails.ApprovalWorld.approve` result equals the core transition and
that the `Rails.ApplicationWorld.approve` result equals the full finite app
transition, including unchanged request rows. Preconditions state the finite
actor set, balanced initial usage, and positive stored request sizes.

### Added: whole-run lowerer/application state simulation

The run-lowering state now carries the complete finite `ApplicationWorld`
rather than independent usage, approved-ID, and create-key bookkeeping. Fixture
seeding adds rows with the scenario's request size. Lean proves fixture seeding
matches `initialState`, each create/approval transition matches the app model,
and the final world of a successful checked lowering equals the final world of
`executeActions`. The proof exposed a fixture-request-size mismatch in the
first refactor attempt; the seed now carries `scenario.requestDays` and the
RSpec-to-Quint regression suite passes. This theorem is about the Lean lowerer
and Lean app model; it does not prove the emitted Quint template implements
those transitions.

`fixed_policy_application_create_matches_quint` proves the full app-state
create transition for a matching idempotency replay, fresh accepted creation,
and fresh over-balance rejection. `RequestCreation.create_preserves_row_property`
and the scenario row-provenance lemmas prove that every successful execution
prefix contains only fixture rows or rows inserted by explicit create actions.
The validated scenario's global ID/key map, fixture-key separation, and
fixture-ID disjointness derive the per-step precondition for every create
action at every successful prefix. `checkedScenario_create_matches_quint_after_prefix`
composes those facts with the balance invariant to prove the full finite
app-state create transition matches the Quint transition at each such prefix.
The generated Quint action template remains outside the kernel proof.

The joint create state/effect theorem models `hasKey` as true for every
accepted source create, because the RSpec subset requires a literal
`idempotency_key:` on every `create_request`. `replay` separately indicates
whether that key already resolves to the same request. An earlier draft
confused key presence with an existing row and omitted the request lookup from
the fresh-key rejection trace; correcting that flag makes the Lean labels
match the generated `rejectCreate` trace and Rails `create_reject_with_key`
contract.

### Remaining evidence gap

The current proofs establish properties of Lean mirrors and selected Quint
invariants. They do not formally verify the Ruby parser/emitter or prove the
full emitted Quint program bisimilar to `Rails.ApplicationWorld`. This remains
an explicit limitation rather than treating tests as a proof of the
parser/emitter.

No `.sorry` or `admit` occurrence was found under `Rails/` or the main Lean
test sources scanned. `test/NameCollisions.lean` contains an unrelated sample
axiom `assumedTruth`; it is not imported by `test/verify_proofs.lean`.

## Work still required for full completion

- A verified representation of the accepted scenario AST and its semantics,
  coupled to the exact parser/emitter output. The JSON IR now exists; the
  outstanding part is a certified lowering of the full Quint module/action
  text from that IR and a proof that the actual Ruby-emitted module is that
  lowering.
- A step simulation theorem between full generated Quint state and
  `Rails.ApplicationWorld`, including the generated module's complete state,
  response observations, and ordered effects. The lowerer's Lean-side
  `ApplicationWorld` now has a successful whole-run simulation theorem, but it
  does not establish that Ruby-emitted Quint actions implement that model.
- A completeness proof that every `CheckedScenario` whose source expectations
  pass `executeScenarioUnchecked` can be lowered successfully. A `CheckedScenario`
  alone is insufficient because false source expectations are intentionally
  rejected at execution. The create-prefix theorem derives a row-or-rejected
  alternative for each chronological approval. The whole checked-scenario
  semantic proof supplies an accepted suffix at any approval position. The new
  `checkedScenario_executeActions_semanticRun_correspondence` now derives the
  full run-state correspondence across arbitrary successful create/approval/
  expectation interleavings, and its full-execution corollary starts from
  canonical fixture initialization. It assumes the Rails Lean executor
  succeeds; it does not establish that every checked scenario has satisfiable
  source expectations or that the Ruby-emitted Quint program is equivalent.
- A formal argument that the finite identity abstraction preserves all
  admitted executions, plus a precise account of Rails policy/tenure mapping.
- A successful hosted CI run remains unobserved. The workflow defines deterministic
  conversion tests, typechecking, model checking, differential execution, and Rails
  replay checks, but local verification cannot establish the hosted runner result.

Until these are present, the goal is not complete and the limits in
`audit/SCOPE.md` must accompany any claim about what was proved.

## Verification performed for this audit

- `lake build --wfail` — passed (185 jobs).
- `lake env lean test/verify_proofs.lean` — passed: 270 user-written theorems and 1,941
  compiler-generated lemmas checked with only `[propext, Classical.choice, Quot.sound]`.
- `lake test` — passed; all registered Lean test targets completed successfully.
- `mise exec ruby@3.4.13 -- bash tools/verify_rspec_quint_proofs.sh` — passed: the
  generated RSpec proof projection's five invariants were proved with SMT trust disabled;
  Veil built 1,291 jobs and its Lean proof audit passed.
- `QUINT_HOME=/private/tmp/quint-home mise exec ruby@3.4.13 -- bash
  tools/verify_rspec_quint_proofs.sh` — rerun passed after the latest Lean
  additions: the same five invariants were proved with SMT trust disabled;
  Veil built 1,291 jobs and audited all proof obligations. The cache was written
  to a temporary clone because the default user cache is outside this turn's
  writable roots.
- `mise exec ruby@3.4.13 -- ruby test/rspec_to_quint_test.rb` — 30 runs,
  282 assertions, no failures or errors.
- Rails source examples run from the repository root with the helper required explicitly —
  6 examples, no failures.
- `lake env lean test/verify_proofs.lean` — passed; 237 user-written theorems
  and 1,905 compiler-generated lemmas use only `propext`,
  `Classical.choice`, and `Quot.sound`.
- `mise exec ruby@3.4.13 -- bash tools/verify_rspec_quint_proofs.sh` — passed;
  Veil checked the five generated-model invariants `no_self_approval`,
  `within_balance`, `approvals_match_usage`, `transactions_closed`, and
  `approved_has_request_row` (1,291 Lean build jobs).
- `mise exec ruby@3.4.13 -- bash tools/verify_rspec_quint.sh
  rails_example/spec/leave_approval_spec.rb "two requests compete for the
  remaining balance" /private/tmp/rspec-quint-approval-check` — passed;
  Quint typecheck, one Quint test, and Rails/ActiveRecord trace replay matched.
- `mise exec ruby@3.4.13 -- ruby -w test/rspec_to_quint_test.rb` — 30 tests /
  282 assertions passed. Coverage
  includes unknown action-kind and invalid-field rejection at the Lean
  boundary, duplicate-title rejection at the Ruby and
  Lean boundaries, plus
  normalized JSON to Lean IR execution, fixture-key collision rejection, and
  exact run-expression comparisons. Byte-for-byte determinism is checked
  twice for every example in both source specs and each `quint`, `proof-quint`,
  and `json` output mode. Exact generated approval and create dispatcher lines
  are checked against their Lean template transcriptions.

### Verification update: keyed rejection effect contract

The create state/effect theorem now treats `hasKey` as true for every admitted
create, because the RSpec DSL requires an idempotency key; replay is a separate
condition indicating a matching row already exists. This preserves the
`request_read` event on a fresh keyed over-balance rejection. The regression
test checks both the generated `rejectCreate` effect assignments and the full
scenario effect trace against Rails `create_reject_with_key`.

Verification after this correction: `lake build --wfail` passed all 185 jobs;
the axiom audit passed for 272 user theorems and 1,941 generated lemmas;
`test/rspec_to_quint_test.rb` passed 31 runs / 339 assertions; the rejected
create Quint scenario typechecked, passed its test, and replayed twice through
Rails/ActiveRecord with status 422, usage 0, and the expected lookup effects.

### Full action AST drift contract

The converter test now parses the complete Quint module emitted for the keyed
over-balance Rails example and hashes the normalized Quint AST for every action
declaration. It strips only parser-generated node IDs and sorts object keys;
the expected action-name/hash map pins the entire AST, including branch guards,
state assignments, histories, and effect traces. This catches any action-body
drift in CI, even where a string-fragment assertion would miss it. It is a
reviewed regression contract, not a Lean theorem: the stored hashes do not
establish semantic equivalence between the Ruby emitter and the Lean model.

Verification after this addition: `mise exec ruby@3.4.13 -- ruby -w
test/rspec_to_quint_test.rb` passed 32 runs / 343 assertions; the six checked-in
source RSpec examples passed; `lake build --wfail` passed 185 jobs; the axiom
audit passed 272 user-written theorems and 1,941 generated lemmas. The keyed
rejection projection's five Veil invariants passed with SMT trust disabled,
and its generated Quint test plus two Rails/ActiveRecord replays passed. Local
Veil cache writes used `/private/tmp/quint-home` because `~/.quint` is outside
the writable workspace. Hosted CI remains unobserved.

### Lean history-field correspondence

`Rails/QuintCorrespondence.lean` now models all observation and operation
history lists updated by the generated approval and create actions. The new
history correspondence theorems lift the joint Rails state/status and ordered
effect-label equalities through those recorders, covering the approval-only
histories, operation metadata, used/status histories, and effect trace. This
proves the history behavior of the Lean transcription under the existing
admitted finite-state premises. The source emitter and its parsed Quint AST
remain outside Lean's kernel; the reviewed normalized AST digest test is still
regression evidence for that bridge.

Verification: `lake build --wfail` passed all 185 jobs and the axiom audit
passed for 274 user-written theorems and 1,957 compiler-generated lemmas, with
only `[propext, Classical.choice, Quot.sound]`. The converter test passed 32
runs / 343 assertions, Rails source RSpec passed 6 examples, and the mixed
create/approve/replay projection's five Veil invariants passed with SMT trust
disabled. `git diff --check` passed. Hosted CI has not been observed.

### History-length abstraction and all-scenario verification

The proof projection now replaces each generated observation-list update with
an integer counter update, retaining the six-invariant
`observation_histories_aligned` check without embedding unbounded history lists
in Veil. Conversion fails if the number of source `.append` assignments for
any tracked history differs from the number of projected counter increments.
Lean proves that the corresponding list recorder projects to precisely these
counter increments, and proves alignment preservation for every finite
sequence of approval and create operations. This closes the list-length
abstraction argument inside Lean for the hand-transcribed recorder; the Ruby
projection code and full generated AST are still guarded by tests and pinned
digests rather than a Lean theorem.

All six checked-in RSpec scenarios then passed the six-invariant Veil proof
script, including `observation_histories_aligned`, with SMT trust disabled.
`lake build --wfail` passed all 185 jobs; the axiom audit passed 280
user-written theorems and 1,986 generated lemmas using only
`[propext, Classical.choice, Quot.sound]`. The converter suite passed 33 runs /
350 assertions, including explicit rejection of invalid Ruby syntax with a
Prism diagnostic. Source Rails RSpec passed 6 examples, and the generated
over-balance Quint example passed its Quint test and two Rails/ActiveRecord
replays with status 422, usage 0, and the expected keyed lookup effect trace.
Hosted CI remains unobserved.

### CI Quint executable resolution

The converter test's AST, typecheck, and model-test subprocesses now resolve
Quint through `QUINT_BIN`, matching the existing CI environment. This removes
an implicit PATH requirement in the CI matrix, whose Quint install is under
`$RUNNER_TEMP/quint/node_modules/.bin`. With `QUINT_BIN` set explicitly, the
full converter suite passed 33 runs / 350 assertions. The local `lake test`
command also exited successfully. Hosted CI remains unobserved.

The history projection's source-to-counter guard now compares append/increment
counts per action declaration and per history field, so an append cannot move
between actions while leaving the module-wide total unchanged. Conversion
determinism tests exercised this guard for all six repository examples and all
three output modes. The focused proof-projection Quint typecheck and the full
33-run converter suite passed after this refinement.

### Explicit rejection of keyword splats

An adversarial parser check found that valid Ruby such as `initial ..., **opts`
reached `pair.key` on Prism's `AssocSplatNode`, leaking `NoMethodError` instead
of a converter diagnostic. `literal_keyword_pairs` now validates every
keyword-hash element before field extraction for `initial`, keyword-form
`approve`, and `create_request`. New regression cases cover all three paths
and assert source-located converter errors. The full converter suite passed 34
runs / 359 assertions; no new slop findings were introduced. This closes the
observed keyword-splat crash, not a proof of Ruby/Prism totality for every
possible runtime or I/O failure.

### Source read errors are converter diagnostics

Calling the converter with a nonexistent source path previously leaked an
`Errno::ENOENT` backtrace from `File.read`. `RSpecToQuint.parse` now translates
`SystemCallError` and `IOError` into its ordinary source-specific conversion
error. A regression test invokes the CLI with an unlinked temporary path and
checks both the diagnostic and absence of Ruby exception/backtrace text. The
converter suite passed 35 runs / 366 assertions and Rails source RSpec passed
6 examples / 0 failures. This handles ordinary filesystem read errors; it does
not prove totality against arbitrary Ruby runtime failures or hostile filesystem
behavior.

### Finite integer-domain boundary

The Ruby parser limits `total`, `request_days`, and observed `used` values to
`10^12`; Lean's `validScenario` independently imposes the same upper bound on
the two model parameters and on `expect_used`. Added kernel-checked theorems
`checkScenario_rejects_total_above_max`,
`checkScenario_rejects_requestDays_above_max`, and
`checkedScenario_bounded_parameters` make the parameter boundary explicit. A
regression test mutates Ruby-emitted normalized JSON to set each parameter to
`10^12 + 1` and confirms the Lean CLI rejects it. Verification: `lake build
--wfail` passed 185 jobs; the axiom audit passed 283 user-written theorems and
1,989 generated lemmas with only `[propext, Classical.choice, Quot.sound]`;
the converter suite passed 36 runs / 373 assertions. This proves matching
parameter limits at the Lean validation boundary, not the full Ruby emitter's
semantics or Quint's integer implementation.

### Generated dispatcher AST is checked by Lean

Added `Rails.QuintAst`, a Lean decoder for the Quint AST node forms used by the
two emitted dispatchers and seven primitive leaf actions. It ignores
parser-assigned node IDs and type annotations, but retains names, literals,
opcodes, and arbitrary-arity application children. Dispatcher soundness
theorems show successful recognition implies the parsed tree equals the reviewed
Lean expression; semantic theorems prove approval branch priority (peer
denial, retry, balance approve/reject) and create priority (existing row,
balance create/reject) for every Boolean guard combination. For each leaf,
`leafActionsRecognized_sound` proves that a successful check entails presence
of each required business guard and ordered effect append expression.
`leafBusinessAssignmentsRecognized_sound` proves the complete ordered
assignment projection for usage, status, approvals, request rows, approvers,
idempotency keys, transaction depth, and the effect trace exactly equals the
contract, so extra and duplicate assignments to these fields are rejected.
The integration test generates QNT from an RSpec example, parses it with
Quint, checks these contracts in Lean, and separately mutates the dispatcher,
a leaf, a business assignment, an effect event, and a history value to confirm
rejection.

Verification: `lake build --wfail` passed 188 jobs; the proof axiom audit passed
298 user-written theorems and 2,207 generated lemmas with only
`[propext, Classical.choice, Quot.sound]`; the converter suite passed 37 runs /
411 assertions. Exact assignment checks cover modeled business-state fields,
`effectTrace`, and all eleven history fields. They establish syntactic
assignment equality for the decoded AST, not a denotational proof that every
leaf action executes the same transition as Rails; the full action AST digest
additionally pins the checked sample.
Quint parser faithfulness to QNT text and Quint runtime implementation remain
trusted.

The bridge now rejects unknown or malformed AST node kinds before contract
matching. Previously `parseRawExpr` returned `none` on such a node and the
assignment collector could skip it; malformed `assign` nodes with a non-name
target could also be skipped. Regression tests inject both forms under the
approval action and require explicit rejection. `rawAssignmentsWellFormed`
checks that every assignment has exactly a named field and one value, while
`leafActionExpressionsSupported_sound` proves the successful syntax gate covers
every required leaf action. This closes those silent-erasure holes at the AST
acceptance boundary, but it still does not prove the external Quint parser's
AST corresponds to the source text or provide an operational semantics for
each decoded expression. The accepted app opcodes are also restricted to the
finite generated action grammar; an unknown comparison opcode is covered by a
separate mutation test. Known opcode acceptance still does not by itself prove
the opcode's Quint denotation. `rawActionGuards` extracts the ordered predicate
and branch-condition sequence from the seven leaf action ASTs;
`leafActionGuardsRecognized_sound` proves that acceptance implies exact equality
with each reviewed guard sequence. A regression test adds a guard that leaves
all assignments intact and confirms rejection. This prevents extra conditions
from silently narrowing an action, but remains a syntactic contract: it does
not evaluate the Quint branch tree or prove its resulting transition equals
the Lean/Rails transition theorem.
- `mise exec ruby@3.4.13 -- ruby -w test/approval_world_differential_test.rb` —
  43 assertions passed.
- `mise exec ruby@3.4.13 -- ruby -w rails_example/test/rails_integration_test.rb` —
  348 assertions passed; `leave_effects_test.rb` passed 7 tests / 43 assertions.
- All six selected RSpec-to-Quint scenarios were regenerated sequentially
  with Ruby 3.4.13, typechecked, passed `quint test --backend=typescript`, and
  replayed through the actual Rails router/ActiveRecord with matching status,
  balance, and effect traces. The first parallel attempt produced empty JSON
  files during concurrent converter execution; the sequential rerun completed.
- `mise exec ruby@3.4.13 -- env BUNDLE_GEMFILE=rails_example/Gemfile bundle exec
  rspec rails_example/spec` — 6 examples, 0 failures. The repository-root
  `.rspec` loads `rails_example/spec/rails_helper.rb`; when run from inside
  `rails_example`, its `.rspec` loads `spec/rails_helper.rb`.
  The command `mise exec ruby@3.4.13 -- env
  BUNDLE_GEMFILE=rails_example/Gemfile bundle exec ruby
  rails_example/test/active_record_request_test.rb` passed create, idempotent
  retry, approve, and replay checks. These specs use a custom scenario DSL
  provided by the helper loaded through either checked-in `.rspec` file.
  A previously reported `NoMethodError: undefined method 'initial'` used the
  valid DSL call but did not load the RSpec helper. The checked-in root and
  Rails-example `.rspec` files now load that helper for their respective
  working directories. Re-running the exact command in this checkout again
  passed all 6 examples.
- `mise exec ruby@3.4.13 -- ruby -w test/replay_quint_trace_test.rb` — 5 tests /
  39 assertions passed. The CI-generated success, unauthorized, and rejected
  counterexamples were each replayed against real Rails/ActiveRecord.
- `mise exec ruby@3.4.13 -- ruby -w rails_example/test/active_record_authorization_test.rb`
  passed the ActiveRecord authorization and ID boundary checks;
  `leave_effects_test.rb` passed 7 tests / 43 assertions, and
  `rails_integration_test.rb` passed 348 assertions.
- The Rails Effect oracle matched `rails_example/app/effects/lean_contract.json`,
  and `rails_core.qnt` passed Quint typecheck.
- `bash tools/verify_rspec_quint_proofs.sh` — passed using the existing Veil
  install copied to a writable temporary `QUINT_HOME`.
- `quint verify rails_example/quint/rails_core.qnt --backend=veil ...` —
  exhaustively explored 8 states with no invariant violation; the generated
  Lean proof file verified all four listed invariants and every modeled action.
- `git diff --check` — passed.

### Full local CI script and Ruby matrix regression

`QUINT_BIN=/opt/homebrew/bin/quint QUINT_HOME=/private/tmp/quint-home mise exec
ruby@3.4.13 -- ./scripts/verify_all.sh` passed all local workflow gates, including
the 188-job Lean build, theorem axiom audit, Ruby importer and differential
suites, all six RSpec-to-Quint scenarios, Veil model checking and proof audit,
counterexample replay through Rails, and the Rails/ActiveRecord RSpec suite.
The existing writable Veil cache was reused to avoid copying its 2.5 GB build
directory into temporary storage.

After the final Lean AST-contract additions and Ruby compatibility fix, the
full `verify_all.sh` workflow was run again and passed. The exact user-reported
RSpec command was also run from the repository root and passed 6 examples / 0
failures. `git diff --check` passed.

After adding the exact leaf guard-sequence contract, the AST integration suite
passed again (37 runs / 411 assertions), as did `lake build --wfail` (188 jobs)
and the proof audit (298 user-written theorems, 2,207 generated lemmas). A
newest full `verify_all.sh` invocation reached the Quint proof stage after the
RSpec suite passed, but its execution session was lost before the script's
final success marker. The remaining gates were rerun individually: Quint
typecheck passed; Veil proved all four `rails_core` invariants across
initialization and seven modeled actions; the TypeScript Quint run checked all
four invariants on 31 sampled states; Rails effect extraction, Rails RSpec (6
examples), ActiveRecord create/retry/approve/replay, and Action Pack (10
requests) all passed. This establishes those individual checks, not a completed
monolithic `verify_all.sh` run for the guard-sequence change.

The next semantic bridge step added a finite Lean interpretation for the
generated guard expressions and linked a successful manager-approval guard
conjunction to the expected `quintApprovalTemplateAction` state/status result.
A second theorem derives a fresh over-balance create rejection directly from
the evaluated owner, missing-row, and balance predicates; the separate
approval-rejection transition branch is proved as well.
`lake build --wfail` passed all 188 jobs, the axiom audit passed 320
user-written theorems and 2,219 generated lemmas, and the AST integration suite
passed 37 runs / 411 assertions. This evaluator covers the admitted Boolean and
natural-number guard forms only. At that point it did not evaluate the whole
dispatcher tree or derive the guard premises from parsed JSON. The Dec 5 update
below supersedes that part for the approval/create dispatchers; leaf action
bodies remain syntax-checked rather than operationally interpreted. The
current generated Quint source also parsed successfully and passed
`test/quint_ast_bridge_check.lean` after those theorem additions.

The GitHub Actions run on HEAD `8870fe40daa45875c25afe8997a4d94aede14341`
failed the Ruby 3.2 and 3.3 jobs in `test/import_ruby_test.rb`: the new-feature
regression used Ruby 3.4-only implicit `it` block-parameter syntax on older
Runtimes. The test now selects `{ it ... }` on Ruby 3.4+ and an equivalent
explicit block parameter on earlier supported Rubies. The full importer suite
passes locally on Ruby 3.3.14 and 3.4.13 (each 5,014 assertions; 4,793 Ruby/Lean
vectors). Ruby 3.2 is not installed in this environment, and hosted CI cannot
exercise the fix until these uncommitted workspace changes are published.

### Dec 5: parsed dispatcher outcomes connected to Quint transitions

`Rails/QuintAst.lean` now maps the branch selected by the Lean evaluator of
the exact parsed `extractedApprove` dispatcher to the finite Quint approval
state/status step, under the admitted actor IDs (10 manager, 11 peer) and
existing request-row premise. The corresponding create-dispatch theorem maps
the parsed `extractedCreateRequest` branch to the finite Quint create transition
for arbitrary request keys/IDs; the create leaf handles idempotent replay,
conflicts, and accepted inserts, while the dispatcher handles a fresh
over-balance rejection. Both theorems are conditional on the AST-recognition
predicate, whose soundness equates the decoded parsed expression to the exact
expected dispatcher tree.

Verification after the dispatcher and guard bridge: `lake build --wfail` passed
(188 jobs); `lake env lean test/verify_proofs.lean` audited 326 user-written
theorems and 2,273 generated lemmas with only
`[propext, Classical.choice, Quot.sound]`; `test/rspec_to_quint_test.rb` passed
37 runs / 411 assertions; and Rails RSpec passed 6 examples / 0 failures. The
follow-up guard-totality lemmas prove that every guard in each recognized leaf
contract evaluates for every finite `GuardEnvironment`.

### Dec 5 follow-up: executable semantics for parsed leaf actions

`Rails/QuintAst.lean` now defines `RuntimeValue`, a finite environment, the
admitted expression operators (`eq`, membership, natural arithmetic, lists,
sets, append/union), and action execution for lambdas, guards, `ite`, `assign`,
and `actionAll`. `actionAll` evaluates every child against the pre-state,
rejects duplicate write targets, then applies the collected updates. Lean
proves a simultaneous-update example and duplicate-target rejection. The
guard equivalence theorem proves that every accepted parsed leaf guard has the
same Boolean value under the guard abstraction and this term evaluator.

`test/quint_ast_bridge_check.lean` now runs the actual parsed leaf action ASTs
for approval, retry, over-balance rejection, peer denial, fresh create,
idempotent create replay, fresh-create rejection, and fixture seeding. It checks
status/usage/row updates, selected operation-history fields, and exact emitted
Effect sequences. `verify_all.sh`
was rerun after these additions with Veil using a writable `/private/tmp`
cache; all gates passed, including the 188-job Lean build, axiom audit at 335
user theorems / 2,403 generated lemmas, 37 RSpec-to-Quint tests / 411
assertions, Rails RSpec (6 examples / 0 failures), Quint typecheck, 8-state
Veil exploration, all four Veil/Lean invariant proofs, counterexample replay,
ActiveRecord, and Action Pack checks.

After adding runtime assertions for approval/create observation-history fields,
the RSpec-to-Quint integration suite passed again (37 runs / 411 assertions),
and the generated parsed AST passed the Lean action execution bridge check.

The user reported a run in which all six Rails examples failed with
`NoMethodError: undefined method 'initial'`. That result was not reproducible
in this workspace: the reported command passed all six examples, and the
subsequent RSpec-to-Quint integration run also passed. The helper is defined in
`rails_example/spec/rails_helper.rb` and loaded through the root `.rspec`; the
Rails-specific `.rspec` also loads that helper when RSpec starts in
`rails_example`. No source change was made for this report because no failing
configuration was found.

An attempted strengthening of `RuntimeValue` equality for nested sequence/set
values was not completed. Lean 4.36 did not derive `DecidableEq` for the
mutually recursive list representation, and the first mutual-recursion proof
attempt did not typecheck. That experimental change was removed; the verified
interpreter still compares only scalar values, returning false for composite
values. Therefore AST branches that rely on equality of two composite values
remain outside the proved/runtime-supported equality subset. The build and
axiom audit were rerun after removing the experiment and passed (188 jobs;
335 user theorems / 2,403 generated lemmas).

The exact reported Rails RSpec command was run once more with debug output
suppressed at the application logger and passed 6 examples / 0 failures.
`git diff --check` also passed. The entire `verify_all.sh` pipeline was not
rerun after the failed equality experiment; its last complete pass is the run
recorded immediately above.

The RawExpr decoder is now `parseRawExprFuel`, a structurally recursive Lean
function with a fixed public bound of 4,096 AST levels. It returns `none` at
zero fuel; the finite converter therefore has an explicit depth limit instead
of unbounded partial recursion. Its `parseRawApp` helper checks the opcode
whitelist before decoding children, and Lean proves that every unsupported
opcode returns `none`. The higher-level syntax validator is now defined as
success of this same decoder, with a theorem equating acceptance to the
existence of a decoded expression. This removes the old validator/decoder
drift and partial-recursion gap for the RawExpr parser. This bound is a
deliberate part of the supported subset: over-deep ASTs are rejected.

After this totalization, `lake build --wfail` passed 188 jobs and the axiom
audit passed 338 user-written theorems / 2,407 generated lemmas. The
RSpec-to-Quint suite passed 37 runs / 411 assertions, and Rails RSpec passed 6
examples / 0 failures. The full `verify_all.sh` pipeline passed after the
opcode-gate change but before this fuel-bounded parser change; it still needs a
complete rerun against the current tree. A follow-up attempt to derive
structural `BEq` for all RuntimeValue constructors compiled the instance but
broke existing scalar-equality theorem reductions; that experiment was
removed. Composite equality remains unsupported by the current interpreter.

The parser totalization was followed by a complete `verify_all.sh` run, which
passed every local gate: deterministic Ruby importer/differential checks,
RSpec-to-Quint (37 / 411), six generated Quint scenarios and Rails replays,
Quint typecheck, Veil exploration/proofs, Rails RSpec, ActiveRecord, and Action
Pack. At this point, the frame result still required a caller-supplied
write-set premise; the later update-target-filter proof below removes that
premise from the public AST-based frame theorem.

The latest full `verify_all.sh` run includes the update-target filter and the
automatic frame theorem and succeeded. The theorem audit reports 343
user-written theorems / 2,430 generated lemmas. All configured local gates
completed, ending with the ActiveRecord request tests and 10 Action Pack
requests. This is local verification on Ruby 3.4.13; hosted GitHub Actions has
not been run for the current uncommitted worktree.

To remove the frame theorem's former caller-supplied write-set premise,
`evalRawAction` now filters successful core results through a finite
`runtimeUpdatesMatchAssignments` check. The bounded structural extractor
collects `assign` targets from the AST; a proved theorem states that every
successful returned update has a target in that set. Consequently,
`runRawAction_preserves_field_absent_from_assignments` derives lookup
preservation directly from the absence of that field in the AST's target set.
This turns unexpected core writes into explicit interpreter failure. The
recognizer and parser share the 4,096-depth bound. Remaining work includes
proving that every recognized parsed leaf action is executable and that its
state/effect result equals the Rails/Quint transition, as well as finite
abstraction and Ruby/SQL refinement proofs.

The interpreter is fuel-bounded and rejects unsupported syntax and duplicate
write targets. The executable AST tests give runtime evidence but are not yet a
kernel proof that every accepted leaf AST's run equals the corresponding
`ApplicationWorld` transition and ordered effect contract. The converter's
Ruby-source semantic preservation, full finite-abstraction soundness,
ActiveRecord/SQL transaction refinement, external Quint runtime refinement,
and hosted CI execution remain open requirements.
