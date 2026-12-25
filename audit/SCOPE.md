# Quint translation proof scope

## Target

This audit covers the finite Rails leave-request scenario language accepted by
`tools/rspec_to_quint.rb`, its emitted `leave_approval` Quint model, the matching
Lean transition models under `Rails/`, the Rails example controller, and the
CI checks that connect those artifacts.

It does not cover arbitrary Ruby, arbitrary RSpec, all Rails applications, SQL
isolation/concurrency, or a formal proof of Prism, Ruby, Quint, Veil, Lean's
compiler, or ActiveRecord. The converter is a Ruby program and Lean does not
currently verify the converter implementation or the emitted Quint text.

## Supported input subset

- Top-level `RSpec.describe` with a literal string title and direct `it` blocks.
- Each example has one literal `initial total:, request_days:` declaration,
  followed by supported direct `approve` / `create_request` calls and
  `expect(status|used).to eq(literal)` checks.
- Inputs are nonnegative integers at most `10^12`; `total` and
  `request_days` are positive.
- The finite Quint encoding has two request identities and fixed owner,
  manager, and peer roles. Rails create scenarios are limited to owner 1
  requesting for themself; approval actors are manager 10 or unauthorized
  peer 11.
- Approval-only scenarios seed their pre-existing request row through a
  dedicated `seedRequest` harness transition; this setup action does not apply
  business create policy or alter leave usage. It is not an application API
  operation.
- The modeled leave policy is the repository's fixed policy and the sample
  tenure assumption (12 months). The general `PaidLeave` evaluator exists in
  Lean, but the generated Quint model simplifies its inputs to balance and
  request size under these restrictions.

Every construct outside the parser/generator's explicit subset is required to
fail conversion rather than be silently omitted. Source read failures are
reported as converter diagnostics rather than leaked Ruby backtraces. Keyword splats and computed
keyword fields in all three DSL calls are rejected as unsupported before
field extraction; tests exercise `initial`, keyword-form `approve`, and
`create_request`. Prism's parser behavior and Ruby's execution of the converter
remain trusted. The normalized JSON is also
parsed and validated by `Rails.ScenarioIR`: it rejects unknown document,
scenario, and action fields, unsupported types, nonfinite IDs, invalid
idempotency keys, inconsistent ID/key mappings, expectations without a prior
operation, and approvals that precede a request created in the same scenario.
The checker executes accepted actions with `Rails.ApplicationWorld` and checks
the source expectation observations.
It also rejects create keys that collide with the synthetic keys assigned to
approval-only fixture rows.

The accepted IR's semantic validator also rejects an approval after an
over-balance create was rejected. `executeScenario` validates before applying
any action; callers that want execution must provide a `CheckedScenario`.
`lowerScenarioRun` accepts only a `CheckedScenario`, reruns it against the Lean
application model to check its observations, and reconstructs the Quint run
expression. CI compares that expression byte-for-byte with Ruby's output for
the repository's source examples. This does not verify the Ruby implementation
for every possible source file or the static Quint action template.
CI also generates the five-invariant proof projection separately for each of
the six checked-in RSpec examples and runs Veil with SMT trust disabled; these
are proofs about six generated projections, not a universal theorem for every
accepted input or a proof that projection preserves the full model.
The converter tests pin the projected approval/create/fixture business guards
and state updates for each generated helper action, so accidental removal of
those clauses during history erasure is caught. This is a regression check,
not a proof of equivalence between the projection algorithm and Quint
transition semantics.
The Lean lowering also proves that each fixture seed and supported operation
advances the generated observation index exactly once, while expectations do
not; the final history length is therefore fixed by the checked scenario's
fixture and operation counts. Independently, successful execution of the Rails
Lean scenario actions is proved to append exactly one observation per
approval/create operation; the combined theorem equates both final history
positions for checked scenarios where both executions succeed.

## Proof obligations

1. **Totality / explicit rejection:** the Ruby converter implements explicit
   rejection for syntax outside its supported subset, with tests for selected
   unsupported forms. At the normalized JSON boundary, Lean functions are
   total; `parseAction_rejects_unknown_kind` and
   `parseAction_rejects_invalid_field_set` prove explicit rejection of unknown
   action tags and malformed action fields. Ruby/Prism parsing and emission
   are not kernel-proved.
2. **State correspondence:** a finite Ruby/Lean application state projects to
   the scalar Quint state fields used by the proof model.
3. **Step soundness:** approval transition correspondence is proved for the
   full finite approval state, including approved IDs, request rows, and the
   404 branch. Create correspondence is proved for replay, fresh accepted, and
   rejected calls. Row provenance and balance are preserved by every successful
   Lean scenario prefix; global key/ID and fixture invariants derive the create
   precondition at every such prefix. The Lean lowerer now transcribes both
   generated wrapper dispatchers: approval's peer/retry/balance branches and
   create's existing-row/fresh-balance/reject branches. Under the checked
   key/ID invariant, each transcription is proved equal to the finite app
   transition. The joint approval and create contract theorems pair those
   state/status steps with the exact ordered abstract effect labels for the
   admitted branches. CI compares each Ruby-emitted dispatcher line with its
   pinned template and checks that projection keeps the business guards and
   updates. `QuintHistory`, `recordQuintApproval`, and `recordQuintCreate`
   formalize the full history-field deltas in those action templates; the
   history correspondence theorems derive their equality from the joint
   app-state/effect correspondence. `QuintHistoryCounts` proves in Lean that
   appending to the modeled history lists projects to the same counter
   increments used by the proof projection, and that approval/create increments
   preserve the alignment predicate. The converter checks that each projected
   counter increment has exactly the same occurrence count as its source
   `.append` assignment in each individual action declaration. Veil proves the
   alignment invariant for the generated counter projection with the other
   five invariants. An AST snapshot regression
   test pins every action declaration emitted for the keyed balance-rejection
   module, including all history assignments. `Rails.QuintAst` additionally
   decodes both generated dispatchers and seven primitive leaf action ASTs.
   Kernel theorems prove recognized dispatchers have the expected branch
   semantics, required leaf guards/effect sequences are present, and exact
   ordered assignments for usage, status, approvals, request rows, approvers,
   idempotency keys, transaction depth, effect trace, and all eleven
   observation/history fields match the contract. A runtime integration check
   feeds it fresh Quint parser output and confirms altered dispatchers, leaf
   bodies, business assignments, effect events, and history values are
   rejected. The leaf proof checks assignment syntax but does not give a full
   denotational proof for every leaf action; the full AST digest still guards
   exact leaf bodies for the tested module. The external parser is
   trusted, and real SQL effects are not proved. The Lean run lowerer now
   rejects an approval if the request row is absent; `lowerRunActions_approval_row_present`
   proves every successful approval lowering meets the emitted Quint action's
   row-membership guard. The chronology lemmas prove an approval-only ID is
   included in fixture seeding, and that when an ID is created somewhere in
   the scenario, chronology requires an earlier create before its approval.
   `semanticFreshCreate_matches_rails` proves the one-step fresh-create case:
   under absent-key, fresh-ID, positive-days, and balanced-state premises,
   both the semantic step and Rails insert the row or reject without inserting,
   with matching status. `semanticSequenceWalk_rejected_request_cannot_be_approved`
   proves the abstract semantic walk rejects any later approval for a rejected
   ID. `semanticReplayCreate_matches_rails` proves a previously represented
   key with matching payload replays without adding a database row. The two
   valid-prefix preservation theorems and
   `executeActions_preserves_semanticCreateStateCorresponds` now lift the
   accepted-key-to-row relation across successful prefixes with arbitrary
   interleavings of creates, approvals, and expectations. This derives
   absent-key/fresh-ID premises for a not-yet-accepted pair and matching-payload
   rows for replay. `checkedScenario_prefix_semanticCreateStateCorresponds`
   establishes the relation from canonical fixture initialization for any
   successful prefix. `chronologyValid_approval_has_prior_create_or_fixture`
   packages the chronology result for each approval position: its request
   either has a prior create in the scenario or is an approval-only seeded
   fixture. This alone does not show that a prior create was accepted rather
   than rejected for balance. `semanticSequenceWalk_rejected_create_blocks_later_approval`
   proves that a fresh balance-rejected create followed by an approval of the
   same request ID makes the semantic suffix invalid. The new
   `semanticRejectedStateCorresponds` relation states that rejected IDs have
   no Rails rows and remain over balance. Local approval, fresh-create, and
   replay-create preservation lemmas are now composed by
   `executeActions_preserves_semanticCreateAndRejectedStateCorresponds`; its
   checked-scenario corollary carries both accepted-row and rejected-ID
   correspondence through every successful prefix from fixture initialization.
   This tracks the `semanticCreateStep` accumulator using the Rails usage
   state. `semanticSequenceWalk_approval_step` now decomposes each successful
   semantic approval suffix using the semantic walk's updated usage and
   approved IDs. A local Rails correspondence theorem proves those values
   match one Rails approval for an existing supported row.
   `executeActions_approvalOnly_preserves_semanticApprovalStateCorresponds`
   lifts the relation through approval-and-expectation suffixes when every
   approval row is already findable in the input state. The
   `checkedScenario_approvalOnly_matches_semanticApprovalState` corollary
   derives those rows from fixture seeding when the checked scenario contains
   no creates. The new state-returning `semanticSequenceRun` evaluator is
   proved equivalent to the Boolean walk and compositional over list
   concatenation. `checkedScenario_semantic_suffix_valid_at_position` derives
   an accepted semantic suffix from checked-scenario validity at any approval
   position, and
   `checkedScenario_approval_row_present_at_position_of_checked_semantics`
   consumes that suffix to rule out rejected IDs and prove a Rails row exists,
   provided the run-state create correspondence is supplied. The full
   `semanticRunStateCorresponds` packages usage/approval, accepted rows,
   rejected IDs, and seen-ID classification. Initial fixture state satisfies
   this relation; `approve_preserves_semanticRunStateCorresponds` and
   `create_preserves_semanticRunStateCorresponds` prove local preservation.
   `checkedScenario_executeActions_semanticRun_correspondence` now composes
   those local results by induction over arbitrary checked create/approval/
   expectation interleavings. Its full-execution corollary starts from the
   canonical fixture state and relates every successful Rails Lean execution
   to the final state of `semanticSequenceRun`. This proves the normalized
   scenario semantics against the Lean `ApplicationWorld`; it does not prove
   that the Ruby-emitted Quint actions implement that state machine, nor that
   every checked scenario's assertions are satisfiable.
   False source expectations are intentionally rejected by the executor. The Quint
   run lowerer delegates create and approval state updates to shared finite
   transitions. Lean proves those steps match Rails `ApplicationWorld`, and
   `lowerRunActions_world_matches_executeActions` plus
   `lowerScenarioState_world_matches_executeActions` prove final-state equality
   for successful checked runs, including fixture seeding and idempotency-key
   rows. This is a proof about the Lean run lowerer; emitted Quint
   module/action semantics are not imported into the kernel.
4. **Observations and failures:** accepted/rejected/forbidden/replayed branches
   agree on externally observed status and balance.
5. **Effects / transactions:** the abstract effect sequence for each supported
   branch is ordered and transaction-safe; writes are inside a closed
   transaction and replay/forbidden paths do not write. The run-lowering effect
   segments, including fixture inserts, are typed and composed in Lean; the
   accumulated trace is proved transaction-safe before its labels are emitted.
6. **Finite abstraction:** Lean proves every checked create uses request ID 1
   or 2 and employee/actor ID 1, every checked approval actor is 10 or 11, and
   the finite request decoder round-trips these identities. Per-prefix
   application transition theorems cover all these admitted cases. The fixed
   policy guard proof is parametric in total/request size given positive
   request size and balanced usage; the real Rails policy/tenure configuration
   remains an external correspondence assumption. `maxScenarioNat` is
   `10^12`, matching Ruby's literal limit; `checkScenario_rejects_total_above_max`,
   `checkScenario_rejects_requestDays_above_max`, and
   `checkedScenario_bounded_parameters` prove the checked IR cannot exceed it.
   The normalized-JSON integration test mutates each parameter to `10^12 + 1`
   and observes Lean reject it.
7. **Reproducibility:** repeated conversion is compared byte-for-byte for every
   repository example and each Quint, proof-Quint, and JSON output mode; the
   generated effect contract, proof projection, and CI checks are also
   deterministic and drift-detecting. Arbitrary converter inputs do not yet
   have a proved Ruby-emitter determinism theorem.

## Trust boundary

The normalized JSON boundary is validated in Lean and its scenario semantics
are executed against the Rails Lean model. `Rails.QuintAst` decodes the
external Quint parser's JSON for the extracted dispatchers and primitive leaf
actions. Kernel theorems prove that recognized dispatchers equal the expected
Lean expression and have the expected branch denotation; recognized leaves
contain the required guards and ordered effect sequences, and their exact
ordered assignments to modeled business fields, `effectTrace`, and all eleven
history fields match the contract. The integration check parses fresh
Ruby-emitted QNT with Quint and runs this Lean checker, but the external
parser's faithfulness to QNT text remains trusted. The leaf proof checks
assignment syntax rather than interpreting the complete action body as a
transition relation. The full-action digest test catches drift for the checked
sample but is not a kernel proof. Prism source
parsing, Ruby execution, Quint runtime behavior, SQL behavior, and trace
decoding also remain trusted. The history counter
projection is proved equivalent to list-length updates in Lean and checked
against source append counts, but the Ruby projection algorithm is not
kernel-proved. Therefore the full Ruby emitter-to-Rails refinement theorem is
still open.
