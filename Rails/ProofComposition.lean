import Rails.EffectBridge
import Rails.LeaveApprovalRefinement

/-!
# End-to-end proof composition for the limited leave-approval subset

This module composes the existing link theorems; it does not introduce a new
Ruby, Rails, SQL, or Gem semantics.

The chain starts at the executable Level 2 `Effect.Program` produced for the
admitted `create`/`approve` controller fragment and ends at the approved safety
property for the finite `ConcreteState` model:

* `railsCreateEffectProgram_refines_concreteSystem` and
  `railsApproveEffectProgram_refines_concreteSystem` connect the executable
  effect program to the concrete finite Rails transition.
* `railsConcreteRefinesQuint` is the weak forward simulation from the concrete
  finite Rails transition to the Quint-shaped abstract transition.
* `quintExecutes_preserves_trace_safety` and
  `railsConcrete_preserves_visible_trace_safety` preserve the ordered,
  transaction-safe effect trace.
* `railsConcrete_preserves_within_balance` preserves the owner balance bound.

The theorem is deliberately limited to the admitted finite subset. It does not
claim whole-program Ruby/Rails/ActiveRecord/SQL equivalence. Unmodeled effects
(`httpGet`, `readClock`, `enqueueJob`) fail closed in
`Rails.EffectBridge.rails_effect_external_boundary_isolated`; arbitrary
controller code, callbacks, validations, database engines, and concurrent
transactions remain outside this kernel theorem and are reported by the
machine-readable composition manifest.
-/

namespace Rails.ProofComposition

open LeanRuby.Effect
open Rails.TraceRefinement
open Rails.LeaveApprovalRefinement
open Rails.EffectBridge
open Rails.QuintCorrespondence

/-- The approved balance property for the limited subset: the owner's shared
usage never exceeds the annual leave total. -/
def WithinBalance (totalDays : Nat) (s : ConcreteState totalDays) : Prop :=
  s.world.usedDays ≤ totalDays

/-- The approved effect-trace property: every visible operation has a closed,
ordered, transaction-safe effect trace. -/
def TraceSafe (events : List (TraceEvent VisibleEvent)) : Prop :=
  visibleEventsTransactionSafe (visibleTrace events)

/-! ## Nonempty input-domain witnesses

The composition manifest requires a concrete inhabitant for every proved
input domain. These witnesses are deliberately small and neutral: an empty
finite create world, a finite approval world with one request row, and the
empty finite execution. They are kernel checked by the manifest binding step;
they are not new end-to-end theorems. -/

/-- Empty finite application world used to witness the create input domain. -/
def witnessWorld : Rails.ApplicationWorld.State := ⟨0, [], []⟩

/-- A finite create state with no requests and no consumed leave. -/
def witnessCreateState : ConcreteState 10 :=
  { world := witnessWorld
    transactionStore := 0
    effectLog := []
    lastStatus := 0
    withinTotal := by decide
    positiveRequests := by
      intro row hrow
      simp [witnessWorld] at hrow }

/-- One finite request row used to witness the approve input domain. -/
def witnessApproveRow : Rails.RequestCreation.RequestRow :=
  ⟨7, 3, "witness"⟩

/-- A finite approval world with one request row and no consumed leave. -/
def witnessApproveWorld : Rails.ApplicationWorld.State :=
  ⟨0, [], [witnessApproveRow]⟩

/-- A finite approve state with one request row. -/
def witnessApproveState : ConcreteState 10 :=
  { world := witnessApproveWorld
    transactionStore := 0
    effectLog := []
    lastStatus := 0
    withinTotal := by decide
    positiveRequests := by
      intro row hrow
      simp [witnessApproveWorld, witnessApproveRow] at hrow
      subst row
      decide }

/-- The empty finite execution is a concrete inhabitant of the finite-trace
input domain. -/
theorem witness_empty_execution :
    Executes (concreteSystem 10) [] witnessCreateState witnessCreateState :=
  .nil witnessCreateState

/-- Concrete create preconditions: a positive request in the empty finite
world with a fresh idempotency key. -/
theorem witness_create_precondition :
    0 < 3 ∧ createConsistent 7 3 "witness" witnessWorld := by
  constructor
  · decide
  · simp [createConsistent, witnessWorld, Rails.RequestCreation.findByKey]

/-- Concrete approve preconditions: actor 10 over the single finite request
row of `witnessApproveWorld`. -/
theorem witness_approve_precondition :
    (10 = 10 ∨ 10 = 11) ∧
      witnessApproveWorld.requests.find? (fun row => row.id == 7) =
        some witnessApproveRow := by
  constructor
  · exact Or.inl rfl
  · decide

/-- Finite-trace composition of the existing link theorems. Any finite
execution of the admitted concrete subset (including internal read/stutter
steps) preserves the balance bound and the closed transaction-safe trace, and
is matched by an abstract Quint execution with the same visible labels.

This is the reusable composition theorem: the two implementation-level
theorems below instantiate it with the executable `Effect.Program` for `create`
and `approve`. -/
theorem limitedSubset_trace_composition
    (totalDays : Nat)
    {events : List (TraceEvent VisibleEvent)}
    {cBefore cAfter : ConcreteState totalDays}
    (hExec : Executes (concreteSystem totalDays) events cBefore cAfter) :
    WithinBalance totalDays cAfter ∧
    TraceSafe events ∧
    ∃ aAfter : Rails.ApplicationWorld.State,
      Executes (quintSystem totalDays) (visibleTrace events) cBefore.world aAfter ∧
      cAfter.world = aAfter := by
  have hBalance :=
    railsConcrete_preserves_within_balance totalDays hExec
  have hTrace :=
    railsConcrete_preserves_visible_trace_safety totalDays hExec
  obtain ⟨aAfter, hAbstract, hRel⟩ :=
    weakForwardSimulation_executes (railsConcreteRefinesQuint totalDays)
      (by rfl : relates totalDays cBefore cBefore.world) hExec
  exact ⟨by simpa [WithinBalance] using hBalance.1, hTrace, aAfter, hAbstract, hRel⟩

/-- Executable create program composed end to end.

Starting from the Level 2 `Effect.Program` run under
`strictTransactionHandler`, this theorem returns the observable status,
ordered effect labels, the concrete finite Rails step, the abstract Quint
execution, and both approved safety properties. -/
theorem createProgram_end_to_end_safety
    (totalDays requestDays requestId : Nat) (key : String)
    (s : ConcreteState totalDays)
    (hPos : 0 < requestDays)
    (hCons : createConsistent requestId requestDays key s.world) :
    ∃ (finalTrace : List Event)
      (s' : ConcreteState totalDays)
      (a' : Rails.ApplicationWorld.State)
      (effects : List String),
      let replay := match Rails.RequestCreation.findByKey key s.world.requests with
        | some row => decide (row.id == requestId && row.requestedDays == requestDays)
        | none => false
      let stepResult := Rails.ApplicationWorld.create
        (fixedCreateConfig totalDays s.world.usedDays requestDays) requestId key s.world
      let status := Rails.QuintCorrespondence.applicationStatusNumber stepResult.2
      effects = (Rails.LeaveApproval.creationEffects true true replay
        (decide (s.world.usedDays + requestDays ≤ totalDays))).map
          Rails.LeaveApproval.effectLabel ∧
      run (strictTransactionHandler (railsCreateAdapter totalDays requestDays requestId key))
          16 (railsCreateEffectProgram totalDays s.world.usedDays requestDays replay)
          ⟨.outside s.world, []⟩ =
        .returned (status, stepResult.1.usedDays) ⟨.outside stepResult.1, finalTrace⟩ ∧
      transactionSafe false finalTrace = true ∧
      finalTrace.filterMap railsEventLabel = effects ∧
      ConcreteStep totalDays s
        (.visible (.create requestId requestDays key status stepResult.1.usedDays effects)) s' ∧
      Executes (quintSystem totalDays)
        [.create requestId requestDays key status stepResult.1.usedDays effects] s.world a' ∧
      s'.world = a' ∧
      WithinBalance totalDays s' ∧
      TraceSafe [.visible (.create requestId requestDays key status stepResult.1.usedDays effects)] := by
  dsimp only
  obtain ⟨finalTrace, hRun, hSafe, hLabels, _hClosed, s', hStep⟩ :=
    railsCreateEffectProgram_refines_concreteSystem totalDays requestDays requestId key s hPos hCons
  let replay := match Rails.RequestCreation.findByKey key s.world.requests with
    | some row => decide (row.id == requestId && row.requestedDays == requestDays)
    | none => false
  let stepResult := Rails.ApplicationWorld.create
    (fixedCreateConfig totalDays s.world.usedDays requestDays) requestId key s.world
  let status := Rails.QuintCorrespondence.applicationStatusNumber stepResult.2
  let event : TraceEvent VisibleEvent :=
    .visible (.create requestId requestDays key status stepResult.1.usedDays
      ((Rails.LeaveApproval.creationEffects true true replay
        (decide (s.world.usedDays + requestDays ≤ totalDays))).map
          Rails.LeaveApproval.effectLabel))
  have hStep' : (concreteSystem totalDays).step s event s' := by
    dsimp only [event, replay, stepResult, status]
    exact hStep
  have hExec : Executes (concreteSystem totalDays) [event] s s' :=
    .cons hStep' (.nil s')
  obtain ⟨hWithin, hTraceSafe, a', hAbstract, hRel⟩ :=
    limitedSubset_trace_composition totalDays hExec
  refine ⟨finalTrace, s', a',
    (Rails.LeaveApproval.creationEffects true true replay
      (decide (s.world.usedDays + requestDays ≤ totalDays))).map
        Rails.LeaveApproval.effectLabel,
    rfl, ?_, hSafe, hLabels, ?_, ?_, hRel, hWithin, ?_⟩
  · exact hRun
  · dsimp only [event, replay, stepResult, status]
    change ConcreteStep totalDays s
      (.visible (.create requestId requestDays key
        (applicationStatusNumber stepResult.2) stepResult.1.usedDays
        ((Rails.LeaveApproval.creationEffects true true replay
          (decide (s.world.usedDays + requestDays ≤ totalDays))).map
            Rails.LeaveApproval.effectLabel))) s'
    exact hStep
  · dsimp only [event, replay, stepResult, status, visibleTrace]
    exact hAbstract
  · simpa only [event, replay, stepResult, status, TraceSafe, visibleTrace] using hTraceSafe

/-- Executable approve program composed end to end.

The actor must be one of the finite admitted IDs (10 manager, 11 peer).  The
existing authorization link theorem decides the branch; a peer is denied and a
manager is subject to the balance guard.  The conclusion is the same approved
safety property as the create theorem. -/
theorem approveProgram_end_to_end_safety
    (actorId totalDays requestId : Nat) (row : Rails.RequestCreation.RequestRow)
    (s : ConcreteState totalDays)
    (hActor : actorId = 10 ∨ actorId = 11)
    (hRow : s.world.requests.find? (fun candidate => candidate.id == requestId) = some row) :
    ∃ (finalTrace : List Event)
      (s' : ConcreteState totalDays)
      (a' : Rails.ApplicationWorld.State)
      (effects : List String),
      let alreadyApproved := decide (requestId ∈ s.world.approvedRequestIds)
      let stepResult := Rails.ApplicationWorld.approve
        (fixedAppApproveConfig actorId totalDays) requestId s.world
      let status := Rails.QuintCorrespondence.applicationStatusNumber stepResult.2
      effects = (Rails.LeaveApproval.approvalEffects
        (fixedApprovalEffectConfig actorId totalDays row.requestedDays)
        (fixedApprovalEffectState s.world.usedDays alreadyApproved)).map
          Rails.LeaveApproval.effectLabel ∧
      run (strictTransactionHandler (railsApproveAdapter actorId totalDays requestId))
          16 (railsApproveEffectProgram actorId totalDays s.world.usedDays row.requestedDays
            alreadyApproved)
          ⟨.outside s.world, []⟩ =
        .returned (status, stepResult.1.usedDays) ⟨.outside stepResult.1, finalTrace⟩ ∧
      transactionSafe false finalTrace = true ∧
      finalTrace.filterMap railsEventLabel = effects ∧
      ConcreteStep totalDays s
        (.visible (.approve actorId requestId status stepResult.1.usedDays effects)) s' ∧
      Executes (quintSystem totalDays)
        [.approve actorId requestId status stepResult.1.usedDays effects] s.world a' ∧
      s'.world = a' ∧
      WithinBalance totalDays s' ∧
      TraceSafe [.visible (.approve actorId requestId status stepResult.1.usedDays effects)] ∧
      actorId ≠ finiteOwner.employeeId := by
  dsimp only
  obtain ⟨finalTrace, hRun, hSafe, hLabels, _hClosed, s', hStep⟩ :=
    railsApproveEffectProgram_refines_concreteSystem actorId totalDays requestId row s hActor hRow
  let alreadyApproved := decide (requestId ∈ s.world.approvedRequestIds)
  let stepResult := Rails.ApplicationWorld.approve
    (fixedAppApproveConfig actorId totalDays) requestId s.world
  let status := Rails.QuintCorrespondence.applicationStatusNumber stepResult.2
  let event : TraceEvent VisibleEvent :=
    .visible (.approve actorId requestId status stepResult.1.usedDays
      ((Rails.LeaveApproval.approvalEffects
        (fixedApprovalEffectConfig actorId totalDays row.requestedDays)
        (fixedApprovalEffectState s.world.usedDays alreadyApproved)).map
          Rails.LeaveApproval.effectLabel))
  have hStep' : (concreteSystem totalDays).step s event s' := by
    dsimp only [event, alreadyApproved, stepResult, status]
    exact hStep
  have hExec : Executes (concreteSystem totalDays) [event] s s' :=
    .cons hStep' (.nil s')
  obtain ⟨hWithin, hTraceSafe, a', hAbstract, hRel⟩ :=
    limitedSubset_trace_composition totalDays hExec
  refine ⟨finalTrace, s', a',
    (Rails.LeaveApproval.approvalEffects
      (fixedApprovalEffectConfig actorId totalDays row.requestedDays)
      (fixedApprovalEffectState s.world.usedDays alreadyApproved)).map
        Rails.LeaveApproval.effectLabel,
    rfl, ?_, hSafe, hLabels, ?_, ?_, hRel, hWithin, ?_, ?_⟩
  · exact hRun
  · dsimp only [event, alreadyApproved, stepResult, status]
    change ConcreteStep totalDays s
      (.visible (.approve actorId requestId
        (applicationStatusNumber stepResult.2) stepResult.1.usedDays
        ((Rails.LeaveApproval.approvalEffects
          (fixedApprovalEffectConfig actorId totalDays row.requestedDays)
          (fixedApprovalEffectState s.world.usedDays alreadyApproved)).map
            Rails.LeaveApproval.effectLabel))) s'
    exact hStep
  · dsimp only [event, alreadyApproved, stepResult, status, visibleTrace]
    exact hAbstract
  · simpa only [event, alreadyApproved, stepResult, status, TraceSafe, visibleTrace] using hTraceSafe
  · rcases hActor with rfl | rfl <;> decide

/-- The finite admitted approval IDs are never the finite owner used by the
create workflow.  This conjoins the authorization decision theorem with the
composition subset's actor restriction; it is not a statement about arbitrary
Ruby roles. -/
theorem admitted_approver_is_not_owner
    (actorId : Nat) (hActor : actorId = 10 ∨ actorId = 11) :
    actorId ≠ finiteOwner.employeeId := by
  rcases hActor with rfl | rfl <;> decide

end Rails.ProofComposition
