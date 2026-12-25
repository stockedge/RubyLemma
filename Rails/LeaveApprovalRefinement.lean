import Rails.TraceRefinement
import Rails.QuintCorrespondence

/-!
Concrete `WeakForwardSimulation` instance connecting the admitted sequential
Rails leave-approval application subset (`Rails.ApplicationWorld` +
`Rails.LeaveApproval` effect contract + `LeanRuby.Effect` transaction checker)
to the Quint template transition model in `Rails.QuintCorrespondence`.

Formalization boundary:
- Admitted operations: finite `create` (authorized owner, positive request days,
  key/ID consistency) and `approve` (actor ID 10 or 11, existing request row),
  plus arbitrary concrete `.internal` stutters that preserve `world` and emit
  only closed transaction-safe internal effect logs.
- Not claimed: arbitrary Ruby dynamic dispatch, reflection, arbitrary SQL/ORM
  queries, or concurrent database isolation schedules.
-/

namespace Rails.LeaveApprovalRefinement

open Rails.TraceRefinement
open Rails.QuintCorrespondence
open LeanRuby.Effect

inductive VisibleEvent where
  | create (requestId requestDays : Nat) (key : String)
      (status usedAfter : Nat) (effects : List String)
  | approve (actorId requestId : Nat)
      (status usedAfter : Nat) (effects : List String)
  deriving Repr, BEq, DecidableEq

def VisibleEvent.effects : VisibleEvent → List String
  | .create _ _ _ _ _ effects => effects
  | .approve _ _ _ _ effects => effects

def createConsistent (requestId requestDays : Nat) (key : String)
    (state : Rails.ApplicationWorld.State) : Prop :=
  match Rails.RequestCreation.findByKey key state.requests with
  | some row => row.id = requestId ∧ row.requestedDays = requestDays
  | none => requestId ∉ state.requests.map Rails.RequestCreation.RequestRow.id

def fixedCreateConfig (totalDays usedDays requestDays : Nat) :
    Rails.RequestCreation.Config := {
  owner := finiteOwner
  actor := finiteOwner
  totalDays := totalDays
  usedDays := usedDays
  requestDays := requestDays
  tenureMonths := 12
  policy := ⟨5, 6, false⟩
}

def fixedAppApproveConfig (actorId totalDays : Nat) :
    Rails.ApprovalWorld.Config := {
  owner := finiteOwner
  actor := actorForId actorId
  totalDays := totalDays
  requestDays := 1
  tenureMonths := 12
  policy := ⟨5, 6, false⟩
}

structure ConcreteState (totalDays : Nat) where
  world : Rails.ApplicationWorld.State
  transactionStore : Nat
  effectLog : List String
  lastStatus : Nat
  withinTotal : world.usedDays ≤ totalDays
  positiveRequests : ∀ row ∈ world.requests, 0 < row.requestedDays

def ConcreteStep (totalDays : Nat) (s : ConcreteState totalDays)
    (event : TraceEvent VisibleEvent) (s' : ConcreteState totalDays) : Prop :=
  match event with
  | .internal =>
      ∃ internalEffects internalCommands nextStore,
        decodeRailsEffectTrace internalEffects = .ok internalCommands ∧
        transactionSafe false (internalCommands.map TransactionCommand.event) = true ∧
        runTransactionCommands (.outside 0) internalCommands = some (.outside nextStore) ∧
        s'.world = s.world ∧
        s'.transactionStore = nextStore ∧
        s'.effectLog = s.effectLog ++ internalEffects
  | .visible (.create requestId requestDays key status usedAfter effects) =>
      0 < requestDays ∧
      createConsistent requestId requestDays key s.world ∧
      let replay := match Rails.RequestCreation.findByKey key s.world.requests with
        | some row => decide (row.id == requestId && row.requestedDays == requestDays)
        | none => false
      let fits := decide (s.world.usedDays + requestDays ≤ totalDays)
      let stepResult := Rails.ApplicationWorld.create
        (fixedCreateConfig totalDays s.world.usedDays requestDays) requestId key s.world
      status = applicationStatusNumber stepResult.2 ∧
      usedAfter = stepResult.1.usedDays ∧
      effects = (Rails.LeaveApproval.creationEffects true true replay fits).map
        Rails.LeaveApproval.effectLabel ∧
      s'.world = stepResult.1 ∧
      s'.lastStatus = status ∧
      s'.effectLog = s.effectLog ++ effects
  | .visible (.approve actorId requestId status usedAfter effects) =>
      (actorId = 10 ∨ actorId = 11) ∧
      ∃ row, s.world.requests.find? (fun candidate => candidate.id == requestId) = some row ∧
        let alreadyApproved := decide (requestId ∈ s.world.approvedRequestIds)
        let stepResult := Rails.ApplicationWorld.approve
          (fixedAppApproveConfig actorId totalDays) requestId s.world
        status = applicationStatusNumber stepResult.2 ∧
        usedAfter = stepResult.1.usedDays ∧
        effects = (Rails.LeaveApproval.approvalEffects
          (fixedApprovalEffectConfig actorId totalDays row.requestedDays)
          (fixedApprovalEffectState s.world.usedDays alreadyApproved)).map
            Rails.LeaveApproval.effectLabel ∧
        s'.world = stepResult.1 ∧
        s'.lastStatus = status ∧
        s'.effectLog = s.effectLog ++ effects

def concreteSystem (totalDays : Nat) :
    System (ConcreteState totalDays) (TraceEvent VisibleEvent) where
  step := ConcreteStep totalDays

def QuintStep (totalDays : Nat) (a : Rails.ApplicationWorld.State)
    (event : VisibleEvent) (a' : Rails.ApplicationWorld.State) : Prop :=
  a.usedDays ≤ totalDays ∧
  (∀ row ∈ a.requests, 0 < row.requestedDays) ∧
  match event with
  | .create requestId requestDays key status usedAfter effects =>
      0 < requestDays ∧
      createConsistent requestId requestDays key a ∧
      let replay := match Rails.RequestCreation.findByKey key a.requests with
        | some row => decide (row.id == requestId && row.requestedDays == requestDays)
        | none => false
      let fits := decide (a.usedDays + requestDays ≤ totalDays)
      let qStep := quintCreateTemplateAction totalDays requestDays requestId key a
      a' = qStep.1 ∧
      status = qStep.2 ∧
      usedAfter = qStep.1.usedDays ∧
      effects = emittedQuintCreationEffectLabels true true replay fits
  | .approve actorId requestId status usedAfter effects =>
      (actorId = 10 ∨ actorId = 11) ∧
      ∃ row, a.requests.find? (fun candidate => candidate.id == requestId) = some row ∧
        let alreadyApproved := decide (requestId ∈ a.approvedRequestIds)
        let fits := decide (a.usedDays + row.requestedDays ≤ totalDays)
        let qStep := quintApprovalTemplateAction actorId totalDays requestId a
        a' = qStep.1 ∧
        status = qStep.2 ∧
        usedAfter = qStep.1.usedDays ∧
        effects = emittedQuintApprovalEffectLabels (quintApprovalAuthorized actorId)
          alreadyApproved fits

def quintSystem (totalDays : Nat) : System Rails.ApplicationWorld.State VisibleEvent where
  step := QuintStep totalDays

def relates (totalDays : Nat) (c : ConcreteState totalDays)
    (a : Rails.ApplicationWorld.State) : Prop :=
  c.world = a

theorem railsConcreteRefinesQuint (totalDays : Nat) :
    WeakForwardSimulation (concreteSystem totalDays) (quintSystem totalDays)
      (relates totalDays) where
  internal_stutters := by
    intro cBefore aBefore cAfter hRel hStep
    rcases hStep with ⟨_, _, _, _, _, _, hWorld, _⟩
    exact hWorld.trans hRel
  visible_simulates := by
    intro cBefore aBefore event cAfter hRel hStep
    subst aBefore
    cases event with
    | create requestId requestDays key status usedAfter effects =>
        rcases hStep with ⟨hPos, hCons, hStatus, hUsed, hEffects, hWorld, _, _⟩
        have hRefine := fixed_policy_application_create_transaction_refinement
          totalDays cBefore.world.usedDays requestDays requestId key cBefore.world
          cBefore.withinTotal hPos rfl hCons
        rcases hRefine with ⟨hMatch, _, _, _⟩
        have hStateEq :
            applicationCreateProjection
              (Rails.ApplicationWorld.create
                (fixedCreateConfig totalDays cBefore.world.usedDays requestDays)
                requestId key cBefore.world) =
              quintCreateTemplateAction totalDays requestDays requestId key cBefore.world :=
          congrArg Prod.fst hMatch
        have hEffEq :
            (Rails.LeaveApproval.creationEffects true true
              (match Rails.RequestCreation.findByKey key cBefore.world.requests with
              | some row => decide (row.id == requestId && row.requestedDays == requestDays)
              | none => false)
              (decide (cBefore.world.usedDays + requestDays ≤ totalDays))).map
                Rails.LeaveApproval.effectLabel =
              emittedQuintCreationEffectLabels true true
                (match Rails.RequestCreation.findByKey key cBefore.world.requests with
                | some row => decide (row.id == requestId && row.requestedDays == requestDays)
                | none => false)
                (decide (cBefore.world.usedDays + requestDays ≤ totalDays)) :=
          congrArg Prod.snd hMatch
        have hWorldStep :
            (Rails.ApplicationWorld.create
              (fixedCreateConfig totalDays cBefore.world.usedDays requestDays)
              requestId key cBefore.world).1 =
              (quintCreateTemplateAction totalDays requestDays requestId key cBefore.world).1 := by
          have := congrArg Prod.fst hStateEq
          simpa [applicationCreateProjection] using this
        have hStatusStep :
            applicationStatusNumber
              (Rails.ApplicationWorld.create
                (fixedCreateConfig totalDays cBefore.world.usedDays requestDays)
                requestId key cBefore.world).2 =
              (quintCreateTemplateAction totalDays requestDays requestId key cBefore.world).2 := by
          have := congrArg Prod.snd hStateEq
          simpa [applicationCreateProjection] using this
        refine ⟨(quintCreateTemplateAction totalDays requestDays requestId key cBefore.world).1,
          ?_, ?_⟩
        · refine ⟨cBefore.withinTotal, cBefore.positiveRequests, hPos, hCons, rfl, ?_, ?_, ?_⟩
          · exact hStatus.trans hStatusStep
          · rw [hUsed, hWorldStep]
          · exact hEffects.trans hEffEq
        · exact hWorld.trans hWorldStep
    | approve actorId requestId status usedAfter effects =>
        rcases hStep with ⟨hActor, row, hRow, hStatus, hUsed, hEffects, hWorld, _, _⟩
        have hRefine := fixed_policy_application_approval_transaction_refinement
          actorId totalDays requestId row cBefore.world hActor cBefore.withinTotal
          cBefore.positiveRequests hRow
        rcases hRefine with ⟨hMatch, _, _, _⟩
        have hStateEq :
            applicationStepProjection
              (Rails.ApplicationWorld.approve
                (fixedAppApproveConfig actorId totalDays) requestId cBefore.world) =
              quintApprovalTemplateAction actorId totalDays requestId cBefore.world :=
          congrArg Prod.fst hMatch
        have hEffEq :
            (Rails.LeaveApproval.approvalEffects
              (fixedApprovalEffectConfig actorId totalDays row.requestedDays)
              (fixedApprovalEffectState cBefore.world.usedDays
                (decide (requestId ∈ cBefore.world.approvedRequestIds)))).map
                  Rails.LeaveApproval.effectLabel =
              emittedQuintApprovalEffectLabels (quintApprovalAuthorized actorId)
                (decide (requestId ∈ cBefore.world.approvedRequestIds))
                (decide (cBefore.world.usedDays + row.requestedDays ≤ totalDays)) :=
          congrArg Prod.snd hMatch
        have hWorldStep :
            (Rails.ApplicationWorld.approve
              (fixedAppApproveConfig actorId totalDays) requestId cBefore.world).1 =
              (quintApprovalTemplateAction actorId totalDays requestId cBefore.world).1 := by
          have := congrArg Prod.fst hStateEq
          simpa [applicationStepProjection] using this
        have hStatusStep :
            applicationStatusNumber
              (Rails.ApplicationWorld.approve
                (fixedAppApproveConfig actorId totalDays) requestId cBefore.world).2 =
              (quintApprovalTemplateAction actorId totalDays requestId cBefore.world).2 := by
          have := congrArg Prod.snd hStateEq
          simpa [applicationStepProjection] using this
        refine ⟨(quintApprovalTemplateAction actorId totalDays requestId cBefore.world).1,
          ?_, ?_⟩
        · refine ⟨cBefore.withinTotal, cBefore.positiveRequests, hActor, row, hRow, rfl, ?_, ?_, ?_⟩
          · exact hStatus.trans hStatusStep
          · rw [hUsed, hWorldStep]
          · exact hEffects.trans hEffEq
        · exact hWorld.trans hWorldStep

def effectTraceClosedAndSafe (labels : List String) : Prop :=
  ∃ cmds finalStore,
    decodeRailsEffectTrace labels = .ok cmds ∧
    transactionSafe false (cmds.map TransactionCommand.event) = true ∧
    runTransactionCommands (.outside 0) cmds = some (.outside finalStore)

def visibleEventsTransactionSafe (events : List VisibleEvent) : Prop :=
  ∀ event ∈ events, effectTraceClosedAndSafe event.effects

theorem quintStep_preserves_invariants_and_safe_effects
    (totalDays : Nat) (a a' : Rails.ApplicationWorld.State) (event : VisibleEvent)
    (hStep : (quintSystem totalDays).step a event a') :
    a'.usedDays ≤ totalDays ∧ effectTraceClosedAndSafe event.effects := by
  rcases hStep with ⟨hWithin, hPositive, hBody⟩
  cases event with
  | create requestId requestDays key status usedAfter effects =>
      rcases hBody with ⟨hPos, hCons, hNext, _, _, hEffects⟩
      have hBalance :
          (quintCreateTemplateAction totalDays requestDays requestId key a).1.usedDays ≤
            totalDays := by
        have hEq := fixed_policy_application_create_matches_template_action
          totalDays a.usedDays requestDays requestId key a hWithin hPos rfl hCons
        have hWorldEq :
            (Rails.ApplicationWorld.create
              (fixedCreateConfig totalDays a.usedDays requestDays) requestId key a).1 =
              (quintCreateTemplateAction totalDays requestDays requestId key a).1 := by
          have := congrArg Prod.fst hEq
          simpa [applicationCreateProjection, fixedCreateConfig] using this
        rw [← hWorldEq]
        exact Rails.ApplicationWorld.create_preserves_balance
          (fixedCreateConfig totalDays a.usedDays requestDays) requestId key a hWithin
      have hTx := emittedQuintCreation_labels_transaction_refinement true true
        (match Rails.RequestCreation.findByKey key a.requests with
          | some row => decide (row.id == requestId && row.requestedDays == requestDays)
          | none => false)
        (decide (a.usedDays + requestDays ≤ totalDays))
      refine ⟨?_, ?_⟩
      · simpa [hNext] using hBalance
      · subst effects
        exact ⟨_, _, hTx.1, hTx.2.1, hTx.2.2⟩
  | approve actorId requestId status usedAfter effects =>
      rcases hBody with ⟨hActor, row, hRow, hNext, _, _, hEffects⟩
      have hBalance :
          (quintApprovalTemplateAction actorId totalDays requestId a).1.usedDays ≤
            totalDays := by
        have hEq := fixed_policy_application_approval_matches_template_action
          actorId totalDays requestId a hActor hWithin hPositive
        have hWorldEq :
            (Rails.ApplicationWorld.approve
              (fixedAppApproveConfig actorId totalDays) requestId a).1 =
              (quintApprovalTemplateAction actorId totalDays requestId a).1 := by
          have := congrArg Prod.fst hEq
          simpa [applicationStepProjection, fixedAppApproveConfig] using this
        rw [← hWorldEq]
        exact Rails.ApplicationWorld.approve_preserves_balance
          (fixedAppApproveConfig actorId totalDays) requestId a hWithin rfl
      have hTx := emittedQuintApproval_labels_transaction_refinement
        (quintApprovalAuthorized actorId)
        (decide (requestId ∈ a.approvedRequestIds))
        (decide (a.usedDays + row.requestedDays ≤ totalDays))
      refine ⟨?_, ?_⟩
      · simpa [hNext] using hBalance
      · subst effects
        exact ⟨_, _, hTx.1, hTx.2.1, hTx.2.2⟩

theorem quintExecutes_preserves_trace_safety
    (totalDays : Nat) (labels : List VisibleEvent)
    (a a' : Rails.ApplicationWorld.State)
    (hExec : Executes (quintSystem totalDays) labels a a') :
    visibleEventsTransactionSafe labels := by
  induction hExec with
  | nil _ =>
      intro event hMem
      cases hMem
  | cons head _ ih =>
      intro event hMem
      rcases List.mem_cons.mp hMem with rfl | hTail
      · exact (quintStep_preserves_invariants_and_safe_effects totalDays _ _ _ head).2
      · exact ih event hTail

/-- Any finite concrete execution of the admitted Rails subset (with arbitrary
    internal read/stutter steps interleaved) maps to a Quint visible trace
    whose every operation decodes to a closed, transaction-safe effect trace. -/
theorem railsConcrete_preserves_visible_trace_safety
    (totalDays : Nat)
    {events : List (TraceEvent VisibleEvent)}
    {cBefore cAfter : ConcreteState totalDays}
    (hExec : Executes (concreteSystem totalDays) events cBefore cAfter) :
    visibleEventsTransactionSafe (visibleTrace events) :=
  weakForwardSimulation_preserves_trace_safety
    (railsConcreteRefinesQuint totalDays)
    visibleEventsTransactionSafe
    (fun labels a a' hAbstract => quintExecutes_preserves_trace_safety totalDays labels a a' hAbstract)
    rfl
    hExec

/-- Any finite concrete execution preserves `world.usedDays ≤ totalDays` and
    reaches an abstract Quint state matching `cAfter.world`. -/
theorem railsConcrete_preserves_within_balance
    (totalDays : Nat)
    {events : List (TraceEvent VisibleEvent)}
    {cBefore cAfter : ConcreteState totalDays}
    (hExec : Executes (concreteSystem totalDays) events cBefore cAfter) :
    cAfter.world.usedDays ≤ totalDays ∧
    ∃ aAfter,
      Executes (quintSystem totalDays) (visibleTrace events) cBefore.world aAfter ∧
      cAfter.world = aAfter := by
  obtain ⟨aAfter, hAbstractExec, hRelAfter⟩ :=
    weakForwardSimulation_executes (railsConcreteRefinesQuint totalDays) rfl hExec
  exact ⟨cAfter.withinTotal, aAfter, hAbstractExec, hRelAfter⟩

end Rails.LeaveApprovalRefinement
