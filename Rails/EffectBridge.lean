import LeanRuby.Effect.TransactionalHandler
import LeanRuby.Effect.RailsTrace
import Rails.LeaveApprovalRefinement

/-!
# Level 2 Effect Program ↔ Rails LeaveApproval Refinement Bridge

Connects Level 1 pure Core predicates (`LeanRuby.CoreToRuby.evalCore` via
`Program.coreCall`) and Level 2 transactional effect programs
(`LeanRuby.Effect.Program` executed by `strictTransactionHandler`) to the
concrete Rails refinement model in `Rails.LeaveApprovalRefinement`.

Modeled boundaries:
- Level 1 pure predicates (`railsAuthCoreProg`, `railsPolicyCoreProg`) evaluated
  by `evalCore` inside `Program.coreCall`.
- Level 2 database/transaction primitives (`beginTransaction`, `databaseRead`,
  `databaseExecute`, `commitTransaction`, `rollbackTransaction`, `raise`) over
  `TransactionState Rails.ApplicationWorld.State`.
- Finite-trace alignment between emitted Level 2 `Event`s,
  `LeanRuby.Effect.RailsTrace.decodeRailsEffectTrace`, `ConcreteStep`, and
  `WeakForwardSimulation` (`railsConcreteRefinesQuint`) into Quint.

Unmodeled external boundaries (explicitly excluded / fail-closed):
- `httpGet`, `readClock`, `enqueueJob` fail closed in `strictTransactionHandler`
  without mutating `Rails.ApplicationWorld.State`.
- Arbitrary SQL queries, ActiveRecord callbacks/validations, HTTP transport,
  wall-clock nondeterminism, and concurrent DB isolation schedules are outside
  this formal model and remain covered only by differential/integration tests.
-/

namespace Rails.EffectBridge

open LeanRuby.CoreToRuby
open LeanRuby.Effect
open Examples.Authorization
open Examples.PaidLeave
open Rails.QuintCorrespondence
open Rails.LeaveApprovalRefinement
open Rails.TraceRefinement

/-- Level 1 pure Core authorization check (`actor_id == 10`). -/
def railsAuthCoreProg : Prog :=
  { adts := []
    decls :=
      [ { name := "rails_auth"
          params := [⟨"actor_id", .int⟩]
          retTy := .bool
          body := .prim .intEq [.var "actor_id", .lit (.int 10)] } ] }

/-- Level 1 pure Core leave-balance guard (`used + request_days <= total_days`). -/
def railsPolicyCoreProg : Prog :=
  { adts := []
    decls :=
      [ { name := "rails_policy"
          params := [⟨"used", .int⟩, ⟨"request_days", .int⟩, ⟨"total_days", .int⟩]
          retTy := .bool
          body := .prim .intLe
            [.prim .intAdd [.var "used", .var "request_days"], .var "total_days"] } ] }

theorem railsAuthCore_sound (actorId : Nat) :
    evalCore railsAuthCoreProg 4 []
        (.call "rails_auth" [.lit (.int (actorId : Int))]) =
      .ok (.bool (quintApprovalAuthorized actorId)) := by
  have hEq : decide ((actorId : Int) = 10) = (actorId == 10) := by
    by_cases h : actorId = 10
    · subst h; simp
    · have hInt : (actorId : Int) ≠ 10 := by omega
      simp [h, hInt]
  simpa [railsAuthCoreProg, quintApprovalAuthorized, evalCore, coreSemantics,
    Semantics.eval, Semantics.evalList, Program.findDecl?, bindMany, lookupEnv,
    evalLit, evalPrim, bind, Except.bind] using
    congrArg (fun b => (Except.ok (Val.bool b) : Except String Val)) hEq

theorem railsPolicyCore_sound (used requestDays totalDays : Nat) :
    evalCore railsPolicyCoreProg 4 []
        (.call "rails_policy"
          [ .lit (.int (used : Int))
          , .lit (.int (requestDays : Int))
          , .lit (.int (totalDays : Int)) ]) =
      .ok (.bool (decide (used + requestDays ≤ totalDays))) := by
  have hLe : decide ((used : Int) + (requestDays : Int) ≤ (totalDays : Int)) =
      decide (used + requestDays ≤ totalDays) := by
    by_cases h : used + requestDays ≤ totalDays
    · have hInt : (used : Int) + (requestDays : Int) ≤ (totalDays : Int) := by omega
      simp [h, hInt]
    · have hInt : ¬ ((used : Int) + (requestDays : Int) ≤ (totalDays : Int)) := by omega
      simp [h, hInt]
  simpa [railsPolicyCoreProg, evalCore, coreSemantics, Semantics.eval,
    Semantics.evalList, Program.findDecl?, bindMany, lookupEnv, evalLit,
    evalPrim, bind, Except.bind] using
    congrArg (fun b => (Except.ok (Val.bool b) : Except String Val)) hLe

def railsEventLabel (ev : Event) : Option String :=
  match ev.label with
  | "db.read:employee_read" => some "employee_read"
  | "db.read:request_read" => some "request_read"
  | "db.read:audit_read" => some "audit_read"
  | "db.execute:request_insert" => some "request_insert"
  | "db.execute:employee_update" => some "employee_update"
  | "db.execute:request_update" => some "request_update"
  | "db.execute:audit_insert" => some "audit_insert"
  | "transaction.begin" => some "transaction_begin"
  | "transaction.commit" => some "transaction_commit"
  | "transaction.rollback" => some "transaction_rollback"
  | _ => none

def railsCreateAdapter (totalDays requestDays requestId : Nat) (key : String) :
    TransactionalAdapter Rails.ApplicationWorld.State where
  read _ _ := none
  exec stmt state :=
    match stmt with
    | "request_insert" =>
        .ok (Rails.ApplicationWorld.create
          (fixedCreateConfig totalDays state.usedDays requestDays) requestId key state).1
    | "audit_insert" => .ok state
    | _ => .error s!"unsupported Rails create SQL statement: {stmt}"

def railsApproveAdapter (actorId totalDays requestId : Nat) :
    TransactionalAdapter Rails.ApplicationWorld.State where
  read _ _ := none
  exec stmt state :=
    match stmt with
    | "employee_update" =>
        .ok (Rails.ApplicationWorld.approve
          (fixedAppApproveConfig actorId totalDays) requestId state).1
    | "request_update" => .ok state
    | "audit_insert" => .ok state
    | _ => .error s!"unsupported Rails approve SQL statement: {stmt}"

/-- Level 2 `Effect.Program` for `RailsLeaveRequestsController#create` (admitted owner). -/
def railsCreateEffectProgram (totalDays usedDays requestDays : Nat) (replay : Bool) :
    Program (Nat × Nat) :=
  .coreCall railsPolicyCoreProg 4 "rails_policy"
      [ .lit (.int (usedDays : Int))
      , .lit (.int (requestDays : Int))
      , .lit (.int (totalDays : Int)) ] fun
    | .bool fits =>
        .perform (.databaseRead "employee_read") fun _ =>
          .perform .beginTransaction fun _ =>
            .perform (.databaseRead "employee_read") fun _ =>
              .perform (.databaseRead "request_read") fun _ =>
                if replay then
                  .perform .commitTransaction fun _ => .pure (200, usedDays)
                else if fits then
                  .perform (.databaseExecute "request_insert") fun _ =>
                    .perform (.databaseExecute "audit_insert") fun _ =>
                      .perform .commitTransaction fun _ => .pure (201, usedDays)
                else
                  .perform .commitTransaction fun _ => .pure (422, usedDays)
    | _ => .raise "unexpected non-bool policy decision"

/-- Level 2 `Effect.Program` for `RailsLeaveRequestsController#approve` (admitted request row). -/
def railsApproveEffectProgram (actorId totalDays usedDays requestDays : Nat)
    (alreadyApproved : Bool) : Program (Nat × Nat) :=
  .coreCall railsAuthCoreProg 4 "rails_auth" [.lit (.int (actorId : Int))] fun
    | .bool authorized =>
        .perform (.databaseRead "request_read") fun _ =>
          .perform (.databaseRead "employee_read") fun _ =>
            if !authorized then
              .pure (403, usedDays)
            else
              .perform .beginTransaction fun _ =>
                .perform (.databaseRead "employee_read") fun _ =>
                  .perform (.databaseRead "request_read") fun _ =>
                    if alreadyApproved then
                      .perform .commitTransaction fun _ => .pure (200, usedDays)
                    else
                      .coreCall railsPolicyCoreProg 4 "rails_policy"
                          [ .lit (.int (usedDays : Int))
                          , .lit (.int (requestDays : Int))
                          , .lit (.int (totalDays : Int)) ] fun
                        | .bool fits =>
                            if fits then
                              .perform (.databaseExecute "employee_update") fun _ =>
                                .perform (.databaseExecute "request_update") fun _ =>
                                  .perform (.databaseExecute "audit_insert") fun _ =>
                                    .perform .commitTransaction fun _ =>
                                      .pure (200, usedDays + requestDays)
                            else
                              .perform (.databaseExecute "audit_insert") fun _ =>
                                .perform .commitTransaction fun _ =>
                                  .pure (422, usedDays)
                        | _ => .raise "unexpected non-bool policy decision"
    | _ => .raise "unexpected non-bool auth decision"

private theorem create_replay_preserves_world (totalDays requestDays requestId : Nat)
    (key : String) (world : Rails.ApplicationWorld.State)
    (hReplay : (match Rails.RequestCreation.findByKey key world.requests with
      | some row => decide (row.id == requestId && row.requestedDays == requestDays)
      | none => false) = true) :
    Rails.ApplicationWorld.create
        (fixedCreateConfig totalDays world.usedDays requestDays) requestId key world =
      (world, .ok) := by
  cases hFind : Rails.RequestCreation.findByKey key world.requests with
  | none => simp [hFind] at hReplay
  | some row =>
      simp only [hFind, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hReplay
      rcases hReplay with ⟨hId, hDays⟩
      simp [Rails.ApplicationWorld.create, Rails.ApplicationWorld.createConfig,
        Rails.RequestCreation.create, fixedCreateConfig, finiteOwner,
        authorizeLeave, hFind, hId, hDays]

private theorem create_fresh_fits_eq (totalDays requestDays requestId : Nat)
    (key : String) (world : Rails.ApplicationWorld.State)
    (hWithin : world.usedDays ≤ totalDays) (hPos : 0 < requestDays)
    (hCons : createConsistent requestId requestDays key world)
    (hReplay : (match Rails.RequestCreation.findByKey key world.requests with
      | some row => decide (row.id == requestId && row.requestedDays == requestDays)
      | none => false) = false)
    (hFits : decide (world.usedDays + requestDays ≤ totalDays) = true) :
    Rails.ApplicationWorld.create
        (fixedCreateConfig totalDays world.usedDays requestDays) requestId key world =
      ({ world with requests := world.requests ++
          [{ id := requestId, requestedDays := requestDays, idempotencyKey := key }] }, .created) := by
  have hNone : Rails.RequestCreation.findByKey key world.requests = none := by
    cases hFind : Rails.RequestCreation.findByKey key world.requests with
    | none => rfl
    | some row =>
        have hRow : row.id = requestId ∧ row.requestedDays = requestDays := by
          simpa [createConsistent, hFind] using hCons
        simp [hFind, hRow.1, hRow.2] at hReplay
  have hFreshId : requestId ∉ world.requests.map Rails.RequestCreation.RequestRow.id := by
    simpa [createConsistent, hNone] using hCons
  have hLe : world.usedDays + requestDays ≤ totalDays := by simpa using hFits
  have hRem : requestDays ≤ remainingLeave totalDays world.usedDays := by
    simp [remainingLeave]; omega
  have hNe : requestDays ≠ 0 := Nat.ne_of_gt hPos
  have hEval : evaluateLeaveRequest totalDays world.usedDays requestDays 12 ⟨5, 6, false⟩ =
      .approved (remainingLeave totalDays world.usedDays - requestDays) := by
    simp [evaluateLeaveRequest, hRem]
    exact hNe
  simp [Rails.ApplicationWorld.create, Rails.ApplicationWorld.createConfig,
    Rails.RequestCreation.create, fixedCreateConfig, finiteOwner,
    authorizeLeave, hNone, hFreshId, hEval]

private theorem create_fresh_reject_eq (totalDays requestDays requestId : Nat)
    (key : String) (world : Rails.ApplicationWorld.State)
    (hWithin : world.usedDays ≤ totalDays) (hPos : 0 < requestDays)
    (hCons : createConsistent requestId requestDays key world)
    (hReplay : (match Rails.RequestCreation.findByKey key world.requests with
      | some row => decide (row.id == requestId && row.requestedDays == requestDays)
      | none => false) = false)
    (hFits : decide (world.usedDays + requestDays ≤ totalDays) = false) :
    Rails.ApplicationWorld.create
        (fixedCreateConfig totalDays world.usedDays requestDays) requestId key world =
      (world, .unprocessable) := by
  have hNone : Rails.RequestCreation.findByKey key world.requests = none := by
    cases hFind : Rails.RequestCreation.findByKey key world.requests with
    | none => rfl
    | some row =>
        have hRow : row.id = requestId ∧ row.requestedDays = requestDays := by
          simpa [createConsistent, hFind] using hCons
        simp [hFind, hRow.1, hRow.2] at hReplay
  have hFreshId : requestId ∉ world.requests.map Rails.RequestCreation.RequestRow.id := by
    simpa [createConsistent, hNone] using hCons
  have hGt : ¬ (world.usedDays + requestDays ≤ totalDays) := by simpa using hFits
  have hNotRem : ¬ (requestDays ≤ remainingLeave totalDays world.usedDays) := by
    simp [remainingLeave]; omega
  have hNe : requestDays ≠ 0 := Nat.ne_of_gt hPos
  have hEval : evaluateLeaveRequest totalDays world.usedDays requestDays 12 ⟨5, 6, false⟩ =
      .rejected "insufficient_balance" := by
    simp [evaluateLeaveRequest, hNotRem]
    exact hNe
  simp [Rails.ApplicationWorld.create, Rails.ApplicationWorld.createConfig,
    Rails.RequestCreation.create, fixedCreateConfig, finiteOwner,
    authorizeLeave, hNone, hFreshId, hEval]

private theorem railsCreateEffectProgram_run_replay
    (totalDays requestDays requestId : Nat) (key : String)
    (world : Rails.ApplicationWorld.State) :
    ∃ trace,
      run (strictTransactionHandler (railsCreateAdapter totalDays requestDays requestId key))
          16 (railsCreateEffectProgram totalDays world.usedDays requestDays true)
          ⟨.outside world, []⟩ =
        .returned (200, world.usedDays) ⟨.outside world, trace⟩ ∧
      transactionSafe false trace = true ∧
      trace.filterMap railsEventLabel =
        (Rails.LeaveApproval.creationEffects true true true
          (decide (world.usedDays + requestDays ≤ totalDays))).map Rails.LeaveApproval.effectLabel := by
  have hPolicy := railsPolicyCore_sound world.usedDays requestDays totalDays
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left 1
  · simp [railsCreateEffectProgram, run, hPolicy, strictTransactionHandler]; rfl
  · decide
  · simp [Request.event, Rails.LeaveApproval.creationEffects,
      Rails.LeaveApproval.effectLabel]; decide

private theorem railsCreateEffectProgram_run_insert
    (totalDays requestDays requestId : Nat) (key : String)
    (world : Rails.ApplicationWorld.State)
    (hFits : decide (world.usedDays + requestDays ≤ totalDays) = true) :
    ∃ trace,
      run (strictTransactionHandler (railsCreateAdapter totalDays requestDays requestId key))
          16 (railsCreateEffectProgram totalDays world.usedDays requestDays false)
          ⟨.outside world, []⟩ =
        .returned (201, world.usedDays)
          ⟨.outside (Rails.ApplicationWorld.create
            (fixedCreateConfig totalDays world.usedDays requestDays) requestId key world).1, trace⟩ ∧
      transactionSafe false trace = true ∧
      trace.filterMap railsEventLabel =
        (Rails.LeaveApproval.creationEffects true true false true).map Rails.LeaveApproval.effectLabel := by
  have hPolicy := railsPolicyCore_sound world.usedDays requestDays totalDays
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left 1
  · simp [railsCreateEffectProgram, run, hPolicy, hFits, strictTransactionHandler, railsCreateAdapter]; rfl
  · decide
  · simp [Request.event, Rails.LeaveApproval.creationEffects,
      Rails.LeaveApproval.effectLabel]; decide

private theorem railsCreateEffectProgram_run_reject
    (totalDays requestDays requestId : Nat) (key : String)
    (world : Rails.ApplicationWorld.State)
    (hFits : decide (world.usedDays + requestDays ≤ totalDays) = false) :
    ∃ trace,
      run (strictTransactionHandler (railsCreateAdapter totalDays requestDays requestId key))
          16 (railsCreateEffectProgram totalDays world.usedDays requestDays false)
          ⟨.outside world, []⟩ =
        .returned (422, world.usedDays) ⟨.outside world, trace⟩ ∧
      transactionSafe false trace = true ∧
      trace.filterMap railsEventLabel =
        (Rails.LeaveApproval.creationEffects true true false false).map Rails.LeaveApproval.effectLabel := by
  have hPolicy := railsPolicyCore_sound world.usedDays requestDays totalDays
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left 1
  · simp [railsCreateEffectProgram, run, hPolicy, hFits, strictTransactionHandler]; rfl
  · decide
  · simp [Request.event, Rails.LeaveApproval.creationEffects,
      Rails.LeaveApproval.effectLabel]; decide

/-- Running Level 2 `railsCreateEffectProgram` produces the exact same business
result and safe closed effect trace as `ConcreteStep (.visible (.create ...))`,
and therefore refines `quintSystem` via `railsConcreteRefinesQuint`. -/
theorem railsCreateEffectProgram_refines_concreteSystem
    (totalDays requestDays requestId : Nat) (key : String)
    (s : ConcreteState totalDays)
    (hPos : 0 < requestDays)
    (hCons : createConsistent requestId requestDays key s.world) :
    let replay := match Rails.RequestCreation.findByKey key s.world.requests with
      | some row => decide (row.id == requestId && row.requestedDays == requestDays)
      | none => false
    let stepResult := Rails.ApplicationWorld.create
      (fixedCreateConfig totalDays s.world.usedDays requestDays) requestId key s.world
    let status := applicationStatusNumber stepResult.2
    let effects := (Rails.LeaveApproval.creationEffects true true replay
      (decide (s.world.usedDays + requestDays ≤ totalDays))).map Rails.LeaveApproval.effectLabel
    ∃ finalTrace,
      run (strictTransactionHandler (railsCreateAdapter totalDays requestDays requestId key))
          16 (railsCreateEffectProgram totalDays s.world.usedDays requestDays replay)
          ⟨.outside s.world, []⟩ =
        .returned (status, stepResult.1.usedDays) ⟨.outside stepResult.1, finalTrace⟩ ∧
      transactionSafe false finalTrace = true ∧
      finalTrace.filterMap railsEventLabel = effects ∧
      effectTraceClosedAndSafe effects ∧
      ∃ s' : ConcreteState totalDays,
        (concreteSystem totalDays).step s
          (.visible (.create requestId requestDays key status stepResult.1.usedDays effects)) s' := by
  dsimp only
  let replay := match Rails.RequestCreation.findByKey key s.world.requests with
    | some row => decide (row.id == requestId && row.requestedDays == requestDays)
    | none => false
  let fits := decide (s.world.usedDays + requestDays ≤ totalDays)
  let stepResult := Rails.ApplicationWorld.create
    (fixedCreateConfig totalDays s.world.usedDays requestDays) requestId key s.world
  let status := applicationStatusNumber stepResult.2
  let effects := (Rails.LeaveApproval.creationEffects true true replay fits).map
    Rails.LeaveApproval.effectLabel
  have hPosNext : ∀ row ∈ stepResult.1.requests, 0 < row.requestedDays := by
    intro row hRow
    by_cases hReplay : replay = true
    · have hEq := create_replay_preserves_world totalDays requestDays requestId key s.world hReplay
      have hMem : row ∈ s.world.requests := by simpa [stepResult, hEq] using hRow
      exact s.positiveRequests row hMem
    · have hReplayF : replay = false := Bool.eq_false_iff.mpr hReplay
      by_cases hFits : fits = true
      · have hEq := create_fresh_fits_eq totalDays requestDays requestId key s.world
          s.withinTotal hPos hCons hReplayF hFits
        have hMem : row ∈ s.world.requests ∨
            row = { id := requestId, requestedDays := requestDays, idempotencyKey := key } := by
          simpa [stepResult, hEq] using hRow
        rcases hMem with hOld | rfl
        · exact s.positiveRequests row hOld
        · exact hPos
      · have hFitsF : fits = false := Bool.eq_false_iff.mpr hFits
        have hEq := create_fresh_reject_eq totalDays requestDays requestId key s.world
          s.withinTotal hPos hCons hReplayF hFitsF
        have hMem : row ∈ s.world.requests := by simpa [stepResult, hEq] using hRow
        exact s.positiveRequests row hMem
  let s' : ConcreteState totalDays :=
    { world := stepResult.1
      transactionStore := s.transactionStore
      effectLog := s.effectLog ++ effects
      lastStatus := status
      withinTotal := Rails.ApplicationWorld.create_preserves_balance
        (fixedCreateConfig totalDays s.world.usedDays requestDays) requestId key s.world s.withinTotal
      positiveRequests := hPosNext }
  have hStep : (concreteSystem totalDays).step s
      (.visible (.create requestId requestDays key status stepResult.1.usedDays effects)) s' :=
    ⟨hPos, hCons, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hTx := fixed_policy_application_create_transaction_refinement
    totalDays s.world.usedDays requestDays requestId key s.world
    s.withinTotal hPos rfl hCons
  have hClosed : effectTraceClosedAndSafe effects := by
    have hEffEq : effects = emittedQuintCreationEffectLabels true true replay fits :=
      congrArg Prod.snd hTx.1
    rw [hEffEq]
    exact ⟨_, _, hTx.2.1, hTx.2.2.1, hTx.2.2.2⟩
  by_cases hReplay : replay = true
  · have hEq := create_replay_preserves_world totalDays requestDays requestId key s.world hReplay
    have hReplayGoal :
        (match Rails.RequestCreation.findByKey key s.world.requests with
          | some row => decide (row.id == requestId && row.requestedDays == requestDays)
          | none => false) = true := hReplay
    obtain ⟨trace, hRun, hSafe, hLbl⟩ :=
      railsCreateEffectProgram_run_replay totalDays requestDays requestId key s.world
    refine ⟨trace, ?_, hSafe, ?_, hClosed, s', hStep⟩
    · rw [hReplayGoal]
      simpa [stepResult, status, hEq, applicationStatusNumber] using hRun
    · rw [hReplayGoal]
      simpa [effects] using hLbl
  · have hReplayF : replay = false := Bool.eq_false_iff.mpr hReplay
    have hReplayGoalF :
        (match Rails.RequestCreation.findByKey key s.world.requests with
          | some row => decide (row.id == requestId && row.requestedDays == requestDays)
          | none => false) = false := hReplayF
    by_cases hFits : fits = true
    · have hEq := create_fresh_fits_eq totalDays requestDays requestId key s.world
        s.withinTotal hPos hCons hReplayF hFits
      obtain ⟨trace, hRun, hSafe, hLbl⟩ :=
        railsCreateEffectProgram_run_insert totalDays requestDays requestId key s.world hFits
      refine ⟨trace, ?_, hSafe, ?_, hClosed, s', hStep⟩
      · rw [hReplayGoalF]
        simpa [stepResult, status, hEq, applicationStatusNumber] using hRun
      · rw [hReplayGoalF, show decide (s.world.usedDays + requestDays ≤ totalDays) = true from hFits]
        simpa [effects] using hLbl
    · have hFitsF : fits = false := Bool.eq_false_iff.mpr hFits
      have hEq := create_fresh_reject_eq totalDays requestDays requestId key s.world
        s.withinTotal hPos hCons hReplayF hFitsF
      obtain ⟨trace, hRun, hSafe, hLbl⟩ :=
        railsCreateEffectProgram_run_reject totalDays requestDays requestId key s.world hFitsF
      refine ⟨trace, ?_, hSafe, ?_, hClosed, s', hStep⟩
      · rw [hReplayGoalF]
        simpa [stepResult, status, hEq, applicationStatusNumber] using hRun
      · rw [hReplayGoalF, show decide (s.world.usedDays + requestDays ≤ totalDays) = false from hFitsF]
        simpa [effects] using hLbl

private theorem railsApproveEffectProgram_run_forbidden
    (totalDays requestId requestDays : Nat) (world : Rails.ApplicationWorld.State)
    (alreadyApproved : Bool) :
    ∃ trace,
      run (strictTransactionHandler (railsApproveAdapter 11 totalDays requestId))
          16 (railsApproveEffectProgram 11 totalDays world.usedDays requestDays alreadyApproved)
          ⟨.outside world, []⟩ =
        .returned (403, world.usedDays) ⟨.outside world, trace⟩ ∧
      transactionSafe false trace = true ∧
      trace.filterMap railsEventLabel =
        (Rails.LeaveApproval.approvalEffects
          (fixedApprovalEffectConfig 11 totalDays requestDays)
          (fixedApprovalEffectState world.usedDays alreadyApproved)).map
            Rails.LeaveApproval.effectLabel := by
  have hAuth11 : evalCore railsAuthCoreProg 4 [] (Term.call "rails_auth" [Term.lit (Lit.int 11)]) =
      .ok (.bool false) := by simpa [quintApprovalAuthorized] using railsAuthCore_sound 11
  have hAuthLeave : authorizeLeave (actorForId 11) .approve finiteOwner = false := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left 1
  · simp [railsApproveEffectProgram, run, hAuth11, strictTransactionHandler]; rfl
  · decide
  · simp [Request.event, Rails.LeaveApproval.approvalEffects,
      fixedApprovalEffectConfig, hAuthLeave,
      Rails.LeaveApproval.effectLabel]; decide

private theorem railsApproveEffectProgram_run_replayed
    (totalDays requestId requestDays : Nat) (world : Rails.ApplicationWorld.State) :
    ∃ trace,
      run (strictTransactionHandler (railsApproveAdapter 10 totalDays requestId))
          16 (railsApproveEffectProgram 10 totalDays world.usedDays requestDays true)
          ⟨.outside world, []⟩ =
        .returned (200, world.usedDays) ⟨.outside world, trace⟩ ∧
      transactionSafe false trace = true ∧
      trace.filterMap railsEventLabel =
        (Rails.LeaveApproval.approvalEffects
          (fixedApprovalEffectConfig 10 totalDays requestDays)
          (fixedApprovalEffectState world.usedDays true)).map
            Rails.LeaveApproval.effectLabel := by
  have hAuth10 : evalCore railsAuthCoreProg 4 [] (Term.call "rails_auth" [Term.lit (Lit.int 10)]) =
      .ok (.bool true) := by simpa [quintApprovalAuthorized] using railsAuthCore_sound 10
  have hAuthLeave : authorizeLeave (actorForId 10) .approve finiteOwner = true := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left 1
  · simp [railsApproveEffectProgram, run, hAuth10, strictTransactionHandler]; rfl
  · decide
  · simp [Request.event, Rails.LeaveApproval.approvalEffects,
      fixedApprovalEffectConfig, fixedApprovalEffectState, hAuthLeave,
      Rails.LeaveApproval.effectLabel]; decide

private theorem railsApproveEffectProgram_run_approve
    (totalDays requestId requestDays : Nat) (world : Rails.ApplicationWorld.State)
    (hWithin : world.usedDays ≤ totalDays) (hPos : 0 < requestDays)
    (hFits : decide (world.usedDays + requestDays ≤ totalDays) = true) :
    ∃ trace,
      run (strictTransactionHandler (railsApproveAdapter 10 totalDays requestId))
          16 (railsApproveEffectProgram 10 totalDays world.usedDays requestDays false)
          ⟨.outside world, []⟩ =
        .returned (200, world.usedDays + requestDays)
          ⟨.outside (Rails.ApplicationWorld.approve
            (fixedAppApproveConfig 10 totalDays) requestId world).1, trace⟩ ∧
      transactionSafe false trace = true ∧
      trace.filterMap railsEventLabel =
        (Rails.LeaveApproval.approvalEffects
          (fixedApprovalEffectConfig 10 totalDays requestDays)
          (fixedApprovalEffectState world.usedDays false)).map
            Rails.LeaveApproval.effectLabel := by
  have hAuth10 : evalCore railsAuthCoreProg 4 [] (Term.call "rails_auth" [Term.lit (Lit.int 10)]) =
      .ok (.bool true) := by simpa [quintApprovalAuthorized] using railsAuthCore_sound 10
  have hAuthLeave : authorizeLeave (actorForId 10) .approve finiteOwner = true := by decide
  have hPolicy := railsPolicyCore_sound world.usedDays requestDays totalDays
  have hFitsLe : world.usedDays + requestDays ≤ totalDays := by simpa using hFits
  have hRem : requestDays ≤ remainingLeave totalDays world.usedDays := by
    simp [remainingLeave]; omega
  have hNe : requestDays ≠ 0 := Nat.ne_of_gt hPos
  have hEval : evaluateLeaveRequest totalDays world.usedDays requestDays 12 ⟨5, 6, false⟩ =
      .approved (remainingLeave totalDays world.usedDays - requestDays) := by
    simp [evaluateLeaveRequest, hRem]; exact hNe
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left 1
  · simp [railsApproveEffectProgram, run, hAuth10, hPolicy, hFits,
      strictTransactionHandler, railsApproveAdapter]; rfl
  · decide
  · simp [Request.event,
      Rails.LeaveApproval.approvalEffects, fixedApprovalEffectConfig,
      fixedApprovalEffectState, hAuthLeave, hEval, Rails.LeaveApproval.effectLabel]; decide

private theorem railsApproveEffectProgram_run_reject
    (totalDays requestId requestDays : Nat) (world : Rails.ApplicationWorld.State)
    (hWithin : world.usedDays ≤ totalDays) (hPos : 0 < requestDays)
    (hFits : decide (world.usedDays + requestDays ≤ totalDays) = false) :
    ∃ trace,
      run (strictTransactionHandler (railsApproveAdapter 10 totalDays requestId))
          16 (railsApproveEffectProgram 10 totalDays world.usedDays requestDays false)
          ⟨.outside world, []⟩ =
        .returned (422, world.usedDays) ⟨.outside world, trace⟩ ∧
      transactionSafe false trace = true ∧
      trace.filterMap railsEventLabel =
        (Rails.LeaveApproval.approvalEffects
          (fixedApprovalEffectConfig 10 totalDays requestDays)
          (fixedApprovalEffectState world.usedDays false)).map
            Rails.LeaveApproval.effectLabel := by
  have hAuth10 : evalCore railsAuthCoreProg 4 [] (Term.call "rails_auth" [Term.lit (Lit.int 10)]) =
      .ok (.bool true) := by simpa [quintApprovalAuthorized] using railsAuthCore_sound 10
  have hAuthLeave : authorizeLeave (actorForId 10) .approve finiteOwner = true := by decide
  have hPolicy := railsPolicyCore_sound world.usedDays requestDays totalDays
  have hNotLe : ¬ (world.usedDays + requestDays ≤ totalDays) := by simpa using hFits
  have hNotRem : ¬ (requestDays ≤ remainingLeave totalDays world.usedDays) := by
    simp [remainingLeave]; omega
  have hNe : requestDays ≠ 0 := Nat.ne_of_gt hPos
  have hEval : evaluateLeaveRequest totalDays world.usedDays requestDays 12 ⟨5, 6, false⟩ =
      .rejected "insufficient_balance" := by
    simp [evaluateLeaveRequest, hNotRem]; exact hNe
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left 1
  · simp [railsApproveEffectProgram, run, hAuth10, hPolicy, hFits,
      strictTransactionHandler, railsApproveAdapter]; rfl
  · decide
  · simp [Request.event,
      Rails.LeaveApproval.approvalEffects, fixedApprovalEffectConfig,
      fixedApprovalEffectState, hAuthLeave, hEval, Rails.LeaveApproval.effectLabel]; decide

/-- Running Level 2 `railsApproveEffectProgram` produces the exact same business
result and safe closed effect trace as `ConcreteStep (.visible (.approve ...))`,
and therefore refines `quintSystem` via `railsConcreteRefinesQuint`. -/
theorem railsApproveEffectProgram_refines_concreteSystem
    (actorId totalDays requestId : Nat) (row : Rails.RequestCreation.RequestRow)
    (s : ConcreteState totalDays)
    (hActor : actorId = 10 ∨ actorId = 11)
    (hRow : s.world.requests.find? (fun candidate => candidate.id == requestId) = some row) :
    let alreadyApproved := decide (requestId ∈ s.world.approvedRequestIds)
    let stepResult := Rails.ApplicationWorld.approve
      (fixedAppApproveConfig actorId totalDays) requestId s.world
    let status := applicationStatusNumber stepResult.2
    let effects := (Rails.LeaveApproval.approvalEffects
      (fixedApprovalEffectConfig actorId totalDays row.requestedDays)
      (fixedApprovalEffectState s.world.usedDays alreadyApproved)).map
        Rails.LeaveApproval.effectLabel
    ∃ finalTrace,
      run (strictTransactionHandler (railsApproveAdapter actorId totalDays requestId))
          16 (railsApproveEffectProgram actorId totalDays s.world.usedDays row.requestedDays
            alreadyApproved)
          ⟨.outside s.world, []⟩ =
        .returned (status, stepResult.1.usedDays) ⟨.outside stepResult.1, finalTrace⟩ ∧
      transactionSafe false finalTrace = true ∧
      finalTrace.filterMap railsEventLabel = effects ∧
      effectTraceClosedAndSafe effects ∧
      ∃ s' : ConcreteState totalDays,
        (concreteSystem totalDays).step s
          (.visible (.approve actorId requestId status stepResult.1.usedDays effects)) s' := by
  dsimp only
  let authorized := quintApprovalAuthorized actorId
  let alreadyApproved := decide (requestId ∈ s.world.approvedRequestIds)
  let fits := decide (s.world.usedDays + row.requestedDays ≤ totalDays)
  let stepResult := Rails.ApplicationWorld.approve
    (fixedAppApproveConfig actorId totalDays) requestId s.world
  let status := applicationStatusNumber stepResult.2
  let effects := (Rails.LeaveApproval.approvalEffects
    (fixedApprovalEffectConfig actorId totalDays row.requestedDays)
    (fixedApprovalEffectState s.world.usedDays alreadyApproved)).map
      Rails.LeaveApproval.effectLabel
  have hPosNext : ∀ r ∈ stepResult.1.requests, 0 < r.requestedDays := by
    intro r hMem
    have hEqReq : stepResult.1.requests = s.world.requests := by
      simp [stepResult, Rails.ApplicationWorld.approve, hRow]
    exact s.positiveRequests r (hEqReq ▸ hMem)
  let s' : ConcreteState totalDays :=
    { world := stepResult.1
      transactionStore := s.transactionStore
      effectLog := s.effectLog ++ effects
      lastStatus := status
      withinTotal := Rails.ApplicationWorld.approve_preserves_balance
        (fixedAppApproveConfig actorId totalDays) requestId s.world s.withinTotal rfl
      positiveRequests := hPosNext }
  have hStep : (concreteSystem totalDays).step s
      (.visible (.approve actorId requestId status stepResult.1.usedDays effects)) s' :=
    ⟨hActor, row, hRow, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hTx := fixed_policy_application_approval_transaction_refinement
    actorId totalDays requestId row s.world hActor s.withinTotal s.positiveRequests hRow
  have hClosed : effectTraceClosedAndSafe effects := by
    have hEffEq : effects =
        emittedQuintApprovalEffectLabels authorized alreadyApproved fits :=
      congrArg Prod.snd hTx.1
    rw [hEffEq]
    exact ⟨_, _, hTx.2.1, hTx.2.2.1, hTx.2.2.2⟩
  have hRowPos : 0 < row.requestedDays :=
    s.positiveRequests row (List.mem_of_find?_eq_some hRow)
  rcases hActor with rfl | rfl
  · have hAuthLeave : authorizeLeave (actorForId 10) .approve finiteOwner = true := by decide
    by_cases hAppr : alreadyApproved = true
    · have hMem : requestId ∈ s.world.approvedRequestIds := by simpa [alreadyApproved] using hAppr
      have hApprGoal : decide (requestId ∈ s.world.approvedRequestIds) = true := hAppr
      have hStepEq : stepResult = (s.world, .ok) := by
        simp [stepResult, Rails.ApplicationWorld.approve, hRow, Rails.ApprovalWorld.approve,
          fixedAppApproveConfig, hAuthLeave, hMem]
      obtain ⟨trace, hRun, hSafe, hLbl⟩ :=
        railsApproveEffectProgram_run_replayed totalDays requestId row.requestedDays s.world
      refine ⟨trace, ?_, hSafe, ?_, hClosed, s', hStep⟩
      · rw [hApprGoal]
        simpa [stepResult, status, hStepEq, applicationStatusNumber] using hRun
      · rw [hApprGoal]
        simpa [effects] using hLbl
    · have hApprF : alreadyApproved = false := Bool.eq_false_iff.mpr hAppr
      have hApprGoalF : decide (requestId ∈ s.world.approvedRequestIds) = false := hApprF
      have hNotMem : requestId ∉ s.world.approvedRequestIds := by simpa [alreadyApproved] using hApprF
      by_cases hFits : fits = true
      · have hFitsLe : s.world.usedDays + row.requestedDays ≤ totalDays := by simpa [fits] using hFits
        have hRem : row.requestedDays ≤ remainingLeave totalDays s.world.usedDays := by
          simp [remainingLeave]; omega
        have hNe : row.requestedDays ≠ 0 := Nat.ne_of_gt hRowPos
        have hEval : evaluateLeaveRequest totalDays s.world.usedDays
            row.requestedDays 12 ⟨5, 6, false⟩ =
            .approved (remainingLeave totalDays s.world.usedDays - row.requestedDays) := by
          simp [evaluateLeaveRequest, hRem]; exact hNe
        have hStepEq : stepResult =
            ({ s.world with
                usedDays := s.world.usedDays + row.requestedDays
                approvedRequestIds := s.world.approvedRequestIds ++ [requestId] }, .ok) := by
          simp [stepResult, Rails.ApplicationWorld.approve, hRow, Rails.ApprovalWorld.approve,
            fixedAppApproveConfig, hAuthLeave, hNotMem, hEval]
        obtain ⟨trace, hRun, hSafe, hLbl⟩ :=
          railsApproveEffectProgram_run_approve totalDays requestId row.requestedDays s.world
            s.withinTotal hRowPos hFits
        refine ⟨trace, ?_, hSafe, ?_, hClosed, s', hStep⟩
        · rw [hApprGoalF]
          simpa [stepResult, status, hStepEq, applicationStatusNumber] using hRun
        · rw [hApprGoalF]
          simpa [effects] using hLbl
      · have hFitsF : fits = false := Bool.eq_false_iff.mpr hFits
        have hNotLe : ¬ (s.world.usedDays + row.requestedDays ≤ totalDays) := by simpa [fits] using hFitsF
        have hNotRem : ¬ (row.requestedDays ≤ remainingLeave totalDays s.world.usedDays) := by
          simp [remainingLeave]; omega
        have hNe : row.requestedDays ≠ 0 := Nat.ne_of_gt hRowPos
        have hEval : evaluateLeaveRequest totalDays s.world.usedDays
            row.requestedDays 12 ⟨5, 6, false⟩ = .rejected "insufficient_balance" := by
          simp [evaluateLeaveRequest, hNotRem]; exact hNe
        have hStepEq : stepResult = (s.world, .unprocessable) := by
          simp [stepResult, Rails.ApplicationWorld.approve, hRow, Rails.ApprovalWorld.approve,
            fixedAppApproveConfig, hAuthLeave, hNotMem, hEval]
        obtain ⟨trace, hRun, hSafe, hLbl⟩ :=
          railsApproveEffectProgram_run_reject totalDays requestId row.requestedDays s.world
            s.withinTotal hRowPos hFitsF
        refine ⟨trace, ?_, hSafe, ?_, hClosed, s', hStep⟩
        · rw [hApprGoalF]
          simpa [stepResult, status, hStepEq, applicationStatusNumber] using hRun
        · rw [hApprGoalF]
          simpa [effects] using hLbl
  · have hAuthLeave : authorizeLeave (actorForId 11) .approve finiteOwner = false := by decide
    have hStepEq : stepResult = (s.world, .forbidden) := by
      simp [stepResult, Rails.ApplicationWorld.approve, hRow, Rails.ApprovalWorld.approve,
        fixedAppApproveConfig, hAuthLeave]
    obtain ⟨trace, hRun, hSafe, hLbl⟩ :=
      railsApproveEffectProgram_run_forbidden totalDays requestId row.requestedDays s.world
        alreadyApproved
    refine ⟨trace, ?_, hSafe, ?_, hClosed, s', hStep⟩
    · simpa [stepResult, status, hStepEq, applicationStatusNumber] using hRun
    · simpa [effects] using hLbl

/-- Forced abort / `rollbackAndRaiseProgram` executed under `railsApproveAdapter`
mutates the working state through the full approval write sequence, then restores
`s.world` on rollback+raise and lifts to an internal stutter step in `concreteSystem`. -/
theorem railsAbortRollback_restores_world_and_stutters
    (actorId totalDays requestId : Nat) (s : ConcreteState totalDays) (msg : String) :
    let stmts := ["employee_update", "request_update", "audit_insert"]
    ∃ finalTrace,
      run (strictTransactionHandler (railsApproveAdapter actorId totalDays requestId))
          5 (rollbackAndRaiseProgram (α := Unit) stmts msg) ⟨.outside s.world, []⟩ =
        .raised msg ⟨.outside s.world, finalTrace⟩ ∧
      transactionSafe false finalTrace = true ∧
      ∃ s' : ConcreteState totalDays,
        s'.world = s.world ∧
        (concreteSystem totalDays).step s .internal s' := by
  dsimp only
  have hApply : applyStatements (railsApproveAdapter actorId totalDays requestId).exec
      ["employee_update", "request_update", "audit_insert"] s.world =
      .ok (Rails.ApplicationWorld.approve (fixedAppApproveConfig actorId totalDays) requestId s.world).1 := by
    rfl
  obtain ⟨finalTrace, hRun, hSafe⟩ := run_rollbackAndRaiseProgram_restores_snapshot
    (railsApproveAdapter actorId totalDays requestId) s.world
    ["employee_update", "request_update", "audit_insert"] msg _ hApply
  have hDecode :
      decodeRailsEffectTrace ["transaction_begin", "employee_update", "request_update",
          "audit_insert", "transaction_rollback"] =
        .ok [.begin, .write 1, .write 2, .write 3, .rollback] := by rfl
  have hCmdSafe :
      transactionSafe false
        (([.begin, .write 1, .write 2, .write 3, .rollback] : List (TransactionCommand Nat)).map
          TransactionCommand.event) = true := by decide
  have hCmdRun :
      runTransactionCommands (.outside 0)
          ([.begin, .write 1, .write 2, .write 3, .rollback] : List (TransactionCommand Nat)) =
        some (.outside 0) :=
    transaction_rollback_restores_snapshot 0 [1, 2, 3]
  let s' : ConcreteState totalDays :=
    { world := s.world
      transactionStore := 0
      effectLog := s.effectLog ++
        ["transaction_begin", "employee_update", "request_update", "audit_insert", "transaction_rollback"]
      lastStatus := s.lastStatus
      withinTotal := s.withinTotal
      positiveRequests := s.positiveRequests }
  exact ⟨finalTrace, hRun, hSafe, s', rfl,
    ⟨_, _, 0, hDecode, hCmdSafe, hCmdRun, rfl, rfl, rfl⟩⟩

/-- Unmodeled external Level 2 requests (`httpGet`, `readClock`, `enqueueJob`) and
out-of-transaction writes fail closed without altering `Rails.ApplicationWorld.State`. -/
theorem rails_effect_external_boundary_isolated
    (actorId totalDays requestId : Nat) (state : Rails.ApplicationWorld.State)
    (url job stmt : String) :
    strictTransactionHandler (railsApproveAdapter actorId totalDays requestId)
        (.httpGet url) (.outside state) =
      .failure s!"unmodeled external effect: http.get:{url}" (.outside state) ∧
    strictTransactionHandler (railsApproveAdapter actorId totalDays requestId)
        .readClock (.outside state) =
      .failure "unmodeled external effect: clock.read" (.outside state) ∧
    strictTransactionHandler (railsApproveAdapter actorId totalDays requestId)
        (.enqueueJob job) (.outside state) =
      .failure s!"unmodeled external effect: job.enqueue:{job}" (.outside state) ∧
    strictTransactionHandler (railsApproveAdapter actorId totalDays requestId)
        (.databaseExecute stmt) (.outside state) =
      .failure "database write outside transaction" (.outside state) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## Target-subset semantics for the extracted Ruby controller fragment

The Level 2 `Effect.Program` is an execution IR.  This section adds an
independent, first-order target language for the subset that the Rails
extractor admits and an operational semantics with:

* an environment of typed values (the extractor normalizes Ruby locals into
  named bindings);
* explicit `return` and `raise` outcomes;
* a transaction boundary with begin/commit/rollback;
* a linear, ordered effect trace;
* an explicit fuel counter, with `outOfFuel` as a separate observable outcome.

The semantics is deliberately small.  It does not model arbitrary Ruby control
flow, callbacks, validations, associations, or jobs; those boundaries are
reported in `rails_example/formal/effect_boundaries.json` and are not silently
mapped into this language.
-/

inductive TargetExpr where
  | var (name : String)
  | nat (value : Nat)
  | bool (value : Bool)
  | option (value : Option String)
  | add (left right : TargetExpr)
  | le (left right : TargetExpr)
  | eqNat (left right : TargetExpr)
  | not (value : TargetExpr)
  | isSome (value : TargetExpr)
  deriving Repr, BEq

def TargetExpr.eval : List (String × LeanRuby.CoreToRuby.Val) → TargetExpr →
    Except String LeanRuby.CoreToRuby.Val
  | env, .var name =>
      match env.find? (fun entry => entry.1 == name) with
      | some entry => .ok entry.2
      | none => .error s!"unbound target variable: {name}"
  | _, .nat value => .ok (.nat value)
  | _, .bool value => .ok (.bool value)
  | _, .option value => .ok (.option (value.map .string))
  | env, .add left right =>
      match left.eval env with
      | .ok (.nat a) =>
          match right.eval env with
          | .ok (.nat b) => .ok (.nat (a + b))
          | .ok _ => .error "target int addition on non-integers"
          | .error message => .error message
      | .ok _ => .error "target int addition on non-integers"
      | .error message => .error message
  | env, .le left right =>
      match left.eval env with
      | .ok (.nat a) =>
          match right.eval env with
          | .ok (.nat b) => .ok (.bool (decide (a ≤ b)))
          | .ok _ => .error "target comparison on non-integers"
          | .error message => .error message
      | .ok _ => .error "target comparison on non-integers"
      | .error message => .error message
  | env, .eqNat left right =>
      match left.eval env with
      | .ok (.nat a) =>
          match right.eval env with
          | .ok (.nat b) => .ok (.bool (decide (a = b)))
          | .ok _ => .error "target equality on non-integers"
          | .error message => .error message
      | .ok _ => .error "target equality on non-integers"
      | .error message => .error message
  | env, .not value =>
      match value.eval env with
      | .ok (.bool b) => .ok (.bool (!b))
      | .ok _ => .error "target not on a non-boolean"
      | .error message => .error message
  | env, .isSome value =>
      match value.eval env with
      | .ok (.option o) => .ok (.bool o.isSome)
      | .ok _ => .error "target isSome on a non-option"
      | .error message => .error message

inductive TargetResult where
  | ok (value : LeanRuby.CoreToRuby.Val)
  | err (message : String)
  deriving Repr, BEq

inductive TargetStmt (Store : Type) where
  | ret (value : TargetExpr)
  | raise (message : String)
  | letE (name : String) (value : TargetExpr) (body : TargetStmt Store)
  | read (name : String) (key : String) (body : TargetStmt Store)
  | exec (statement : String) (body : TargetStmt Store)
  | ite (condition : TargetExpr) (thenBranch elseBranch : TargetStmt Store)
  | transaction (body : TargetStmt Store)
  deriving Repr

structure TargetRun (Store : Type) where
  outcome : LeanRuby.Effect.Outcome TargetResult
    (LeanRuby.Effect.TransactionState Store)
  remaining : Nat

def TargetRun.returned {Store : Type} (result : TargetResult)
    (state : LeanRuby.Effect.State (LeanRuby.Effect.TransactionState Store))
    (remaining : Nat) : TargetRun Store :=
  { outcome := .returned result state, remaining := remaining }

def TargetRun.raised {Store : Type} (message : String)
    (state : LeanRuby.Effect.State (LeanRuby.Effect.TransactionState Store))
    (remaining : Nat) : TargetRun Store :=
  { outcome := .raised message state, remaining := remaining }

def TargetRun.outOfFuel {Store : Type}
    (state : LeanRuby.Effect.State (LeanRuby.Effect.TransactionState Store)) : TargetRun Store :=
  { outcome := .outOfFuel state, remaining := 0 }

/-- Target operational semantics.  `read` binds the adapter answer as an
option, `exec` follows the strict adapter contract (write only inside a
transaction), and `transaction` reserves one step for commit/rollback so the
fuel accounting is observable in the result. -/
def evalTargetStmt {Store : Type} (adapter : LeanRuby.Effect.TransactionalAdapter Store) :
    Nat → TargetStmt Store → List (String × LeanRuby.CoreToRuby.Val) →
      LeanRuby.Effect.State (LeanRuby.Effect.TransactionState Store) →
        TargetRun Store
  | 0, _, _, state => TargetRun.outOfFuel (Store := Store) state
  | fuel + 1, .ret value, env, state =>
      match value.eval env with
      | .ok v => TargetRun.returned (Store := Store) (.ok v) state fuel
      | .error message => TargetRun.returned (Store := Store) (.err message) state fuel
  | fuel + 1, .raise message, _, state =>
      TargetRun.returned (Store := Store) (.err message) state fuel
  | fuel + 1, .letE name value body, env, state =>
      match value.eval env with
      | .ok v => evalTargetStmt adapter fuel body ((name, v) :: env) state
      | .error message => TargetRun.returned (.err message) state fuel
  | fuel + 1, .ite condition thenBranch elseBranch, env, state =>
      match condition.eval env with
      | .ok (.bool true) => evalTargetStmt adapter fuel thenBranch env state
      | .ok (.bool false) => evalTargetStmt adapter fuel elseBranch env state
      | .ok _ => TargetRun.returned (.err "target condition is not a boolean") state fuel
      | .error message => TargetRun.returned (.err message) state fuel
  | fuel + 1, .read name key body, env, state =>
      let answer := adapter.read key (LeanRuby.Effect.currentVisibleStore state.store)
      let state' := { state with trace := state.trace ++
        [LeanRuby.Effect.Request.event (.databaseRead key)] }
      evalTargetStmt adapter fuel body
        ((name, .option (answer.map .string)) :: env) state'
  | fuel + 1, .exec statement body, env, state =>
      match state.store with
      | .outside committed =>
          TargetRun.raised "database write outside transaction"
            { store := .outside committed, trace := state.trace ++
              [LeanRuby.Effect.Request.event (.databaseExecute statement)] } fuel
      | .inside snapshot working =>
          match adapter.exec statement working with
          | .ok next =>
              evalTargetStmt adapter fuel body env
                { store := .inside snapshot next, trace := state.trace ++
                  [LeanRuby.Effect.Request.event (.databaseExecute statement)] }
          | .error message =>
              TargetRun.raised message
                { store := .inside snapshot working, trace := state.trace ++
                  [LeanRuby.Effect.Request.event (.databaseExecute statement)] } fuel
  | fuel + 1, .transaction body, env, state =>
      match state.store with
      | .inside _ _ =>
          TargetRun.raised "nested beginTransaction"
            { store := state.store, trace := state.trace ++
              [LeanRuby.Effect.Request.event .beginTransaction] } fuel
      | .outside committed =>
          let beginState : LeanRuby.Effect.State (LeanRuby.Effect.TransactionState Store) :=
            { store := .inside committed committed, trace := state.trace ++
              [LeanRuby.Effect.Request.event .beginTransaction] }
          match evalTargetStmt adapter fuel body env beginState with
          | ⟨.returned (.ok v) final, remaining⟩ =>
              if 0 < remaining then
                TargetRun.returned (.ok v)
                  { store := .outside (LeanRuby.Effect.currentVisibleStore final.store),
                    trace := final.trace ++
                      [LeanRuby.Effect.Request.event .commitTransaction] } (remaining - 1)
              else TargetRun.outOfFuel final
          | ⟨.returned (.err message) final, remaining⟩ =>
              if 0 < remaining then
                TargetRun.returned (.err message)
                  { store := .outside committed,
                    trace := final.trace ++
                      [LeanRuby.Effect.Request.event .rollbackTransaction] } (remaining - 1)
              else TargetRun.outOfFuel final
          | ⟨.raised message final, remaining⟩ => TargetRun.raised message final remaining
          | ⟨.outOfFuel final, _⟩ => TargetRun.outOfFuel final

/-- The target semantics' terminal observation, with the target result mapped
back to the public `Outcome` type used by the Effect IR. -/
def TargetRun.finish {Store : Type} (run : TargetRun Store) :
    LeanRuby.Effect.Outcome LeanRuby.CoreToRuby.Val
      (LeanRuby.Effect.TransactionState Store) :=
  match run.outcome with
  | .returned (.ok v) state => .returned v state
  | .returned (.err message) state => .raised message state
  | .raised message state => .raised message state
  | .outOfFuel state => .outOfFuel state

/-! The target fragment used by the leave-create workflow.  It uses the same
ordered effects as `railsCreateEffectProgram`; the only abstraction is that the
policy decision is precomputed from the controller's `used` parameter instead
of being re-read from the owner row. -/
def targetCreateProgram (totalDays usedDays requestDays : Nat) (replay : Bool) :
    TargetStmt Rails.ApplicationWorld.State :=
  .read "employee_before" "employee_read" <|
    .transaction <|
      .read "employee_in" "employee_read" <|
        .read "request_in" "request_read" <|
          if replay then
            .ret (.nat 200)
          else
            .ite (.le (.nat (usedDays + requestDays)) (.nat totalDays))
              (.exec "request_insert" <|
                .exec "audit_insert" <|
                  .ret (.nat 201))
              (.ret (.nat 422))

/-- The target fragment used by the leave-approve workflow. -/
def targetApproveProgram (authorized alreadyApproved : Bool)
    (totalDays usedDays requestDays : Nat) : TargetStmt Rails.ApplicationWorld.State :=
  .read "request_before" "request_read" <|
    .read "employee_before" "employee_read" <|
      if !authorized then
        .ret (.nat 403)
      else
        .transaction <|
          .read "employee_in" "employee_read" <|
            .read "request_in" "request_read" <|
              if alreadyApproved then
                .ret (.nat 200)
              else
                .ite (.le (.nat (usedDays + requestDays)) (.nat totalDays))
                  (.exec "employee_update" <|
                    .exec "request_update" <|
                      .exec "audit_insert" <|
                        .ret (.nat 200))
                  (.exec "audit_insert" <|
                    .ret (.nat 422))

/-- Project the create program's `(status, used)` return value to the observable
status, keeping the final state and the exception/out-of-fuel constructors. -/
def observeCreateOutcome {Store : Type} :
    LeanRuby.Effect.Outcome (Nat × Nat)
      (LeanRuby.Effect.TransactionState Store) →
    LeanRuby.Effect.Outcome LeanRuby.CoreToRuby.Val
      (LeanRuby.Effect.TransactionState Store)
  | .returned (status, _) state => .returned (.nat status) state
  | .raised message state => .raised message state
  | .outOfFuel state => .outOfFuel state

/-- The target create fragment has the same status, final application world,
ordered effect trace, and transaction closure as the Level 2 effect program on
the fresh-insert path. -/
theorem targetCreateProgram_insert_matches_effectProgram
    (totalDays requestDays requestId : Nat) (key : String)
    (world : Rails.ApplicationWorld.State)
    (hFits : decide (world.usedDays + requestDays ≤ totalDays) = true) :
    (evalTargetStmt (railsCreateAdapter totalDays requestDays requestId key) 16
        (targetCreateProgram totalDays world.usedDays requestDays false) []
        ⟨.outside world, []⟩).finish =
      observeCreateOutcome
        (run (strictTransactionHandler (railsCreateAdapter totalDays requestDays requestId key))
          16 (railsCreateEffectProgram totalDays world.usedDays requestDays false)
          ⟨.outside world, []⟩) := by
  simp [observeCreateOutcome, evalTargetStmt, TargetExpr.eval, targetCreateProgram,
    railsCreateAdapter, TargetRun.returned, TargetRun.finish, railsCreateEffectProgram, run,
    railsPolicyCore_sound, strictTransactionHandler, LeanRuby.Effect.currentVisibleStore, hFits]

/-- The replay path: the target program reads the same rows, commits without a
write, and returns 200; the Level 2 program has the same observation. -/
theorem targetCreateProgram_replay_matches_effectProgram
    (totalDays usedDays requestDays requestId : Nat) (key : String)
    (world : Rails.ApplicationWorld.State) :
    (evalTargetStmt (railsCreateAdapter totalDays requestDays requestId key) 16
        (targetCreateProgram totalDays usedDays requestDays true) []
        ⟨.outside world, []⟩).finish =
      observeCreateOutcome
        (run (strictTransactionHandler (railsCreateAdapter totalDays requestDays requestId key))
          16 (railsCreateEffectProgram totalDays usedDays requestDays true)
          ⟨.outside world, []⟩) := by
  simp [observeCreateOutcome, evalTargetStmt, TargetExpr.eval, targetCreateProgram,
    railsCreateAdapter, TargetRun.returned, TargetRun.finish, railsCreateEffectProgram, run,
    railsPolicyCore_sound, strictTransactionHandler, LeanRuby.Effect.currentVisibleStore]

/-- The rejected path: both machines commit the read-only transaction and
return 422 with no write effect. -/
theorem targetCreateProgram_reject_matches_effectProgram
    (totalDays usedDays requestDays requestId : Nat) (key : String)
    (world : Rails.ApplicationWorld.State)
    (hFits : decide (usedDays + requestDays ≤ totalDays) = false) :
    (evalTargetStmt (railsCreateAdapter totalDays requestDays requestId key) 16
        (targetCreateProgram totalDays usedDays requestDays false) []
        ⟨.outside world, []⟩).finish =
      observeCreateOutcome
        (run (strictTransactionHandler (railsCreateAdapter totalDays requestDays requestId key))
          16 (railsCreateEffectProgram totalDays usedDays requestDays false)
          ⟨.outside world, []⟩) := by
  simp [observeCreateOutcome, evalTargetStmt, TargetExpr.eval, targetCreateProgram,
    railsCreateAdapter, TargetRun.returned, TargetRun.finish, railsCreateEffectProgram, run,
    railsPolicyCore_sound, strictTransactionHandler, LeanRuby.Effect.currentVisibleStore, hFits]

/-- Zero fuel is an explicit `outOfFuel` observation, not a silent return. -/
theorem target_zero_fuel_is_out_of_fuel {Store : Type}
    (adapter : LeanRuby.Effect.TransactionalAdapter Store) (statement : TargetStmt Store)
    (env : List (String × LeanRuby.CoreToRuby.Val))
    (state : LeanRuby.Effect.State (LeanRuby.Effect.TransactionState Store)) :
    (evalTargetStmt adapter 0 statement env state).finish = .outOfFuel state := by
  simp [evalTargetStmt, TargetRun.outOfFuel, TargetRun.finish]

/-- Explicit target `raise` is observable without consuming an effect step. -/
theorem target_raise_is_raised {Store : Type}
    (adapter : LeanRuby.Effect.TransactionalAdapter Store) (message : String)
    (state : LeanRuby.Effect.State (LeanRuby.Effect.TransactionState Store)) :
    (evalTargetStmt adapter 16 (.raise message : TargetStmt Store) [] state).finish =
      .raised message state := by
  simp [evalTargetStmt, TargetRun.returned, TargetRun.finish]

/-- A raise inside a target transaction rolls the working store back and
records a rollback event before the exception leaves the block. -/
theorem target_transaction_raise_rolls_back {Store : Type}
    (adapter : LeanRuby.Effect.TransactionalAdapter Store) (initial : Store)
    (message : String) :
    (evalTargetStmt adapter 16
        (.transaction (.raise message) : TargetStmt Store) []
        ⟨.outside initial, []⟩).finish =
      .raised message
        { store := .outside initial,
          trace := [LeanRuby.Effect.Request.event .beginTransaction,
                    LeanRuby.Effect.Request.event .rollbackTransaction] } := by
  simp [evalTargetStmt, TargetRun.returned, TargetRun.finish]

/-! ## Property-level proof-target binding

The theorem below is conditional on a `WorkflowBinding` equal to the reviewed
create target. The imported SQL artifact and the extracted controller AST
have distinct digests. These pins identify inputs. They do not prove the
extractor correct. The Lean kernel checks the transition and observation
part; a repository test (`test/rails_formal_test.rb`) checks that the hashes in
`rails_example/formal/proof_target_binding.json` match the real files.
-/

structure WorkflowBinding where
  generatedAstModule : String
  generatedAstSha256 : String
  controllerAstSha256 : String
  abstractionMap : String
  implementationSha256 : String
  contractSha256 : String
  unsupportedTransitions : List String
  lostInformation : List String
  deriving Repr, BEq, DecidableEq

def isLowerHex (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

def isSha256 (value : String) : Bool :=
  value.length = 64 && value.toList.all isLowerHex

/-- Unsupported transitions are excluded from this single create step.
The repository manifest separately lists transitions outside the workflow. -/
def reviewedCreateBinding : WorkflowBinding where
  generatedAstModule := "Rails.ImportedLeaveSqlEffects"
  generatedAstSha256 := "58f2a382acf8d6e5445aaa12ceafe0a9a4c0dd10e6c6430967683054d2376ac6"
  controllerAstSha256 := "aa2c327c465063ed10eaab2b1a14413cdbebab885cc943cc875d45a5af22a2d2"
  abstractionMap := "Rails.LeaveApprovalRefinement.relates"
  implementationSha256 := "63104f911103cbe0c437b6e0582e5b270151804c70dabe979a148bc7224e66e8"
  contractSha256 := "657e644f736fa658d5d7129d487bb6ed97a828ad3c709f4d5fe3c87b159e9c89"
  unsupportedTransitions := []
  lostInformation := ["row identity and audit primary keys", "HTTP headers and rendering",
    "PostgreSQL MVCC snapshots"]

structure BindingClosed (binding : WorkflowBinding) : Prop where
  reviewed : binding = reviewedCreateBinding
  generatedAstPresent : binding.generatedAstModule ≠ ""
  abstractionMapPresent : binding.abstractionMap ≠ ""
  implementationHash : isSha256 binding.implementationSha256 = true
  contractHash : isSha256 binding.contractSha256 = true
  supportedSubset : binding.unsupportedTransitions = []

theorem reviewedCreateBinding_closed : BindingClosed reviewedCreateBinding :=
  ⟨rfl, by decide, by decide, by decide, by decide, rfl⟩

theorem different_create_target_rejected (binding : WorkflowBinding)
    (h : binding ≠ reviewedCreateBinding) : ¬ BindingClosed binding :=
  fun closed => h closed.reviewed

theorem empty_hash_is_rejected :
    isSha256 "" = false := by decide

theorem short_hash_is_rejected (value : String) (hLen : value.length < 64) :
    isSha256 value = false := by
  unfold isSha256
  have hNe : value.length ≠ 64 := by omega
  simp [hNe]

/-- A bounded leave-create workflow.  The caller supplies the generated AST
binding and the admitted controller preconditions; the theorem returns the
Level 2 run, the concrete Rails transition, the Quint abstract execution, and
the equality of the observed effect trace. -/
theorem bounded_create_workflow_conditional
    (binding : WorkflowBinding) (hBinding : BindingClosed binding)
    (totalDays requestDays requestId : Nat) (key : String)
    (s : Rails.LeaveApprovalRefinement.ConcreteState totalDays)
    (hPos : 0 < requestDays)
    (hCons : Rails.LeaveApprovalRefinement.createConsistent requestId requestDays key s.world) :
    ∃ (finalTrace : List LeanRuby.Effect.Event)
      (s' : Rails.LeaveApprovalRefinement.ConcreteState totalDays)
      (a' : Rails.ApplicationWorld.State)
      (effects : List String),
      let replay := match Rails.RequestCreation.findByKey key s.world.requests with
        | some row => decide (row.id == requestId && row.requestedDays == requestDays)
        | none => false
      let stepResult := Rails.ApplicationWorld.create
        (Rails.LeaveApprovalRefinement.fixedCreateConfig totalDays s.world.usedDays requestDays)
        requestId key s.world
      let status := applicationStatusNumber stepResult.2
      effects = (Rails.LeaveApproval.creationEffects true true replay
        (decide (s.world.usedDays + requestDays ≤ totalDays))).map
          Rails.LeaveApproval.effectLabel ∧
      LeanRuby.Effect.run
          (LeanRuby.Effect.strictTransactionHandler
            (railsCreateAdapter totalDays requestDays requestId key)) 16
          (railsCreateEffectProgram totalDays s.world.usedDays requestDays replay)
          ⟨.outside s.world, []⟩ =
        .returned (status, stepResult.1.usedDays) ⟨.outside stepResult.1, finalTrace⟩ ∧
      LeanRuby.Effect.transactionSafe false finalTrace = true ∧
      finalTrace.filterMap railsEventLabel = effects ∧
      Rails.LeaveApprovalRefinement.ConcreteStep totalDays s
        (.visible (.create requestId requestDays key status stepResult.1.usedDays effects)) s' ∧
      Rails.TraceRefinement.Executes (Rails.LeaveApprovalRefinement.quintSystem totalDays)
        [.create requestId requestDays key status stepResult.1.usedDays effects] s.world a' ∧
      s'.world = a' ∧
      binding = reviewedCreateBinding ∧
      binding.generatedAstModule ≠ "" ∧ binding.abstractionMap ≠ "" ∧
      isSha256 binding.implementationSha256 = true ∧
      isSha256 binding.contractSha256 = true ∧
      binding.unsupportedTransitions = [] := by
  obtain ⟨finalTrace, hRun, hSafe, hEffects, hClosed, s', hStep⟩ :=
    railsCreateEffectProgram_refines_concreteSystem totalDays requestDays requestId key s hPos hCons
  let event : Rails.TraceRefinement.TraceEvent Rails.LeaveApprovalRefinement.VisibleEvent :=
    .visible (.create requestId requestDays key
      (applicationStatusNumber
        (Rails.ApplicationWorld.create
          (Rails.LeaveApprovalRefinement.fixedCreateConfig totalDays s.world.usedDays requestDays)
          requestId key s.world).2)
      (Rails.ApplicationWorld.create
        (Rails.LeaveApprovalRefinement.fixedCreateConfig totalDays s.world.usedDays requestDays)
        requestId key s.world).1.usedDays
      ((Rails.LeaveApproval.creationEffects true true
        (match Rails.RequestCreation.findByKey key s.world.requests with
          | some row => decide (row.id == requestId && row.requestedDays == requestDays)
          | none => false)
        (decide (s.world.usedDays + requestDays ≤ totalDays))).map
          Rails.LeaveApproval.effectLabel))
  have hStep' : (Rails.LeaveApprovalRefinement.concreteSystem totalDays).step s event s' := by
    simpa [event, decide_eq_true_eq] using hStep
  have hExec : Rails.TraceRefinement.Executes
      (Rails.LeaveApprovalRefinement.concreteSystem totalDays) [event] s s' :=
    .cons hStep' (.nil s')
  obtain ⟨a', hAbstract, hRel⟩ :=
    Rails.TraceRefinement.weakForwardSimulation_executes
      (Rails.LeaveApprovalRefinement.railsConcreteRefinesQuint totalDays)
      (by rfl : Rails.LeaveApprovalRefinement.relates totalDays s s.world) hExec
  refine ⟨finalTrace, s', a',
    (Rails.LeaveApproval.creationEffects true true
      (match Rails.RequestCreation.findByKey key s.world.requests with
        | some row => decide (row.id == requestId && row.requestedDays == requestDays)
        | none => false)
      (decide (s.world.usedDays + requestDays ≤ totalDays))).map
        Rails.LeaveApproval.effectLabel, ?_, hRun, hSafe, hEffects, hStep, ?_, hRel,
    hBinding.reviewed, hBinding.generatedAstPresent, hBinding.abstractionMapPresent,
    hBinding.implementationHash, hBinding.contractHash, hBinding.supportedSubset⟩
  · rfl
  · simpa [event, Rails.TraceRefinement.visibleTrace] using hAbstract

/-- The forbidden approve path: both machines read the request and employee,
return 403, and open no transaction. -/
theorem targetApproveProgram_forbidden_matches_effectProgram
    (totalDays usedDays requestDays requestId actorId : Nat)
    (world : Rails.ApplicationWorld.State) (hActor : actorId ≠ 10) :
    (evalTargetStmt (railsApproveAdapter actorId totalDays requestId) 16
        (targetApproveProgram false false totalDays usedDays requestDays) []
        ⟨.outside world, []⟩).finish =
      observeCreateOutcome
        (run (strictTransactionHandler (railsApproveAdapter actorId totalDays requestId))
          16 (railsApproveEffectProgram actorId totalDays usedDays requestDays false)
          ⟨.outside world, []⟩) := by
  have hAuth : quintApprovalAuthorized actorId = false := by
    simp [quintApprovalAuthorized, hActor]
  simp [observeCreateOutcome, evalTargetStmt, TargetExpr.eval, targetApproveProgram,
    railsApproveAdapter, TargetRun.returned, TargetRun.finish, railsApproveEffectProgram,
    run, railsAuthCore_sound, strictTransactionHandler, hAuth]

/-- The successful approve path: both machines begin, read, update the
employee and request, insert the audit row, commit, and return 200. -/
theorem targetApproveProgram_approved_matches_effectProgram
    (totalDays usedDays requestDays requestId actorId : Nat)
    (world : Rails.ApplicationWorld.State)
    (hAuthorized : quintApprovalAuthorized actorId = true)
    (hFits : decide (usedDays + requestDays ≤ totalDays) = true) :
    (evalTargetStmt (railsApproveAdapter actorId totalDays requestId) 16
        (targetApproveProgram true false totalDays usedDays requestDays) []
        ⟨.outside world, []⟩).finish =
      observeCreateOutcome
        (run (strictTransactionHandler (railsApproveAdapter actorId totalDays requestId))
          16 (railsApproveEffectProgram actorId totalDays usedDays requestDays false)
          ⟨.outside world, []⟩) := by
  simp [observeCreateOutcome, evalTargetStmt, TargetExpr.eval, targetApproveProgram,
    railsApproveAdapter, TargetRun.returned, TargetRun.finish, railsApproveEffectProgram,
    run, railsAuthCore_sound, railsPolicyCore_sound, strictTransactionHandler,
    LeanRuby.Effect.currentVisibleStore, hAuthorized, hFits]

end Rails.EffectBridge
