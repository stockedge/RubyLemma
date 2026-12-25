import Examples.Authorization
import Examples.PaidLeave

namespace Rails.LeaveApproval

open Examples.Authorization
open Examples.PaidLeave

inductive RequestStatus where
  | pending
  | approved (approverId remainingAfter usedAfter : Nat)
  deriving Repr, BEq, DecidableEq

structure State where
  used : Nat
  status : RequestStatus
  approvedEventCount : Nat
  deriving Repr, BEq, DecidableEq

structure Config where
  owner : LeaveParty
  actor : LeaveParty
  requestDays : Nat
  totalDays : Nat
  tenureMonths : Nat
  policy : LeavePolicy

inductive Observation where
  | approved (remainingAfter usedAfter : Nat) (replayed : Bool)
  | rejected (reason : String)
  | forbidden
  deriving Repr, BEq, DecidableEq

/-- The application-level database effects represented by the Rails adapter and
    its finite Quint model. This is an abstract contract, not SQL semantics. -/
inductive Effect where
  | employeeRead
  | requestRead
  | auditRead
  | beginTransaction
  | requestInsert
  | employeeUpdate
  | requestUpdate
  | auditInsert
  | commit
  deriving Repr, BEq, DecidableEq

def effectLabel : Effect → String
  | .employeeRead => "employee_read"
  | .requestRead => "request_read"
  | .auditRead => "audit_read"
  | .beginTransaction => "transaction_begin"
  | .requestInsert => "request_insert"
  | .employeeUpdate => "employee_update"
  | .requestUpdate => "request_update"
  | .auditInsert => "audit_insert"
  | .commit => "transaction_commit"

/-- Abstract ordered effect trace for one Rails approval request. -/
def approvalEffects (config : Config) (state : State) : List Effect :=
  if !authorizeLeave config.actor .approve config.owner then
    [.requestRead, .employeeRead]
  else match state.status with
    | .approved .. =>
        [.requestRead, .employeeRead, .beginTransaction, .employeeRead,
          .requestRead, .commit]
    | .pending =>
        match evaluateLeaveRequest config.totalDays state.used config.requestDays
            config.tenureMonths config.policy with
        | .approved _ =>
            [.requestRead, .employeeRead, .beginTransaction, .employeeRead,
              .requestRead, .employeeUpdate, .requestUpdate, .auditInsert, .commit]
        | .rejected _ =>
            [.requestRead, .employeeRead, .beginTransaction, .employeeRead,
              .requestRead, .auditInsert, .commit]

/-- Structural transaction check for the abstract effect alphabet. Reads may
    occur outside a transaction; every write must occur inside one closed
    transaction, with no nesting. -/
def effectTraceSafe (inTransaction : Bool) : List Effect → Bool
  | [] => !inTransaction
  | .employeeRead :: rest => effectTraceSafe inTransaction rest
  | .requestRead :: rest => effectTraceSafe inTransaction rest
  | .auditRead :: rest => effectTraceSafe inTransaction rest
  | .beginTransaction :: rest => !inTransaction && effectTraceSafe true rest
  | .commit :: rest => inTransaction && effectTraceSafe false rest
  | .requestInsert :: rest => inTransaction && effectTraceSafe inTransaction rest
  | .employeeUpdate :: rest => inTransaction && effectTraceSafe inTransaction rest
  | .requestUpdate :: rest => inTransaction && effectTraceSafe inTransaction rest
  | .auditInsert :: rest => inTransaction && effectTraceSafe inTransaction rest

theorem effectTraceSafe_append_of_safe (effects suffix : List Effect)
    (inTransaction : Bool)
    (hEffects : effectTraceSafe inTransaction effects = true)
    (hSuffix : effectTraceSafe false suffix = true) :
    effectTraceSafe inTransaction (effects ++ suffix) = true := by
  induction effects generalizing inTransaction with
  | nil =>
      cases inTransaction <;> simp [effectTraceSafe] at hEffects ⊢
      exact hSuffix
  | cons effect rest ih =>
      cases effect with
      | employeeRead =>
          simp only [effectTraceSafe] at hEffects ⊢
          exact ih inTransaction hEffects
      | requestRead =>
          simp only [effectTraceSafe] at hEffects ⊢
          exact ih inTransaction hEffects
      | auditRead =>
          simp only [effectTraceSafe] at hEffects ⊢
          exact ih inTransaction hEffects
      | beginTransaction =>
          simp only [effectTraceSafe, Bool.and_eq_true] at hEffects ⊢
          rcases hEffects with ⟨hOutside, hRest⟩
          have hStart : inTransaction = false := by
            cases inTransaction <;> simp_all
          subst inTransaction
          simpa [effectTraceSafe] using ih true hRest
      | commit =>
          simp only [effectTraceSafe, Bool.and_eq_true] at hEffects ⊢
          rcases hEffects with ⟨hInside, hRest⟩
          cases inTransaction with
          | false => simp at hInside
          | true =>
              exact ih false hRest
      | requestInsert =>
          simp only [effectTraceSafe, Bool.and_eq_true] at hEffects ⊢
          rcases hEffects with ⟨hInside, hRest⟩
          cases inTransaction with
          | false => simp at hInside
          | true =>
              exact ih true hRest
      | employeeUpdate =>
          simp only [effectTraceSafe, Bool.and_eq_true] at hEffects ⊢
          rcases hEffects with ⟨hInside, hRest⟩
          cases inTransaction with
          | false => simp at hInside
          | true =>
              exact ih true hRest
      | requestUpdate =>
          simp only [effectTraceSafe, Bool.and_eq_true] at hEffects ⊢
          rcases hEffects with ⟨hInside, hRest⟩
          cases inTransaction with
          | false => simp at hInside
          | true =>
              exact ih true hRest
      | auditInsert =>
          simp only [effectTraceSafe, Bool.and_eq_true] at hEffects ⊢
          rcases hEffects with ⟨hInside, hRest⟩
          cases inTransaction with
          | false => simp at hInside
          | true =>
              exact ih true hRest

theorem approval_effect_trace_is_transaction_safe (config : Config) (state : State) :
    effectTraceSafe false (approvalEffects config state) = true := by
  unfold approvalEffects
  by_cases hAuth : authorizeLeave config.actor .approve config.owner
  · simp [hAuth]
    cases state.status <;> simp [effectTraceSafe]
    split <;> simp [effectTraceSafe]
  · have hFalse : authorizeLeave config.actor .approve config.owner = false := by
      cases h : authorizeLeave config.actor .approve config.owner <;> simp_all
    simp [hFalse, effectTraceSafe]

/-- Abstract ordered effects for request creation in RailsLeaveRequestsController#create.
    `hasKey` controls the idempotency lookup; `replay` is meaningful only when it is true.
    The flags also capture authorization and policy acceptance. -/
def creationEffects (authorized hasKey replay policyAccepts : Bool) : List Effect :=
  if !authorized then [.employeeRead]
  else if hasKey && replay then
    [.employeeRead, .beginTransaction, .employeeRead, .requestRead, .commit]
  else if hasKey && policyAccepts then
    [.employeeRead, .beginTransaction, .employeeRead, .requestRead, .requestInsert,
      .auditInsert, .commit]
  else if hasKey then
    [.employeeRead, .beginTransaction, .employeeRead, .requestRead, .commit]
  else if policyAccepts then
    [.employeeRead, .beginTransaction, .employeeRead, .requestInsert, .auditInsert, .commit]
  else
    [.employeeRead, .beginTransaction, .employeeRead, .commit]

theorem creation_effect_trace_is_transaction_safe (authorized hasKey replay policyAccepts : Bool) :
    effectTraceSafe false (creationEffects authorized hasKey replay policyAccepts) = true := by
  cases authorized <;> cases hasKey <;> cases replay <;> cases policyAccepts <;>
    simp [creationEffects, effectTraceSafe]

theorem idempotent_creation_has_no_database_writes (policyAccepts : Bool) :
    creationEffects true true true policyAccepts =
      [.employeeRead, .beginTransaction, .employeeRead, .requestRead, .commit] := by
  simp [creationEffects]

theorem creation_without_key_omits_idempotency_lookup (policyAccepts : Bool) :
    creationEffects true false false policyAccepts =
      if policyAccepts then
        [.employeeRead, .beginTransaction, .employeeRead, .requestInsert, .auditInsert, .commit]
      else
        [.employeeRead, .beginTransaction, .employeeRead, .commit] := by
  cases policyAccepts <;> simp [creationEffects]

theorem approved_retry_has_no_database_writes (config : Config) (state : State)
    (approver remaining used : Nat)
    (hStatus : state.status = .approved approver remaining used)
    (hAuthorized : authorizeLeave config.actor .approve config.owner = true) :
    approvalEffects config state =
      [.requestRead, .employeeRead, .beginTransaction, .employeeRead,
        .requestRead, .commit] := by
  simp [approvalEffects, hStatus, hAuthorized]

def step (config : Config) (state : State) : State × Observation :=
  if !authorizeLeave config.actor .approve config.owner then
    (state, .forbidden)
  else
    match state.status with
    | .approved _ remaining used =>
        (state, .approved remaining used true)
    | .pending =>
        match evaluateLeaveRequest config.totalDays state.used config.requestDays
            config.tenureMonths config.policy with
        | .approved remaining =>
            ({ used := state.used + config.requestDays,
               status := .approved config.actor.employeeId remaining (state.used + config.requestDays),
               approvedEventCount := state.approvedEventCount + 1 },
             .approved remaining (state.used + config.requestDays) false)
        | .rejected reason => (state, .rejected reason)

inductive Operation where
  | approve
  | reject
  deriving Repr, BEq, DecidableEq

inductive ModelStatus where
  | pending
  | approved
  deriving Repr, BEq, DecidableEq

inductive StatusCode where
  | ok
  | unprocessable
  | forbidden
  deriving Repr, BEq, DecidableEq

structure AbstractState where
  used : Nat
  status : ModelStatus
  deriving Repr, BEq, DecidableEq

def abstractState (state : State) : AbstractState :=
  { used := state.used, status := match state.status with
      | .pending => .pending
      | .approved .. => .approved }

def abstractStep (config : Config) (state : State) : AbstractState × StatusCode :=
  if !authorizeLeave config.actor .approve config.owner then
    (abstractState state, StatusCode.forbidden)
  else
    match state.status with
    | .approved .. => (abstractState state, StatusCode.ok)
    | .pending =>
      match evaluateLeaveRequest config.totalDays state.used config.requestDays
          config.tenureMonths config.policy with
      | .approved _ =>
        ({ used := state.used + config.requestDays, status := ModelStatus.approved }, StatusCode.ok)
      | .rejected _ => (abstractState state, StatusCode.unprocessable)

def quintAbstractStep (config : Config) (state : AbstractState) : AbstractState × StatusCode :=
  if !authorizeLeave config.actor .approve config.owner then
    (state, StatusCode.forbidden)
  else
    match state.status with
    | .approved => (state, StatusCode.ok)
    | .pending =>
      match evaluateLeaveRequest config.totalDays state.used config.requestDays
          config.tenureMonths config.policy with
      | .approved _ => ({ used := state.used + config.requestDays, status := ModelStatus.approved }, StatusCode.ok)
      | .rejected _ => (state, StatusCode.unprocessable)

theorem emitted_step_matches_lean (config : Config) (state : State) :
    quintAbstractStep config (abstractState state) = abstractStep config state := by
  cases h : state.status <;> simp [quintAbstractStep, abstractStep, abstractState, h]

def leanStatus : RequestStatus → ModelStatus
  | .pending => .pending
  | .approved .. => .approved

def quintStep (status : ModelStatus) (operation : Operation) : ModelStatus :=
  match operation with
  | .approve => if status = .pending then .approved else status
  | .reject => if status = .pending then .pending else status

def abstractLeanStep (status : RequestStatus) (operation : Operation) : RequestStatus × ModelStatus :=
  match status, operation with
  | .pending, .approve => (.approved 0 0 0, .approved)
  | .pending, .reject => (.pending, .pending)
  | .approved approver remaining used, _ => (.approved approver remaining used, .approved)

/-- The exact enum transition encoded in Quint agrees with the Lean lowering of RequestStatus. -/
theorem compile_operation_correct (status : RequestStatus) (operation : Operation) :
    quintStep (leanStatus status) operation = (abstractLeanStep status operation).2 := by
  cases status <;> cases operation <;> rfl

def runLeanStatus : ModelStatus → List Operation → ModelStatus
  | status, [] => status
  | status, operation :: rest => runLeanStatus (quintStep status operation) rest

def runLean : RequestStatus → List Operation → RequestStatus
  | status, [] => status
  | status, operation :: rest => runLean (abstractLeanStep status operation).1 rest

def runQuint : ModelStatus → List Operation → ModelStatus
  | status, [] => status
  | status, operation :: rest => runQuint (quintStep status operation) rest

theorem operation_trace_correct (status : ModelStatus) (operations : List Operation) :
    runQuint status operations = runLeanStatus status operations := by
  induction operations generalizing status with
  | nil => rfl
  | cons operation rest ih =>
      cases status <;> cases operation <;>
        simp [runQuint, runLeanStatus, quintStep, ih]

theorem self_approval_preserves_state (state : State) (owner : LeaveParty)
    (config : Config) (hActor : config.actor.employeeId = owner.employeeId)
    (hOwner : config.owner = owner) :
    (step config state).1 = state := by
  simp [step, hOwner, authorizeLeave, hActor]

theorem approved_retry_does_not_consume (config : Config) (state : State)
    (_approver remaining used : Nat)
    (hStatus : state.status = .approved _approver remaining used)
    (hAuthorized : authorizeLeave config.actor .approve config.owner = true) :
    (step config state).1.used = state.used ∧
    (step config state).1.approvedEventCount = state.approvedEventCount := by
  simp [step, hAuthorized, hStatus]

end Rails.LeaveApproval
