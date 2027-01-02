namespace Rf36RailsD03

inductive Role where
  | member
  | manager
  | admin
  deriving DecidableEq, Repr

def createStatus (_actor _owner : Role) (_sameDepartment sameActor : Bool)
    (tenureMonths total used requested : Nat) : Nat :=
  if sameActor then
    if decide (6 ≤ tenureMonths ∧ 0 < requested ∧ used + requested ≤ total) then 201 else 422
  else 403

def roleCanApprove (actor owner : Role) (sameDepartment : Bool) : Bool :=
  match actor, owner with
  | .admin, _ => true
  | .manager, .member => sameDepartment
  | _, _ => false

def approvalEligible (tenureMonths total used requested : Nat) : Bool :=
  decide (6 ≤ tenureMonths ∧ 0 < requested ∧ used + requested ≤ total)

def approveStatus (actor owner : Role) (sameDepartment sameActor : Bool)
    (tenureMonths total used requested : Nat) : Nat :=
  if sameActor then 403
  else if roleCanApprove actor owner sameDepartment then
    if approvalEligible tenureMonths total used requested then 200 else 422
  else 403

theorem create_created_iff (actor owner : Role) (sameDepartment sameActor : Bool)
    (tenureMonths total used requested : Nat) :
    (createStatus actor owner sameDepartment sameActor tenureMonths total used requested = 201) ↔
      sameActor = true ∧ 6 ≤ tenureMonths ∧ 0 < requested ∧ used + requested ≤ total := by
  cases sameActor <;> simp [createStatus]

theorem approval_approved_iff (actor owner : Role) (sameDepartment sameActor : Bool)
    (tenureMonths total used requested : Nat) :
    (approveStatus actor owner sameDepartment sameActor tenureMonths total used requested = 200) ↔
      sameActor = false ∧
        (actor = .admin ∨ actor = .manager ∧ owner = .member ∧ sameDepartment = true) ∧
        6 ≤ tenureMonths ∧ 0 < requested ∧ used + requested ≤ total := by
  cases actor <;> cases owner <;> cases sameDepartment <;> cases sameActor <;>
    simp [approveStatus, roleCanApprove, approvalEligible]

structure PersistedApprovalState where
  usedDays : Nat
  approvedBy : Option Nat
  remainingAfter : Option Nat
  usedAfter : Option Nat
  approvedAuditCount : Nat
  rejectedAuditCount : Nat
  deriving DecidableEq, Repr

structure PersistedApprovalResult where
  state : PersistedApprovalState
  status : Nat
  replayed : Bool
  deriving DecidableEq, Repr

structure PersistedAuditIdentity where
  eventCode : Nat
  actorId : Nat
  employeeId : Nat
  requestId : Nat
  deriving DecidableEq, Repr

/-- Exact row identity check for an observed request owner and audit row.
    Event codes are supplied by the finite Rails adapter (approved = 1,
    rejected = 2). This is an equality predicate, not an authentication claim. -/
def persistedIdentityMatches (requestEmployeeId expectedEmployeeId : Nat)
    (audit : PersistedAuditIdentity) (expectedEvent expectedActor expectedRequest : Nat) : Bool :=
  decide (requestEmployeeId = expectedEmployeeId) &&
  decide (audit.eventCode = expectedEvent) &&
  decide (audit.actorId = expectedActor) &&
  decide (audit.employeeId = expectedEmployeeId) &&
  decide (audit.requestId = expectedRequest)

/-- One persisted Rails approval transition. A successful first approval writes
    the employee counter, request metadata, and one approval audit. An approved
    retry returns the saved request values without another write or audit. A
    policy rejection records its rejection audit. -/
def persistedApprovalStep (actor owner : Role) (sameDepartment sameActor : Bool)
    (tenureMonths total requested actorId : Nat) (state : PersistedApprovalState) :
    PersistedApprovalResult :=
  if sameActor || !roleCanApprove actor owner sameDepartment then
    { state := state, status := 403, replayed := false }
  else if state.approvedBy.isSome then
    { state := state, status := 200, replayed := true }
  else if approvalEligible tenureMonths total state.usedDays requested then
    let usedAfter := state.usedDays + requested
    { state := { state with usedDays := usedAfter, approvedBy := some actorId,
                             remainingAfter := some (total - usedAfter), usedAfter := some usedAfter,
                             approvedAuditCount := state.approvedAuditCount + 1 },
      status := 200, replayed := false }
  else
    { state := { state with rejectedAuditCount := state.rejectedAuditCount + 1 },
      status := 422, replayed := false }

/-- For a pending row, persisted transition status agrees with the D03
    independent approval decision. -/
theorem pending_persisted_status_matches_decision (actor owner : Role)
    (sameDepartment sameActor : Bool) (tenureMonths total used requested actorId : Nat)
    (state : PersistedApprovalState) (hPending : state.approvedBy = none)
    (hUsed : state.usedDays = used) :
    (persistedApprovalStep actor owner sameDepartment sameActor tenureMonths total requested actorId state).status =
      approveStatus actor owner sameDepartment sameActor tenureMonths total used requested := by
  cases sameActor with
  | true => simp [persistedApprovalStep, approveStatus]
  | false =>
      by_cases hAuthorized : roleCanApprove actor owner sameDepartment = true
      · simp [persistedApprovalStep, approveStatus, approvalEligible,
              hPending, hUsed, hAuthorized] <;> split <;> rfl
      · have hUnauthorized : roleCanApprove actor owner sameDepartment = false := by
          cases hRole : roleCanApprove actor owner sameDepartment <;> simp_all
        simp [persistedApprovalStep, approveStatus, hUnauthorized]

/-- An authorized pending approval consumes the requested days, stores the
    approver and post-approval counters, and inserts exactly one audit row. -/
theorem pending_eligible_approval_persists_effects (actor owner : Role)
    (sameDepartment : Bool) (tenureMonths total requested actorId : Nat)
    (state : PersistedApprovalState) (hAuthorized : roleCanApprove actor owner sameDepartment = true)
    (hPending : state.approvedBy = none)
    (hEligible : approvalEligible tenureMonths total state.usedDays requested = true) :
    (persistedApprovalStep actor owner sameDepartment false tenureMonths total requested actorId state).state =
      { state with usedDays := state.usedDays + requested, approvedBy := some actorId,
                   remainingAfter := some (total - (state.usedDays + requested)),
                   usedAfter := some (state.usedDays + requested),
                   approvedAuditCount := state.approvedAuditCount + 1 } := by
  simp [persistedApprovalStep, hAuthorized, hPending, hEligible]

/-- An authorized retry of an approved row is read-only and reuses its saved
    counter, request metadata, and audit history. -/
theorem approved_retry_preserves_persisted_effects (actor owner : Role)
    (sameDepartment : Bool) (tenureMonths total requested actorId : Nat)
    (state : PersistedApprovalState) (hAuthorized : roleCanApprove actor owner sameDepartment = true)
    (hApproved : state.approvedBy.isSome = true) :
    persistedApprovalStep actor owner sameDepartment false tenureMonths total requested actorId state =
      { state := state, status := 200, replayed := true } := by
  simp [persistedApprovalStep, hAuthorized, hApproved]

#print axioms create_created_iff
#print axioms approval_approved_iff

end Rf36RailsD03
