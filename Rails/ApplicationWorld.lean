import Rails.ApprovalWorld
import Rails.RequestCreation

namespace Rails.ApplicationWorld

open Examples.Authorization
open Examples.PaidLeave
open Rails.ApprovalWorld
open Rails.RequestCreation

structure State where
  usedDays : Nat
  approvedRequestIds : List Nat
  requests : List RequestRow
  deriving Repr, BEq, DecidableEq

inductive StatusCode where
  | ok
  | created
  | unprocessable
  | forbidden
  | conflict
  | notFound
  deriving Repr, BEq, DecidableEq

def createConfig (config : RequestCreation.Config) (state : State) : RequestCreation.Config :=
  { config with usedDays := state.usedDays }

def create (config : RequestCreation.Config) (requestId : Nat) (key : String)
    (state : State) : State × StatusCode :=
  let creationState : RequestCreation.State := ⟨state.requests⟩
  let (next, result) := RequestCreation.create (createConfig config state) requestId key creationState
  let status := match result with
    | .created => StatusCode.created
    | .replayed => StatusCode.ok
    | .rejected => StatusCode.unprocessable
    | .forbidden => StatusCode.forbidden
    | .conflict => StatusCode.conflict
  ({ state with requests := next.rows }, status)

/-- Approve only an existing abstract request row. The finite model preserves the
    database's ordered row set and the owner's shared usage across request IDs. -/
def approve (config : ApprovalWorld.Config) (requestId : Nat) (state : State) : State × StatusCode :=
  match state.requests.find? (fun row => row.id == requestId) with
  | none => (state, .notFound)
  | some row =>
    let requestConfig := { config with requestDays := row.requestedDays }
    let approvalState : ApprovalWorld.State := ⟨state.usedDays, state.approvedRequestIds⟩
    let (next, status) := ApprovalWorld.approve requestConfig requestId approvalState
    let resultStatus := match status with
      | ApprovalWorld.StatusCode.ok => StatusCode.ok
      | ApprovalWorld.StatusCode.unprocessable => StatusCode.unprocessable
      | ApprovalWorld.StatusCode.forbidden => StatusCode.forbidden
    ({ state with usedDays := next.usedDays, approvedRequestIds := next.approvedRequestIds }, resultStatus)

def withinBalance (totalDays : Nat) (state : State) : Prop := state.usedDays ≤ totalDays

theorem create_preserves_used_days (config : RequestCreation.Config) (requestId : Nat)
    (key : String) (state : State) : (create config requestId key state).1.usedDays = state.usedDays := by
  simp [create, RequestCreation.create]

/-- Any application-level create result other than a fresh 201-style insert
    preserves the complete owner/request state. The modeled replay, conflict,
    policy-rejection, and authorization-failure branches are all atomic. -/
theorem non_created_create_preserves_application_state
    (config : RequestCreation.Config) (requestId : Nat) (key : String) (state : State)
    (hNotCreated : (create config requestId key state).2 ≠ StatusCode.created) :
    (create config requestId key state).1 = state := by
  let creationState : RequestCreation.State := ⟨state.requests⟩
  let core := RequestCreation.create (createConfig config state) requestId key creationState
  have hCoreNotCreated : core.2 ≠ RequestCreation.Result.created := by
    intro hCreated
    apply hNotCreated
    simp [create, core, creationState, hCreated]
  have hCore := RequestCreation.non_created_create_preserves_state
    (createConfig config state) requestId key creationState hCoreNotCreated
  have hCoreRows : core.1.rows = state.requests := congrArg RequestCreation.State.rows hCore
  simp [create, creationState, core, hCoreRows]

/-- Application-level creates retain every request row already present in the
    state; the underlying request-creation transition only appends on success. -/
theorem create_preserves_existing_request_rows (config : RequestCreation.Config)
    (requestId : Nat) (key : String) (state : State) :
    ∀ row, row ∈ state.requests → row ∈ (create config requestId key state).1.requests := by
  intro row hRow
  let creationState : RequestCreation.State := ⟨state.requests⟩
  have hCore := RequestCreation.create_preserves_existing_rows
    (createConfig config state) requestId key creationState row hRow
  simpa [create, createConfig, creationState] using hCore

theorem approve_missing_request_is_not_found (config : ApprovalWorld.Config) (requestId : Nat)
    (state : State)
    (hMissing : state.requests.find? (fun row => row.id == requestId) = none) :
    (approve config requestId state).1 = state ∧
      (approve config requestId state).2 = StatusCode.notFound := by
  simp [approve, hMissing]

/-- Any modeled approval failure is state-atomic at the application boundary:
    forbidden, insufficient-balance, and missing-row outcomes preserve rows,
    usage, and the approved-ID set. -/
theorem non_ok_approval_preserves_application_state
    (config : ApprovalWorld.Config) (requestId : Nat) (state : State)
    (hNonOk : (approve config requestId state).2 ≠ StatusCode.ok) :
    (approve config requestId state).1 = state := by
  cases hRow : state.requests.find? (fun row => row.id == requestId) with
  | none => simp [approve, hRow]
  | some row =>
      let requestConfig := { config with requestDays := row.requestedDays }
      let approvalState : ApprovalWorld.State := ⟨state.usedDays, state.approvedRequestIds⟩
      have hCoreNonOk :
          (ApprovalWorld.approve requestConfig requestId approvalState).2 ≠
            ApprovalWorld.StatusCode.ok := by
        intro hOk
        have hMapped : (approve config requestId state).2 = StatusCode.ok := by
          simp only [approve, hRow]
          rw [hOk]
        exact hNonOk hMapped
      have hCore := ApprovalWorld.non_ok_approval_preserves_state
        requestConfig approvalState requestId hCoreNonOk
      have hCoreFields :
          (ApprovalWorld.approve requestConfig requestId approvalState).1 = approvalState := hCore
      simp [approve, hRow, requestConfig, approvalState, hCoreFields]

theorem create_preserves_balance (config : RequestCreation.Config) (requestId : Nat) (key : String)
    (state : State) : withinBalance config.totalDays state →
      withinBalance config.totalDays (create config requestId key state).1 := by
  intro h
  exact h

theorem approve_preserves_balance (config : ApprovalWorld.Config) (requestId : Nat)
    (state : State) (hWithin : withinBalance config.totalDays state)
    (hAllowNegative : config.policy.allowNegative = false) :
    withinBalance config.totalDays (approve config requestId state).1 := by
  unfold withinBalance approve
  cases hRow : state.requests.find? (fun row => row.id == requestId) with
  | none => exact hWithin
  | some row =>
    let approvalState : ApprovalWorld.State := ⟨state.usedDays, state.approvedRequestIds⟩
    have hCore := ApprovalWorld.approve_preserves_balance
      { config with requestDays := row.requestedDays } approvalState requestId hWithin hAllowNegative
    simpa [approvalState, ApprovalWorld.withinBalance] using hCore

end Rails.ApplicationWorld
