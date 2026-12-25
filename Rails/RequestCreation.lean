import Examples.Authorization
import Examples.PaidLeave

namespace Rails.RequestCreation

open Examples.Authorization
open Examples.PaidLeave

structure RequestRow where
  id : Nat
  requestedDays : Nat
  idempotencyKey : String
  deriving Repr, BEq, DecidableEq

structure State where
  rows : List RequestRow
  deriving Repr, BEq, DecidableEq

structure Config where
  owner : LeaveParty
  actor : LeaveParty
  totalDays : Nat
  usedDays : Nat
  requestDays : Nat
  tenureMonths : Nat
  policy : LeavePolicy

inductive Result where
  | created
  | replayed
  | rejected
  | forbidden
  | conflict
  deriving Repr, BEq, DecidableEq

def findByKey (key : String) : List RequestRow → Option RequestRow
  | [] => none
  | row :: rest => if row.idempotencyKey == key then some row else findByKey key rest

theorem findByKey_result_has_key {key : String} {rows : List RequestRow}
    {row : RequestRow} (hFound : findByKey key rows = some row) :
    row.idempotencyKey = key := by
  induction rows with
  | nil => simp [findByKey] at hFound
  | cons head tail ih =>
      by_cases hHead : head.idempotencyKey == key
      · simp [findByKey, hHead] at hFound
        cases hFound
        exact beq_iff_eq.mp hHead
      · have hTail : findByKey key tail = some row := by
          simpa [findByKey, hHead] using hFound
        exact ih hTail

theorem findByKey_result_mem {key : String} {rows : List RequestRow}
    {row : RequestRow} (hFound : findByKey key rows = some row) :
    row ∈ rows := by
  induction rows with
  | nil => simp [findByKey] at hFound
  | cons head tail ih =>
      by_cases hHead : head.idempotencyKey == key
      · simp [findByKey, hHead] at hFound
        cases hFound
        simp
      · have hTail : findByKey key tail = some row := by
          simpa [findByKey, hHead] using hFound
        exact List.mem_cons_of_mem _ (ih hTail)

theorem findByKey_some_of_mem_key {key : String} {rows : List RequestRow}
    {row : RequestRow} (hMem : row ∈ rows) (hKey : row.idempotencyKey = key) :
    ∃ found, findByKey key rows = some found := by
  induction rows with
  | nil => simp at hMem
  | cons head tail ih =>
      rcases List.mem_cons.mp hMem with hHead | hTail
      · subst row
        refine ⟨head, ?_⟩
        simp [findByKey, hKey]
      · by_cases hHeadKey : head.idempotencyKey == key
        · exact ⟨head, by simp [findByKey, hHeadKey]⟩
        · obtain ⟨found, hFound⟩ := ih hTail
          exact ⟨found, by simpa [findByKey, hHeadKey] using hFound⟩

/-- Create one pending leave request. The request ID is a finite-model identity;
    the real Rails database assigns the row's primary key. -/
def create (config : Config) (requestId : Nat) (key : String) (state : State) : State × Result :=
  if !authorizeLeave config.actor .request config.owner then
    (state, .forbidden)
  else
    match findByKey key state.rows with
    | some row =>
        if row.id == requestId && row.requestedDays == config.requestDays then
          (state, .replayed)
        else
          (state, .conflict)
    | none =>
        if requestId ∈ state.rows.map RequestRow.id then
          (state, .conflict)
        else
          match evaluateLeaveRequest config.totalDays config.usedDays config.requestDays
              config.tenureMonths config.policy with
          | .approved _ =>
              ({ rows := state.rows ++ [{ id := requestId, requestedDays := config.requestDays,
                                          idempotencyKey := key }] }, .created)
          | .rejected _ => (state, .rejected)

/-- A create transition never removes a row that was already in its input
    state. The successful fresh branch only appends one row. -/
theorem create_preserves_existing_rows (config : Config) (requestId : Nat)
    (key : String) (state : State) :
    ∀ row, row ∈ state.rows → row ∈ (create config requestId key state).1.rows := by
  intro row hRow
  by_cases hAuthorized : authorizeLeave config.actor .request config.owner = true
  · unfold create
    simp only [hAuthorized, Bool.not_true]
    cases hKey : findByKey key state.rows with
    | some existing =>
        by_cases hReplay : existing.id == requestId &&
            existing.requestedDays == config.requestDays
        · simp [hReplay, hRow]
        · simp [hReplay, hRow]
    | none =>
        by_cases hFresh : requestId ∈ state.rows.map RequestRow.id
        · simp [hFresh, hRow]
        · cases hDecision : evaluateLeaveRequest config.totalDays config.usedDays
              config.requestDays config.tenureMonths config.policy with
          | approved remaining => simp [hFresh, List.mem_append, hRow]
          | rejected reason => simp [hFresh, hRow]
  · have hUnauthorized : authorizeLeave config.actor .request config.owner = false := by
      cases hAuth : authorizeLeave config.actor .request config.owner <;> simp_all
    simp [create, hUnauthorized, hRow]

/-- A create transition preserves any predicate on old rows and establishes it
    for the single row it may append. Replay, conflict, rejection, and forbidden
    branches only retain old rows. -/
theorem create_preserves_row_property (config : Config) (requestId : Nat)
    (key : String) (state : State) (property : RequestRow → Prop)
    (hOld : ∀ row, row ∈ state.rows → property row)
    (hInserted : property
      { id := requestId, requestedDays := config.requestDays, idempotencyKey := key }) :
    ∀ row, row ∈ (create config requestId key state).1.rows → property row := by
  intro row hRow
  unfold create at hRow
  by_cases hAuthorized : authorizeLeave config.actor .request config.owner = true
  · simp only [hAuthorized, Bool.not_true] at hRow
    cases hKey : findByKey key state.rows with
    | some existing =>
        by_cases hReplay : existing.id = requestId ∧
            existing.requestedDays = config.requestDays
        · simp [hKey, hReplay] at hRow
          exact hOld row hRow
        · simp [hKey, hReplay] at hRow
          exact hOld row hRow
    | none =>
        by_cases hFresh : requestId ∈ state.rows.map RequestRow.id
        · simp [hKey, hFresh] at hRow
          exact hOld row hRow
        · cases hDecision : evaluateLeaveRequest config.totalDays config.usedDays
              config.requestDays config.tenureMonths config.policy with
          | approved remaining =>
              simp [hKey, hFresh, hDecision, List.mem_append] at hRow
              rcases hRow with hOldRow | hNewRow
              · exact hOld row hOldRow
              · subst row
                exact hInserted
          | rejected reason =>
              simp [hKey, hFresh, hDecision] at hRow
              exact hOld row hRow
  · have hUnauthorized : authorizeLeave config.actor .request config.owner = false := by
      cases hAuth : authorizeLeave config.actor .request config.owner <;> simp_all
    simp [hUnauthorized] at hRow
    exact hOld row hRow

theorem unauthorized_create_preserves_rows (config : Config) (requestId : Nat)
    (key : String) (state : State)
    (hUnauthorized : authorizeLeave config.actor .request config.owner = false) :
    (create config requestId key state).1 = state ∧
      (create config requestId key state).2 = .forbidden := by
  simp [create, hUnauthorized]

/-- Every create outcome other than a fresh insertion preserves the complete
    request state. This includes forbidden, idempotent replay, payload/ID
    conflict, and business-policy rejection. -/
theorem non_created_create_preserves_state (config : Config) (requestId : Nat)
    (key : String) (state : State)
    (hNotCreated : (create config requestId key state).2 ≠ .created) :
    (create config requestId key state).1 = state := by
  by_cases hAuthorized : authorizeLeave config.actor .request config.owner
  · cases hKey : findByKey key state.rows with
    | some row =>
        by_cases hReplay : row.id == requestId && row.requestedDays == config.requestDays
        · simp [create, hAuthorized, hKey, hReplay]
        · simp [create, hAuthorized, hKey, hReplay]
    | none =>
        by_cases hFresh : requestId ∈ state.rows.map RequestRow.id
        · simp [create, hAuthorized, hKey, hFresh]
        · cases hDecision : evaluateLeaveRequest config.totalDays config.usedDays
              config.requestDays config.tenureMonths config.policy with
          | approved remaining =>
              simp [create, hAuthorized, hKey, hFresh, hDecision] at hNotCreated
          | rejected reason => simp [create, hAuthorized, hKey, hFresh, hDecision]
  · simp [create, hAuthorized]

theorem retry_does_not_add_row (config : Config) (state : State) (requestId : Nat) (key : String)
    (row : RequestRow)
    (hAuthorized : authorizeLeave config.actor .request config.owner = true)
    (hFound : findByKey key state.rows = some row)
    (hId : row.id = requestId)
    (hDays : row.requestedDays = config.requestDays) :
    (create config requestId key state).1 = state ∧
      (create config requestId key state).2 = .replayed := by
  simp [create, hAuthorized, hFound, hId, hDays]

theorem rejected_request_does_not_add_row (config : Config) (state : State)
    (requestId : Nat) (key : String)
    (hAuthorized : authorizeLeave config.actor .request config.owner = true)
    (hNoKey : findByKey key state.rows = none)
    (hFreshId : requestId ∉ state.rows.map RequestRow.id)
    (reason : String)
    (hDecision : evaluateLeaveRequest config.totalDays config.usedDays config.requestDays
      config.tenureMonths config.policy = .rejected reason) :
    (create config requestId key state).1 = state ∧
      (create config requestId key state).2 = .rejected := by
  simp [create, hAuthorized, hNoKey, hFreshId, hDecision]

theorem accepted_request_is_inserted (config : Config) (state : State)
    (requestId : Nat) (key : String)
    (hAuthorized : authorizeLeave config.actor .request config.owner = true)
    (hNoKey : findByKey key state.rows = none)
    (hFreshId : requestId ∉ state.rows.map RequestRow.id)
    (remaining : Nat)
    (hDecision : evaluateLeaveRequest config.totalDays config.usedDays config.requestDays
      config.tenureMonths config.policy = .approved remaining) :
    (create config requestId key state).1.rows =
      state.rows ++ [{ id := requestId, requestedDays := config.requestDays,
                       idempotencyKey := key }] := by
  simp [create, hAuthorized, hNoKey, hFreshId, hDecision]

theorem payload_conflict_preserves_existing_rows (config : Config) (state : State)
    (requestId : Nat) (key : String) (row : RequestRow)
    (hAuthorized : authorizeLeave config.actor .request config.owner = true)
    (hFound : findByKey key state.rows = some row)
    (hConflict : row.id ≠ requestId ∨ row.requestedDays ≠ config.requestDays) :
    (create config requestId key state).1 = state ∧
      (create config requestId key state).2 = .conflict := by
  simp [create, hAuthorized, hFound]
  rcases hConflict with hId | hDays
  · simp [hId]
  · simp [hDays]

end Rails.RequestCreation
