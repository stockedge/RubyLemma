import Rails.ApprovalWorld
import Rails.ApplicationWorld
import Rails.LeaveApproval
import Rails.RequestCreation
import LeanRuby.Effect.RailsTrace

namespace Rails.QuintCorrespondence

open Examples.Authorization
open Examples.PaidLeave
open Rails.ApprovalWorld

inductive QuintRequest where
  | first
  | second
  deriving Repr, BEq, DecidableEq

def quintRequestId : QuintRequest → Nat
  | .first => 1
  | .second => 2

def quintRequestOfId? (requestId : Nat) : Option QuintRequest :=
  if requestId == 1 then some .first
  else if requestId == 2 then some .second
  else none

theorem quint_request_id_roundtrip (request : QuintRequest) :
    quintRequestOfId? (quintRequestId request) = some request := by
  cases request <;> rfl

theorem quint_request_decoder_rejects_other_ids (requestId : Nat)
    (hDecoded : quintRequestOfId? requestId ≠ none) :
    requestId = 1 ∨ requestId = 2 := by
  by_cases hOne : requestId = 1
  · exact Or.inl hOne
  · by_cases hTwo : requestId = 2
    · exact Or.inr hTwo
    · simp [quintRequestOfId?, hOne, hTwo] at hDecoded

def finiteDepartment : DepartmentId := ⟨"eng"⟩
def finiteOwner : LeaveParty := ⟨1, .member finiteDepartment⟩
def finiteManager : LeaveParty := ⟨10, .manager finiteDepartment⟩
def finitePeer : LeaveParty := ⟨11, .member finiteDepartment⟩

def actorForId : Nat → LeaveParty
  | 1 => finiteOwner
  | 10 => finiteManager
  | _ => finitePeer

def quintApprovalAuthorized (actorId : Nat) : Bool := actorId == 10

theorem finite_actor_authorization_matches_quint (actorId : Nat)
    (hActor : actorId = 10 ∨ actorId = 11) :
    authorizeLeave (actorForId actorId) .approve finiteOwner = quintApprovalAuthorized actorId := by
  rcases hActor with h | h
  · subst actorId
    decide
  · subst actorId
    decide

def fixedPolicyApprovalConfig (actorId totalDays requestDays : Nat) : Config := {
  owner := finiteOwner
  actor := actorForId actorId
  totalDays := totalDays
  requestDays := requestDays
  tenureMonths := 12
  policy := ⟨5, 6, false⟩
}

/-- The observable scalar transition represented by the finite Quint approval
    action. `authorized` is the finite role check, and `alreadyApproved` is
    membership in the finite approved set. -/
def quintApprovalObservation (authorized alreadyApproved : Bool)
    (total used requestDays : Nat) : Nat × StatusCode :=
  if !authorized then (used, .forbidden)
  else if alreadyApproved then (used, .ok)
  else if used + requestDays ≤ total then (used + requestDays, .ok)
  else (used, .unprocessable)

/-- Complete scalar Quint approval transition over the modeled state. -/
def quintApprovalTransition (authorized alreadyApproved : Bool)
    (total requestDays requestId : Nat) (state : Rails.ApprovalWorld.State) :
    Rails.ApprovalWorld.State × Rails.ApprovalWorld.StatusCode :=
  if !authorized then (state, .forbidden)
  else if alreadyApproved then (state, .ok)
  else if state.usedDays + requestDays ≤ total then
    ({ usedDays := state.usedDays + requestDays,
       approvedRequestIds := state.approvedRequestIds ++ [requestId] }, .ok)
  else (state, .unprocessable)

def approvalStatusNumber : Rails.ApprovalWorld.StatusCode → Nat
  | .ok => 200
  | .unprocessable => 422
  | .forbidden => 403

def applicationStatusNumber : Rails.ApplicationWorld.StatusCode → Nat
  | .ok => 200
  | .created => 201
  | .unprocessable => 422
  | .forbidden => 403
  | .conflict => 409
  | .notFound => 404

def applicationObservation (result : Rails.ApplicationWorld.State ×
    Rails.ApplicationWorld.StatusCode) : Nat × Nat :=
  (result.1.usedDays, applicationStatusNumber result.2)

/-- Scalar observation of the generated Quint app action, including its
    request-row lookup and 404 branch. The finite action then delegates to the
    approval scalar guard for an existing row. -/
def quintApplicationApprovalObservation (actorId total requestId : Nat)
    (state : Rails.ApplicationWorld.State) : Nat × Nat :=
  match state.requests.find? (fun row => row.id == requestId) with
  | none => (state.usedDays, 404)
  | some row =>
      let result := quintApprovalObservation (quintApprovalAuthorized actorId)
        (requestId ∈ state.approvedRequestIds) total state.usedDays row.requestedDays
      (result.1, approvalStatusNumber result.2)

def quintApplicationApprovalStep (actorId total requestId : Nat)
    (state : Rails.ApplicationWorld.State) : Rails.ApplicationWorld.State × Nat :=
  match state.requests.find? (fun row => row.id == requestId) with
  | none => (state, 404)
  | some row =>
      let coreState : Rails.ApprovalWorld.State :=
        ⟨state.usedDays, state.approvedRequestIds⟩
      let next := quintApprovalTransition (quintApprovalAuthorized actorId)
        (requestId ∈ state.approvedRequestIds) total row.requestedDays requestId coreState
      ({ state with
        usedDays := next.1.usedDays
        approvedRequestIds := next.1.approvedRequestIds }, approvalStatusNumber next.2)

/-- Lean transcription of the generated Quint `extractedApprove` decision tree:
    peer denial precedes manager retry, balance-checked approval, and rejection;
    a missing request preserves state and returns 404. The finite caller admits
    only actor IDs 10 and 11. -/
def quintApprovalTemplateAction (actorId total requestId : Nat)
    (state : Rails.ApplicationWorld.State) : Rails.ApplicationWorld.State × Nat :=
  match state.requests.find? (fun row => row.id == requestId) with
  | none => (state, 404)
  | some row =>
      if actorId == 11 then (state, 403)
      else if actorId == 10 then
        if requestId ∈ state.approvedRequestIds then (state, 200)
        else if state.usedDays + row.requestedDays ≤ total then
          ({ state with
            usedDays := state.usedDays + row.requestedDays
            approvedRequestIds := state.approvedRequestIds ++ [requestId] }, 200)
        else (state, 422)
      else (state, 403)

def applicationStepProjection (result : Rails.ApplicationWorld.State ×
    Rails.ApplicationWorld.StatusCode) : Rails.ApplicationWorld.State × Nat :=
  (result.1, applicationStatusNumber result.2)

def quintCreateTransition (owner actor : Examples.Authorization.LeaveParty)
    (total used requestDays requestId : Nat) (key : String)
    (state : Rails.ApplicationWorld.State) : Rails.ApplicationWorld.State × Nat :=
  if !Examples.Authorization.authorizeLeave actor .request owner then (state, 403) else
  match Rails.RequestCreation.findByKey key state.requests with
  | some row =>
      if row.id == requestId && row.requestedDays == requestDays then (state, 200)
      else (state, 409)
  | none =>
      if requestId ∈ state.requests.map Rails.RequestCreation.RequestRow.id then (state, 409)
      else if used + requestDays ≤ total then
        ({ state with requests := state.requests ++
          [{ id := requestId, requestedDays := requestDays, idempotencyKey := key }] }, 201)
      else (state, 422)

/-- Lean transcription of the generated `extractedCreateRequest` dispatcher.
    Existing request IDs and balance-acceptable fresh IDs delegate to
    `createRequest`; an over-balance fresh ID delegates to `rejectCreate`.
    The admitted scenario language fixes the creating actor to the owner. -/
def quintCreateTemplateAction (total requestDays requestId : Nat) (key : String)
    (state : Rails.ApplicationWorld.State) : Rails.ApplicationWorld.State × Nat :=
  if requestId ∈ state.requests.map Rails.RequestCreation.RequestRow.id then
    quintCreateTransition finiteOwner finiteOwner total state.usedDays requestDays
      requestId key state
  else if state.usedDays + requestDays ≤ total then
    quintCreateTransition finiteOwner finiteOwner total state.usedDays requestDays
      requestId key state
  else
    (state, 422)

theorem quintCreateTemplateAction_matches_quintCreateTransition
    (total requestDays requestId : Nat) (key : String)
    (state : Rails.ApplicationWorld.State)
    (hCreateConsistent :
      match Rails.RequestCreation.findByKey key state.requests with
      | some row => row.id = requestId ∧ row.requestedDays = requestDays
      | none => requestId ∉ state.requests.map Rails.RequestCreation.RequestRow.id) :
    quintCreateTemplateAction total requestDays requestId key state =
      quintCreateTransition finiteOwner finiteOwner total state.usedDays requestDays
        requestId key state := by
  unfold quintCreateTemplateAction
  by_cases hRequest : requestId ∈
      state.requests.map Rails.RequestCreation.RequestRow.id
  · simp [hRequest]
  · by_cases hFits : state.usedDays + requestDays ≤ total
    · simp [hRequest, hFits]
    · cases hKey : Rails.RequestCreation.findByKey key state.requests with
      | none =>
          simp [hRequest, hFits, quintCreateTransition, hKey, finiteOwner,
            authorizeLeave]
      | some row =>
          have hConsistentRow : row.id = requestId ∧ row.requestedDays = requestDays := by
            simpa [hKey] using hCreateConsistent
          have hRow := hConsistentRow.1
          have hRowMem : row ∈ state.requests :=
            Rails.RequestCreation.findByKey_result_mem hKey
          have hIdMem : row.id ∈
              state.requests.map Rails.RequestCreation.RequestRow.id :=
            List.mem_map.mpr ⟨row, hRowMem, rfl⟩
          exact False.elim (hRequest (hRow ▸ hIdMem))

/-- Test-harness fixture insertion is separate from a business create request:
    fixtures represent rows that already exist before the scenario starts, so
    they are seeded even when the request would not pass the leave-balance
    policy. -/
def quintSeedRequestTransition (requestDays requestId : Nat) (key : String)
    (state : Rails.ApplicationWorld.State) : Rails.ApplicationWorld.State × Nat :=
  ({ state with requests := state.requests ++
    [{ id := requestId, requestedDays := requestDays, idempotencyKey := key }] }, 201)

theorem quintSeedRequestTransition_status (requestDays requestId : Nat) (key : String)
    (state : Rails.ApplicationWorld.State) :
    (quintSeedRequestTransition requestDays requestId key state).2 = 201 := rfl

theorem quintSeedRequestTransition_preserves_usage (requestDays requestId : Nat) (key : String)
    (state : Rails.ApplicationWorld.State) :
    (quintSeedRequestTransition requestDays requestId key state).1.usedDays = state.usedDays := rfl

def applicationCreateProjection (result : Rails.ApplicationWorld.State ×
    Rails.ApplicationWorld.StatusCode) : Rails.ApplicationWorld.State × Nat :=
  (result.1, applicationStatusNumber result.2)

/-- Publicly visible create observation (used balance and numeric HTTP status).
    This is the shape recorded by the scenario executor and generated history. -/
def applicationCreateObservation (result : Rails.ApplicationWorld.State ×
    Rails.ApplicationWorld.StatusCode) : Nat × Nat :=
  (result.1.usedDays, applicationStatusNumber result.2)

def quintCreateObservation (result : Rails.ApplicationWorld.State × Nat) : Nat × Nat :=
  (result.1.usedDays, result.2)

def leanApprovalObservation (result : State × StatusCode) : Nat × StatusCode :=
  (result.1.usedDays, result.2)

def quintApprovalEffectTrace (authorized alreadyApproved fitsBalance : Bool) :
    List Rails.LeaveApproval.Effect :=
  if !authorized then [.requestRead, .employeeRead]
  else if alreadyApproved then
    [.requestRead, .employeeRead, .beginTransaction, .employeeRead, .requestRead, .commit]
  else if fitsBalance then
    [.requestRead, .employeeRead, .beginTransaction, .employeeRead, .requestRead,
      .employeeUpdate, .requestUpdate, .auditInsert, .commit]
  else
    [.requestRead, .employeeRead, .beginTransaction, .employeeRead, .requestRead,
      .auditInsert, .commit]

def emittedQuintApprovalEffectLabels (authorized alreadyApproved fitsBalance : Bool) :
    List String :=
  if !authorized then ["request_read", "employee_read"]
  else if alreadyApproved then
    ["request_read", "employee_read", "transaction_begin", "employee_read",
      "request_read", "transaction_commit"]
  else if fitsBalance then
    ["request_read", "employee_read", "transaction_begin", "employee_read",
      "request_read", "employee_update", "request_update", "audit_insert",
      "transaction_commit"]
  else
    ["request_read", "employee_read", "transaction_begin", "employee_read",
      "request_read", "audit_insert", "transaction_commit"]

theorem quint_approval_effect_labels_match_emitter
    (authorized alreadyApproved fitsBalance : Bool) :
    (quintApprovalEffectTrace authorized alreadyApproved fitsBalance).map
        Rails.LeaveApproval.effectLabel =
      emittedQuintApprovalEffectLabels authorized alreadyApproved fitsBalance := by
  cases authorized <;> cases alreadyApproved <;> cases fitsBalance <;> rfl

def fixedApprovalEffectConfig (actorId totalDays requestDays : Nat) :
    Rails.LeaveApproval.Config := {
  owner := finiteOwner
  actor := actorForId actorId
  requestDays := requestDays
  totalDays := totalDays
  tenureMonths := 12
  policy := ⟨5, 6, false⟩
}

def fixedApprovalEffectState (used : Nat) (alreadyApproved : Bool) :
    Rails.LeaveApproval.State := {
  used := used
  status := if alreadyApproved then .approved 10 0 used else .pending
  approvedEventCount := if alreadyApproved then 1 else 0
}

def fixedPolicyCreationConfig (totalDays usedDays requestDays : Nat) :
    Rails.RequestCreation.Config := {
  owner := finiteOwner
  actor := finiteOwner
  totalDays := totalDays
  usedDays := usedDays
  requestDays := requestDays
  tenureMonths := 12
  policy := ⟨5, 6, false⟩
}

def quintCreationResult (total used requestDays : Nat) : Rails.RequestCreation.Result :=
  if used + requestDays ≤ total then .created else .rejected

def quintCreationEffectTrace (authorized hasKey replay policyAccepts : Bool) :
    List Rails.LeaveApproval.Effect :=
  if !authorized then [.employeeRead]
  else if hasKey && replay then
    [.employeeRead, .beginTransaction, .employeeRead, .requestRead, .commit]
  else if hasKey && policyAccepts then
    [.employeeRead, .beginTransaction, .employeeRead, .requestRead,
      .requestInsert, .auditInsert, .commit]
  else if hasKey then
    [.employeeRead, .beginTransaction, .employeeRead, .requestRead, .commit]
  else if policyAccepts then
    [.employeeRead, .beginTransaction, .employeeRead, .requestInsert, .auditInsert, .commit]
  else
    [.employeeRead, .beginTransaction, .employeeRead, .commit]

def emittedQuintCreationEffectLabels (authorized hasKey replay policyAccepts : Bool) :
    List String :=
  if !authorized then ["employee_read"]
  else if hasKey && replay then
    ["employee_read", "transaction_begin", "employee_read", "request_read", "transaction_commit"]
  else if hasKey && policyAccepts then
    ["employee_read", "transaction_begin", "employee_read", "request_read",
      "request_insert", "audit_insert", "transaction_commit"]
  else if hasKey then
    ["employee_read", "transaction_begin", "employee_read", "request_read", "transaction_commit"]
  else if policyAccepts then
    ["employee_read", "transaction_begin", "employee_read", "request_insert",
      "audit_insert", "transaction_commit"]
  else
    ["employee_read", "transaction_begin", "employee_read", "transaction_commit"]

def emittedApprovalTransactionCommands (authorized alreadyApproved fitsBalance : Bool) :
    List (LeanRuby.Effect.TransactionCommand Nat) :=
  if !authorized then [.read, .read]
  else if alreadyApproved then [.read, .read, .begin, .read, .read, .commit]
  else if fitsBalance then
    [.read, .read, .begin, .read, .read, .write 1, .write 2, .write 3, .commit]
  else [.read, .read, .begin, .read, .read, .write 3, .commit]

def emittedCreationTransactionCommands (authorized hasKey replay policyAccepts : Bool) :
    List (LeanRuby.Effect.TransactionCommand Nat) :=
  if !authorized then [.read]
  else if hasKey && replay then [.read, .begin, .read, .read, .commit]
  else if hasKey && policyAccepts then
    [.read, .begin, .read, .read, .write 4, .write 3, .commit]
  else if hasKey then [.read, .begin, .read, .read, .commit]
  else if policyAccepts then [.read, .begin, .read, .write 4, .write 3, .commit]
  else [.read, .begin, .read, .commit]

def emittedApprovalFinalStore (authorized alreadyApproved : Bool) : Nat :=
  if authorized && !alreadyApproved then 3 else 0

def emittedCreationFinalStore (authorized hasKey replay policyAccepts : Bool) : Nat :=
  if authorized && !(hasKey && replay) && policyAccepts then 3 else 0

theorem emittedQuintApproval_labels_transaction_refinement
    (authorized alreadyApproved fitsBalance : Bool) :
    LeanRuby.Effect.decodeRailsEffectTrace
        (emittedQuintApprovalEffectLabels authorized alreadyApproved fitsBalance) =
      .ok (emittedApprovalTransactionCommands authorized alreadyApproved fitsBalance) ∧
    LeanRuby.Effect.transactionSafe false
        ((emittedApprovalTransactionCommands authorized alreadyApproved fitsBalance).map
          LeanRuby.Effect.TransactionCommand.event) = true ∧
    LeanRuby.Effect.runTransactionCommands (.outside (0 : Nat))
        (emittedApprovalTransactionCommands authorized alreadyApproved fitsBalance) =
      some (.outside (emittedApprovalFinalStore authorized alreadyApproved)) := by
  cases authorized <;> cases alreadyApproved <;> cases fitsBalance <;>
    simp [emittedQuintApprovalEffectLabels, emittedApprovalTransactionCommands,
      emittedApprovalFinalStore, LeanRuby.Effect.decodeRailsEffectTrace,
      LeanRuby.Effect.decodeRailsEffectLabel, LeanRuby.Effect.transactionSafe,
      LeanRuby.Effect.TransactionCommand.event, LeanRuby.Effect.runTransactionCommands,
      LeanRuby.Effect.transactionStep]

theorem emittedQuintCreation_labels_transaction_refinement
    (authorized hasKey replay policyAccepts : Bool) :
    LeanRuby.Effect.decodeRailsEffectTrace
        (emittedQuintCreationEffectLabels authorized hasKey replay policyAccepts) =
      .ok (emittedCreationTransactionCommands authorized hasKey replay policyAccepts) ∧
    LeanRuby.Effect.transactionSafe false
        ((emittedCreationTransactionCommands authorized hasKey replay policyAccepts).map
          LeanRuby.Effect.TransactionCommand.event) = true ∧
    LeanRuby.Effect.runTransactionCommands (.outside (0 : Nat))
        (emittedCreationTransactionCommands authorized hasKey replay policyAccepts) =
      some (.outside (emittedCreationFinalStore authorized hasKey replay policyAccepts)) := by
  cases authorized <;> cases hasKey <;> cases replay <;> cases policyAccepts <;>
    simp [emittedQuintCreationEffectLabels, emittedCreationTransactionCommands,
      emittedCreationFinalStore, LeanRuby.Effect.decodeRailsEffectTrace,
      LeanRuby.Effect.decodeRailsEffectLabel, LeanRuby.Effect.transactionSafe,
      LeanRuby.Effect.TransactionCommand.event, LeanRuby.Effect.runTransactionCommands,
      LeanRuby.Effect.transactionStep]

theorem quint_creation_effect_labels_match_emitter
    (authorized hasKey replay policyAccepts : Bool) :
    (quintCreationEffectTrace authorized hasKey replay policyAccepts).map
        Rails.LeaveApproval.effectLabel =
      emittedQuintCreationEffectLabels authorized hasKey replay policyAccepts := by
  cases authorized <;> cases hasKey <;> cases replay <;> cases policyAccepts <;> rfl

theorem quint_creation_effects_match_contract (authorized hasKey replay policyAccepts : Bool) :
    quintCreationEffectTrace authorized hasKey replay policyAccepts =
      Rails.LeaveApproval.creationEffects authorized hasKey replay policyAccepts := by
  cases authorized <;> cases hasKey <;> cases replay <;> cases policyAccepts <;>
    rfl

/-- For every reachable balanced state, a positive request under the adapter's
    fixed policy has the same status and used-day observation as the Quint
    scalar approval guard. Request-row existence is a separate precondition in
    the emitted Quint action and the Rails application wrapper. -/
theorem fixed_policy_approval_observation_matches_quint
    (actorId total requestDays requestId : Nat) (state : State)
    (hActor : actorId = 10 ∨ actorId = 11)
    (hWithin : state.usedDays ≤ total)
    (hRequested : 0 < requestDays) :
    leanApprovalObservation
        (approve (fixedPolicyApprovalConfig actorId total requestDays) requestId state) =
      quintApprovalObservation (quintApprovalAuthorized actorId)
        (requestId ∈ state.approvedRequestIds) total state.usedDays requestDays := by
  have hAuthorization := finite_actor_authorization_matches_quint actorId hActor
  have hPolicy := fixed_policy_decision_matches_balance_guard total state.usedDays requestDays
    hWithin hRequested
  unfold leanApprovalObservation quintApprovalObservation
  simp only [fixedPolicyApprovalConfig]
  unfold Rails.ApprovalWorld.approve
  rw [hAuthorization]
  by_cases hAuthorized : quintApprovalAuthorized actorId
  · simp [hAuthorized]
    by_cases hApproved : requestId ∈ state.approvedRequestIds
    · simp [hApproved]
    · simp [hApproved]
      by_cases hFits : state.usedDays + requestDays ≤ total
      · have hDecision : evaluateLeaveRequest total state.usedDays requestDays 12
            ⟨5, 6, false⟩ = .approved (total - (state.usedDays + requestDays)) := by
          rw [hPolicy]
          simp [hFits]
        rw [hDecision]
        simp [hFits]
      · have hDecision : evaluateLeaveRequest total state.usedDays requestDays 12
            ⟨5, 6, false⟩ = .rejected "insufficient_balance" := by
          rw [hPolicy]
          simp [hFits]
        rw [hDecision]
        simp [hFits]
  · simp [hAuthorized]

/-- Step correspondence for the entire abstract approval state, not only its
    status and balance observation. -/
theorem fixed_policy_approval_transition_matches_quint
    (actorId total requestDays requestId : Nat) (state : Rails.ApprovalWorld.State)
    (hActor : actorId = 10 ∨ actorId = 11)
    (hWithin : state.usedDays ≤ total)
    (hRequested : 0 < requestDays) :
    Rails.ApprovalWorld.approve
        (fixedPolicyApprovalConfig actorId total requestDays) requestId state =
      quintApprovalTransition (quintApprovalAuthorized actorId)
        (requestId ∈ state.approvedRequestIds) total requestDays requestId state := by
  have hAuthorization := finite_actor_authorization_matches_quint actorId hActor
  have hPolicy := fixed_policy_decision_matches_balance_guard total state.usedDays requestDays
    hWithin hRequested
  unfold quintApprovalTransition
  simp only [fixedPolicyApprovalConfig]
  unfold Rails.ApprovalWorld.approve
  rw [hAuthorization]
  by_cases hAuthorized : quintApprovalAuthorized actorId
  · simp [hAuthorized]
    by_cases hApproved : requestId ∈ state.approvedRequestIds
    · simp [hApproved]
    · simp [hApproved]
      by_cases hFits : state.usedDays + requestDays ≤ total
      · have hDecision : evaluateLeaveRequest total state.usedDays requestDays 12
            ⟨5, 6, false⟩ = .approved (total - (state.usedDays + requestDays)) := by
          rw [hPolicy]
          simp [hFits]
        rw [hDecision]
        simp [hFits]
      · have hDecision : evaluateLeaveRequest total state.usedDays requestDays 12
            ⟨5, 6, false⟩ = .rejected "insufficient_balance" := by
          rw [hPolicy]
          simp [hFits]
        rw [hDecision]
        simp [hFits]
  · simp [hAuthorized]

/-- Full finite application-level approval observation correspondence. This
    includes the row lookup that is outside the core scalar approval theorem:
    missing rows are 404 with unchanged usage, while existing rows use their
    stored request size and agree on status and usage. -/
theorem fixed_policy_application_approval_matches_quint
    (actorId total requestId : Nat) (state : Rails.ApplicationWorld.State)
    (hActor : actorId = 10 ∨ actorId = 11)
    (hWithin : state.usedDays ≤ total)
    (hPositive : ∀ row ∈ state.requests, 0 < row.requestedDays) :
    applicationObservation
        (Rails.ApplicationWorld.approve
          { owner := finiteOwner, actor := actorForId actorId, totalDays := total,
            requestDays := 1, tenureMonths := 12, policy := ⟨5, 6, false⟩ }
          requestId state) =
      quintApplicationApprovalObservation actorId total requestId state := by
  cases hRow : state.requests.find? (fun row => row.id == requestId) with
  | none => simp [applicationObservation, Rails.ApplicationWorld.approve,
      quintApplicationApprovalObservation, hRow, applicationStatusNumber]
  | some row =>
      have hRowPositive : 0 < row.requestedDays := by
        have hMem : row ∈ state.requests := List.mem_of_find?_eq_some hRow
        exact hPositive row hMem
      let coreState : Rails.ApprovalWorld.State :=
        ⟨state.usedDays, state.approvedRequestIds⟩
      let appConfig : Rails.ApprovalWorld.Config := {
        owner := finiteOwner
        actor := actorForId actorId
        totalDays := total
        requestDays := 1
        tenureMonths := 12
        policy := ⟨5, 6, false⟩
      }
      let coreConfig : Rails.ApprovalWorld.Config := {
        owner := finiteOwner
        actor := actorForId actorId
        totalDays := total
        requestDays := row.requestedDays
        tenureMonths := 12
        policy := ⟨5, 6, false⟩
      }
      have hCore := fixed_policy_approval_observation_matches_quint actorId total
        row.requestedDays requestId coreState hActor hWithin hRowPositive
      have hCoreEqual : leanApprovalObservation
          (Rails.ApprovalWorld.approve coreConfig requestId coreState) =
        quintApprovalObservation (quintApprovalAuthorized actorId)
          (requestId ∈ state.approvedRequestIds) total state.usedDays row.requestedDays := by
        simpa [leanApprovalObservation, coreConfig, coreState,
          fixedPolicyApprovalConfig] using hCore
      have hMapped := congrArg
        (fun observation : Nat × Rails.ApprovalWorld.StatusCode =>
          (observation.1, approvalStatusNumber observation.2)) hCoreEqual
      have hAppProjection : applicationObservation
          (Rails.ApplicationWorld.approve appConfig requestId state) =
          ((Rails.ApprovalWorld.approve coreConfig requestId coreState).1.usedDays,
            approvalStatusNumber (Rails.ApprovalWorld.approve coreConfig requestId coreState).2) := by
        cases hStatus : (Rails.ApprovalWorld.approve coreConfig requestId coreState).2 <;>
          simp [Rails.ApplicationWorld.approve, applicationObservation, hRow,
            appConfig, coreConfig, coreState, hStatus, applicationStatusNumber,
            approvalStatusNumber]
      rw [hAppProjection]
      simpa [quintApplicationApprovalObservation, hRow, approvalStatusNumber,
        leanApprovalObservation] using hMapped

/-- Full finite app-state step correspondence for Quint approval, including
    request-row lookup, unchanged state on 404, and all projected application
    state fields on every existing-row branch. -/
theorem fixed_policy_application_approval_transition_matches_quint
    (actorId total requestId : Nat) (state : Rails.ApplicationWorld.State)
    (hActor : actorId = 10 ∨ actorId = 11)
    (hWithin : state.usedDays ≤ total)
    (hPositive : ∀ row ∈ state.requests, 0 < row.requestedDays) :
    applicationStepProjection
        (Rails.ApplicationWorld.approve
          { owner := finiteOwner, actor := actorForId actorId, totalDays := total,
            requestDays := 1, tenureMonths := 12, policy := ⟨5, 6, false⟩ }
          requestId state) = quintApplicationApprovalStep actorId total requestId state := by
  cases hRow : state.requests.find? (fun row => row.id == requestId) with
  | none => simp [applicationStepProjection, quintApplicationApprovalStep,
      Rails.ApplicationWorld.approve, hRow, applicationStatusNumber]
  | some row =>
      have hRowPositive : 0 < row.requestedDays := by
        have hMem : row ∈ state.requests := List.mem_of_find?_eq_some hRow
        exact hPositive row hMem
      let coreState : Rails.ApprovalWorld.State :=
        ⟨state.usedDays, state.approvedRequestIds⟩
      let appConfig : Rails.ApprovalWorld.Config := {
        owner := finiteOwner
        actor := actorForId actorId
        totalDays := total
        requestDays := 1
        tenureMonths := 12
        policy := ⟨5, 6, false⟩
      }
      let coreConfig : Rails.ApprovalWorld.Config := {
        owner := finiteOwner
        actor := actorForId actorId
        totalDays := total
        requestDays := row.requestedDays
        tenureMonths := 12
        policy := ⟨5, 6, false⟩
      }
      have hCore := fixed_policy_approval_transition_matches_quint actorId total
        row.requestedDays requestId coreState hActor hWithin hRowPositive
      have hCoreStep : Rails.ApprovalWorld.approve coreConfig requestId coreState =
          quintApprovalTransition (quintApprovalAuthorized actorId)
            (requestId ∈ state.approvedRequestIds) total row.requestedDays requestId coreState := by
        simpa [coreConfig, fixedPolicyApprovalConfig, coreState] using hCore
      have hAppProjection : applicationStepProjection
          (Rails.ApplicationWorld.approve appConfig requestId state) =
          ({ state with
              usedDays := (Rails.ApprovalWorld.approve coreConfig requestId coreState).1.usedDays
              approvedRequestIds :=
                (Rails.ApprovalWorld.approve coreConfig requestId coreState).1.approvedRequestIds },
            approvalStatusNumber (Rails.ApprovalWorld.approve coreConfig requestId coreState).2) := by
        cases hStatus : (Rails.ApprovalWorld.approve coreConfig requestId coreState).2 <;>
          simp [applicationStepProjection, Rails.ApplicationWorld.approve, hRow,
            appConfig, coreConfig, coreState, hStatus, applicationStatusNumber,
            approvalStatusNumber]
      rw [hAppProjection]
      rw [hCoreStep]
      simp [quintApplicationApprovalStep, hRow, coreState]

/-- The Lean transcription of the generated action branch tree has the same
    complete app-state/status transition as the Quint semantic function. -/
theorem quintApprovalTemplateAction_matches_quintApplicationApprovalStep
    (actorId total requestId : Nat) (state : Rails.ApplicationWorld.State)
    (hActor : actorId = 10 ∨ actorId = 11) :
    quintApprovalTemplateAction actorId total requestId state =
      quintApplicationApprovalStep actorId total requestId state := by
  rcases hActor with hManager | hPeer
  · subst actorId
    cases hRow : state.requests.find? (fun row => row.id == requestId) with
    | none => simp [quintApprovalTemplateAction, quintApplicationApprovalStep, hRow]
    | some row =>
        by_cases hApproved : requestId ∈ state.approvedRequestIds
        · simp [quintApprovalTemplateAction, quintApplicationApprovalStep, hRow,
            hApproved, quintApprovalTransition, quintApprovalAuthorized,
            approvalStatusNumber]
        · by_cases hFits : state.usedDays + row.requestedDays ≤ total
          · simp [quintApprovalTemplateAction, quintApplicationApprovalStep, hRow,
              hApproved, hFits, quintApprovalTransition, quintApprovalAuthorized,
              approvalStatusNumber]
          · simp [quintApprovalTemplateAction, quintApplicationApprovalStep, hRow,
              hApproved, hFits, quintApprovalTransition, quintApprovalAuthorized,
              approvalStatusNumber]
  · subst actorId
    cases hRow : state.requests.find? (fun row => row.id == requestId) with
    | none => simp [quintApprovalTemplateAction, quintApplicationApprovalStep, hRow]
    | some row =>
        simp [quintApprovalTemplateAction, quintApplicationApprovalStep, hRow,
          quintApprovalTransition, quintApprovalAuthorized, approvalStatusNumber]

theorem fixed_policy_application_approval_matches_template_action
    (actorId total requestId : Nat) (state : Rails.ApplicationWorld.State)
    (hActor : actorId = 10 ∨ actorId = 11)
    (hWithin : state.usedDays ≤ total)
    (hPositive : ∀ row ∈ state.requests, 0 < row.requestedDays) :
    applicationStepProjection
        (Rails.ApplicationWorld.approve
          { owner := finiteOwner, actor := actorForId actorId, totalDays := total,
            requestDays := 1, tenureMonths := 12, policy := ⟨5, 6, false⟩ }
          requestId state) =
      quintApprovalTemplateAction actorId total requestId state := by
  calc
    _ = quintApplicationApprovalStep actorId total requestId state :=
      fixed_policy_application_approval_transition_matches_quint
        actorId total requestId state hActor hWithin hPositive
    _ = quintApprovalTemplateAction actorId total requestId state :=
      (quintApprovalTemplateAction_matches_quintApplicationApprovalStep
        actorId total requestId state hActor).symm

/-- Create-step correspondence on the admitted create domain. A key replay
    must name the same request payload, and a fresh key must use an unused ID;
    `validScenario` checks the global ID/key mapping, while preservation of this
    per-step precondition along every execution prefix is a separate invariant.
    Under them, the Rails/Lean app state and the finite Quint create transition
    agree on rows, usage, approved identities, and HTTP status. -/
theorem fixed_policy_application_create_matches_quint
    (owner actor : Examples.Authorization.LeaveParty)
    (total used requestDays requestId : Nat) (key : String)
    (state : Rails.ApplicationWorld.State)
    (hWithin : state.usedDays ≤ total)
    (hPositive : 0 < requestDays)
    (hPolicyUsed : used = state.usedDays)
    (hAuthorized : authorizeLeave actor .request owner = true)
    (hCreateConsistent :
      match Rails.RequestCreation.findByKey key state.requests with
      | some row => row.id = requestId ∧ row.requestedDays = requestDays
      | none => requestId ∉ state.requests.map Rails.RequestCreation.RequestRow.id) :
    applicationCreateProjection
        (Rails.ApplicationWorld.create
          { owner := owner, actor := actor, totalDays := total, usedDays := used,
            requestDays := requestDays, tenureMonths := 12, policy := ⟨5, 6, false⟩ }
          requestId key state) =
      quintCreateTransition owner actor total used requestDays requestId key state := by
  cases hKey : Rails.RequestCreation.findByKey key state.requests with
  | some row =>
      simp only [hKey] at hCreateConsistent
      rcases hCreateConsistent with ⟨hId, hDays⟩
      simp [applicationCreateProjection, Rails.ApplicationWorld.create,
        Rails.ApplicationWorld.createConfig, Rails.RequestCreation.create,
        hKey, hId, hDays, hAuthorized,
        applicationStatusNumber, quintCreateTransition]
  | none =>
      simp only [hKey] at hCreateConsistent
      have hFresh : requestId ∉ state.requests.map Rails.RequestCreation.RequestRow.id :=
        hCreateConsistent
      have hWithinUsed : used ≤ total := by simpa [hPolicyUsed] using hWithin
      have hPolicy := fixed_policy_decision_matches_balance_guard total used
        requestDays hWithinUsed hPositive
      have hUsedEq : used = state.usedDays := hPolicyUsed
      rw [hUsedEq] at hPolicy
      by_cases hFits : state.usedDays + requestDays ≤ total
      · simp [applicationCreateProjection, Rails.ApplicationWorld.create,
          Rails.ApplicationWorld.createConfig, Rails.RequestCreation.create,
          hKey, hFresh, hAuthorized, hPolicy, hFits, applicationStatusNumber,
          quintCreateTransition, hPolicyUsed]
      · simp [applicationCreateProjection, Rails.ApplicationWorld.create,
          Rails.ApplicationWorld.createConfig, Rails.RequestCreation.create,
          hKey, hFresh, hAuthorized, hPolicy, hFits, applicationStatusNumber,
          quintCreateTransition, hPolicyUsed]

/-- The full finite Rails create step also agrees with the generated wrapper's
    branch order, provided the scenario's global key/ID invariant holds. -/
theorem fixed_policy_application_create_matches_template_action
    (total used requestDays requestId : Nat) (key : String)
    (state : Rails.ApplicationWorld.State)
    (hWithin : state.usedDays ≤ total)
    (hPositive : 0 < requestDays)
    (hPolicyUsed : used = state.usedDays)
    (hCreateConsistent :
      match Rails.RequestCreation.findByKey key state.requests with
      | some row => row.id = requestId ∧ row.requestedDays = requestDays
      | none => requestId ∉ state.requests.map Rails.RequestCreation.RequestRow.id) :
    applicationCreateProjection
        (Rails.ApplicationWorld.create
          { owner := finiteOwner, actor := finiteOwner, totalDays := total, usedDays := used,
            requestDays := requestDays, tenureMonths := 12, policy := ⟨5, 6, false⟩ }
          requestId key state) =
      quintCreateTemplateAction total requestDays requestId key state := by
  subst used
  calc
    _ = quintCreateTransition finiteOwner finiteOwner total state.usedDays requestDays
        requestId key state :=
      fixed_policy_application_create_matches_quint finiteOwner finiteOwner total
        state.usedDays requestDays requestId key state hWithin hPositive rfl (by decide)
        hCreateConsistent
    _ = quintCreateTemplateAction total requestDays requestId key state :=
      (quintCreateTemplateAction_matches_quintCreateTransition total requestDays
        requestId key state hCreateConsistent).symm

/-- Joint full business-state and ordered-effect correspondence for the
    generated create dispatcher. Checked key/ID consistency makes an existing
    key a same-payload replay and a missing key a fresh unused ID; under those
    conditions the dispatcher, Rails application transition, and effect-label
    contract choose the same branch. -/
theorem fixed_policy_application_create_contract_matches_template_action
    (total used requestDays requestId : Nat) (key : String)
    (state : Rails.ApplicationWorld.State)
    (hWithin : state.usedDays ≤ total)
    (hPositive : 0 < requestDays)
    (hPolicyUsed : used = state.usedDays)
    (hCreateConsistent :
      match Rails.RequestCreation.findByKey key state.requests with
      | some row => row.id = requestId ∧ row.requestedDays = requestDays
      | none => requestId ∉ state.requests.map Rails.RequestCreation.RequestRow.id) :
    let hasKey := true
    let replay := match Rails.RequestCreation.findByKey key state.requests with
      | some row => decide (row.id == requestId && row.requestedDays == requestDays)
      | none => false
    let fits := decide (state.usedDays + requestDays ≤ total)
    (applicationCreateProjection
        (Rails.ApplicationWorld.create
          { owner := finiteOwner, actor := finiteOwner, totalDays := total,
            usedDays := used, requestDays := requestDays, tenureMonths := 12,
            policy := ⟨5, 6, false⟩ }
          requestId key state),
      (Rails.LeaveApproval.creationEffects true hasKey replay fits).map
        Rails.LeaveApproval.effectLabel) =
    (quintCreateTemplateAction total requestDays requestId key state,
      emittedQuintCreationEffectLabels true hasKey replay fits) := by
  dsimp only
  let hasKey := true
  let replay := match Rails.RequestCreation.findByKey key state.requests with
    | some row => decide (row.id == requestId && row.requestedDays == requestDays)
    | none => false
  let fits := decide (state.usedDays + requestDays ≤ total)
  have hState := fixed_policy_application_create_matches_template_action total used
    requestDays requestId key state hWithin hPositive hPolicyUsed hCreateConsistent
  have hEffects := quint_creation_effects_match_contract true hasKey replay fits
  have hEffectLabels :
      (Rails.LeaveApproval.creationEffects true hasKey replay fits).map
        Rails.LeaveApproval.effectLabel =
      emittedQuintCreationEffectLabels true hasKey replay fits := by
    calc
      _ = (quintCreationEffectTrace true hasKey replay fits).map
            Rails.LeaveApproval.effectLabel := congrArg
              (List.map Rails.LeaveApproval.effectLabel) hEffects.symm
      _ = _ := quint_creation_effect_labels_match_emitter _ _ _ _
  exact Prod.ext hState hEffectLabels

/-- Compose the admitted Rails create transition and its effect labels with the
    decoder-to-transaction refinement. A replay, insert, or policy rejection
    thus has both the same business result as Quint and a safe closed effect
    transaction. -/
theorem fixed_policy_application_create_transaction_refinement
    (total used requestDays requestId : Nat) (key : String)
    (state : Rails.ApplicationWorld.State)
    (hWithin : state.usedDays ≤ total)
    (hPositive : 0 < requestDays)
    (hPolicyUsed : used = state.usedDays)
    (hCreateConsistent :
      match Rails.RequestCreation.findByKey key state.requests with
      | some row => row.id = requestId ∧ row.requestedDays = requestDays
      | none => requestId ∉ state.requests.map Rails.RequestCreation.RequestRow.id) :
    let hasKey := true
    let replay := match Rails.RequestCreation.findByKey key state.requests with
      | some row => decide (row.id == requestId && row.requestedDays == requestDays)
      | none => false
    let fits := decide (state.usedDays + requestDays ≤ total)
    (applicationCreateProjection
        (Rails.ApplicationWorld.create
          { owner := finiteOwner, actor := finiteOwner, totalDays := total,
            usedDays := used, requestDays := requestDays, tenureMonths := 12,
            policy := ⟨5, 6, false⟩ }
          requestId key state),
      (Rails.LeaveApproval.creationEffects true hasKey replay fits).map
        Rails.LeaveApproval.effectLabel) =
      (quintCreateTemplateAction total requestDays requestId key state,
        emittedQuintCreationEffectLabels true hasKey replay fits) ∧
    LeanRuby.Effect.decodeRailsEffectTrace
        (emittedQuintCreationEffectLabels true hasKey replay fits) =
      .ok (emittedCreationTransactionCommands true hasKey replay fits) ∧
    LeanRuby.Effect.transactionSafe false
        ((emittedCreationTransactionCommands true hasKey replay fits).map
          LeanRuby.Effect.TransactionCommand.event) = true ∧
    LeanRuby.Effect.runTransactionCommands (.outside (0 : Nat))
        (emittedCreationTransactionCommands true hasKey replay fits) =
      some (.outside (emittedCreationFinalStore true hasKey replay fits)) := by
  dsimp only
  let hasKey := true
  let replay := match Rails.RequestCreation.findByKey key state.requests with
    | some row => decide (row.id == requestId && row.requestedDays == requestDays)
    | none => false
  let fits := decide (state.usedDays + requestDays ≤ total)
  have hApplication := fixed_policy_application_create_contract_matches_template_action
    total used requestDays requestId key state hWithin hPositive hPolicyUsed hCreateConsistent
  have hTransaction := emittedQuintCreation_labels_transaction_refinement
    true hasKey replay fits
  exact ⟨hApplication, hTransaction.1, hTransaction.2.1, hTransaction.2.2⟩

/-- For an authorized create in the admitted scenario subset, the externally
    recorded create status/balance pair is preserved by the finite Quint create
    transition, including replay, conflict, successful insert, and balance
    rejection branches. Unauthorized creates are rejected by scenario
    validation and covered separately by the authorization/effect lemmas. -/
theorem fixed_policy_application_create_observation_matches_quint
    (owner actor : Examples.Authorization.LeaveParty)
    (total used requestDays requestId : Nat) (key : String)
    (state : Rails.ApplicationWorld.State)
    (hWithin : state.usedDays ≤ total)
    (hPositive : 0 < requestDays)
    (hPolicyUsed : used = state.usedDays)
    (hAuthorized : authorizeLeave actor .request owner = true)
    (hCreateConsistent :
      match Rails.RequestCreation.findByKey key state.requests with
      | some row => row.id = requestId ∧ row.requestedDays = requestDays
      | none => requestId ∉ state.requests.map Rails.RequestCreation.RequestRow.id) :
    applicationCreateObservation
        (Rails.ApplicationWorld.create
          { owner := owner, actor := actor, totalDays := total, usedDays := used,
            requestDays := requestDays, tenureMonths := 12, policy := ⟨5, 6, false⟩ }
          requestId key state) =
      quintCreateObservation
        (quintCreateTransition owner actor total used requestDays requestId key state) := by
  have hStep := fixed_policy_application_create_matches_quint owner actor total used
    requestDays requestId key state hWithin hPositive hPolicyUsed hAuthorized hCreateConsistent
  have hObserved := congrArg
    (fun result : Rails.ApplicationWorld.State × Nat =>
      (result.1.usedDays, result.2)) hStep
  simpa [applicationCreateObservation, quintCreateObservation,
    applicationCreateProjection] using hObserved

/-- The ordered effect sequence selected by the generated Quint approval
    branches is exactly the adapter's Lean effect contract for all finite roles
    and all balanced positive requests. -/
theorem fixed_policy_approval_effects_match_quint
    (actorId total used requestDays : Nat) (alreadyApproved : Bool)
    (hActor : actorId = 10 ∨ actorId = 11)
    (hWithin : used ≤ total)
    (hRequested : 0 < requestDays) :
    quintApprovalEffectTrace (quintApprovalAuthorized actorId) alreadyApproved
        (decide (used + requestDays ≤ total)) =
      Rails.LeaveApproval.approvalEffects
        (fixedApprovalEffectConfig actorId total requestDays)
        (fixedApprovalEffectState used alreadyApproved) := by
  have hAuthorization := finite_actor_authorization_matches_quint actorId hActor
  have hPolicy := fixed_policy_decision_matches_balance_guard total used requestDays
    hWithin hRequested
  by_cases hAuthorized : quintApprovalAuthorized actorId
  · have hLeanAuthorized : authorizeLeave (actorForId actorId) .approve finiteOwner = true := by
      simpa [hAuthorization] using hAuthorized
    by_cases hAlreadyApproved : alreadyApproved
    · simp [quintApprovalEffectTrace, hAuthorized, hAlreadyApproved,
        Rails.LeaveApproval.approvalEffects, fixedApprovalEffectConfig,
        fixedApprovalEffectState, hLeanAuthorized]
    · by_cases hFits : used + requestDays ≤ total
      · simp [quintApprovalEffectTrace, hAuthorized, hAlreadyApproved, hFits,
          Rails.LeaveApproval.approvalEffects, fixedApprovalEffectConfig,
          fixedApprovalEffectState, hLeanAuthorized, hPolicy]
      · simp [quintApprovalEffectTrace, hAuthorized, hAlreadyApproved, hFits,
          Rails.LeaveApproval.approvalEffects, fixedApprovalEffectConfig,
          fixedApprovalEffectState, hLeanAuthorized, hPolicy]
  · have hLeanUnauthorized : authorizeLeave (actorForId actorId) .approve finiteOwner = false := by
      simpa [hAuthorization] using hAuthorized
    simp [quintApprovalEffectTrace, hAuthorized,
      Rails.LeaveApproval.approvalEffects, fixedApprovalEffectConfig,
      hLeanUnauthorized]

/-- Joint state/effect correspondence for the generated approval action's
    business projection. The emitted Quint trace labels are paired with the
    same Rails effect contract whose ordering and transaction safety are
    proved above. The row-presence premise is required because Quint disables
    the action when the request is absent; missing-row 404 is handled by the
    surrounding Rails controller, outside this action. -/
theorem fixed_policy_application_approval_contract_matches_template_action
    (actorId total requestId : Nat) (row : Rails.RequestCreation.RequestRow)
    (state : Rails.ApplicationWorld.State)
    (hActor : actorId = 10 ∨ actorId = 11)
    (hWithin : state.usedDays ≤ total)
    (hPositive : ∀ row ∈ state.requests, 0 < row.requestedDays)
    (hRow : state.requests.find? (fun candidate => candidate.id == requestId) = some row) :
    (applicationStepProjection
        (Rails.ApplicationWorld.approve
          { owner := finiteOwner, actor := actorForId actorId, totalDays := total,
            requestDays := 1, tenureMonths := 12, policy := ⟨5, 6, false⟩ }
          requestId state),
      (Rails.LeaveApproval.approvalEffects
        (fixedApprovalEffectConfig actorId total row.requestedDays)
        (fixedApprovalEffectState state.usedDays
          (decide (requestId ∈ state.approvedRequestIds)))).map
            Rails.LeaveApproval.effectLabel) =
    (quintApprovalTemplateAction actorId total requestId state,
      emittedQuintApprovalEffectLabels (quintApprovalAuthorized actorId)
        (decide (requestId ∈ state.approvedRequestIds))
        (decide (state.usedDays + row.requestedDays ≤ total))) := by
  have hRowPositive : 0 < row.requestedDays := by
    have hMem : row ∈ state.requests := List.mem_of_find?_eq_some hRow
    exact hPositive row hMem
  have hState := fixed_policy_application_approval_matches_template_action
    actorId total requestId state hActor hWithin hPositive
  have hEffects := fixed_policy_approval_effects_match_quint actorId total
    state.usedDays row.requestedDays (decide (requestId ∈ state.approvedRequestIds))
    hActor hWithin hRowPositive
  have hEffectLabels :
      (Rails.LeaveApproval.approvalEffects
        (fixedApprovalEffectConfig actorId total row.requestedDays)
        (fixedApprovalEffectState state.usedDays
          (decide (requestId ∈ state.approvedRequestIds)))).map
            Rails.LeaveApproval.effectLabel =
        emittedQuintApprovalEffectLabels (quintApprovalAuthorized actorId)
          (decide (requestId ∈ state.approvedRequestIds))
          (decide (state.usedDays + row.requestedDays ≤ total)) := by
    calc
      _ = (quintApprovalEffectTrace (quintApprovalAuthorized actorId)
            (decide (requestId ∈ state.approvedRequestIds))
            (decide (state.usedDays + row.requestedDays ≤ total))).map
              Rails.LeaveApproval.effectLabel := congrArg
                (List.map Rails.LeaveApproval.effectLabel) hEffects.symm
      _ = _ := quint_approval_effect_labels_match_emitter _ _ _
  exact Prod.ext hState hEffectLabels

/-- Compose application/Quint state-and-label equality with the effect-label
    decoder and transaction-machine simulation. For every admitted approval
    actor/state branch, the Rails effect contract therefore reaches the same
    safe closed transaction trace emitted by Quint. -/
theorem fixed_policy_application_approval_transaction_refinement
    (actorId total requestId : Nat) (row : Rails.RequestCreation.RequestRow)
    (state : Rails.ApplicationWorld.State)
    (hActor : actorId = 10 ∨ actorId = 11)
    (hWithin : state.usedDays ≤ total)
    (hPositive : ∀ row ∈ state.requests, 0 < row.requestedDays)
    (hRow : state.requests.find? (fun candidate => candidate.id == requestId) = some row) :
    let authorized := quintApprovalAuthorized actorId
    let alreadyApproved := decide (requestId ∈ state.approvedRequestIds)
    let fitsBalance := decide (state.usedDays + row.requestedDays ≤ total)
    (applicationStepProjection
        (Rails.ApplicationWorld.approve
          { owner := finiteOwner, actor := actorForId actorId, totalDays := total,
            requestDays := 1, tenureMonths := 12, policy := ⟨5, 6, false⟩ }
          requestId state),
      (Rails.LeaveApproval.approvalEffects
        (fixedApprovalEffectConfig actorId total row.requestedDays)
        (fixedApprovalEffectState state.usedDays alreadyApproved)).map
          Rails.LeaveApproval.effectLabel) =
      (quintApprovalTemplateAction actorId total requestId state,
        emittedQuintApprovalEffectLabels authorized alreadyApproved fitsBalance) ∧
    LeanRuby.Effect.decodeRailsEffectTrace
        (emittedQuintApprovalEffectLabels authorized alreadyApproved fitsBalance) =
      .ok (emittedApprovalTransactionCommands authorized alreadyApproved fitsBalance) ∧
    LeanRuby.Effect.transactionSafe false
        ((emittedApprovalTransactionCommands authorized alreadyApproved fitsBalance).map
          LeanRuby.Effect.TransactionCommand.event) = true ∧
    LeanRuby.Effect.runTransactionCommands (.outside (0 : Nat))
        (emittedApprovalTransactionCommands authorized alreadyApproved fitsBalance) =
      some (.outside (emittedApprovalFinalStore authorized alreadyApproved)) := by
  dsimp only
  let authorized := quintApprovalAuthorized actorId
  let alreadyApproved := decide (requestId ∈ state.approvedRequestIds)
  let fitsBalance := decide (state.usedDays + row.requestedDays ≤ total)
  have hApplication := fixed_policy_application_approval_contract_matches_template_action
    actorId total requestId row state hActor hWithin hPositive hRow
  have hTransaction := emittedQuintApproval_labels_transaction_refinement
    authorized alreadyApproved fitsBalance
  have hTrace :
      (Rails.LeaveApproval.approvalEffects
        (fixedApprovalEffectConfig actorId total row.requestedDays)
        (fixedApprovalEffectState state.usedDays alreadyApproved)).map
          Rails.LeaveApproval.effectLabel =
        emittedQuintApprovalEffectLabels authorized alreadyApproved fitsBalance :=
    congrArg Prod.snd hApplication
  refine ⟨hApplication, ?_, hTransaction.2.1, ?_⟩
  · exact hTransaction.1
  · exact hTransaction.2.2

/-- On a fresh ID and fresh idempotency key, Rails' full PaidLeave-based
    create transition has the same accepted/rejected result and row update as
    the generated Quint balance guard. Retry and conflict behavior is covered
    by the general RequestCreation theorems and the converter's key/ID checks. -/
theorem fixed_policy_create_matches_quint_guard
    (total used requestDays requestId : Nat) (key : String)
    (state : Rails.RequestCreation.State)
    (hWithin : used ≤ total)
    (hRequested : 0 < requestDays)
    (hNoKey : Rails.RequestCreation.findByKey key state.rows = none)
    (hFreshId : requestId ∉ state.rows.map Rails.RequestCreation.RequestRow.id) :
    ((Rails.RequestCreation.create
        (fixedPolicyCreationConfig total used requestDays) requestId key state).1.rows,
      (Rails.RequestCreation.create
        (fixedPolicyCreationConfig total used requestDays) requestId key state).2) =
      (if used + requestDays ≤ total then
          state.rows ++ [{ id := requestId, requestedDays := requestDays,
                           idempotencyKey := key }]
        else state.rows,
       quintCreationResult total used requestDays) := by
  have hAuthorized : authorizeLeave finiteOwner .request finiteOwner = true := by
    decide
  have hPolicy := fixed_policy_decision_matches_balance_guard total used requestDays
    hWithin hRequested
  by_cases hFits : used + requestDays ≤ total
  · simp [Rails.RequestCreation.create, fixedPolicyCreationConfig, hAuthorized,
      hNoKey, hFreshId, hPolicy, quintCreationResult, hFits]
  · simp [Rails.RequestCreation.create, fixedPolicyCreationConfig, hAuthorized,
      hNoKey, hFreshId, hPolicy, quintCreationResult, hFits]

/-! The full generated action bodies also update observation histories. Keep a
    finite Lean representation of those updates so the transition/effect
    correspondence theorems below cover the history fields, not only the app
    state projection. -/

structure QuintHistory where
  trace : List Nat
  actorTrace : List Nat
  dayTrace : List Nat
  statusHistory : List Nat
  usedHistory : List Nat
  actorHistory : List Nat
  requestHistory : List Nat
  effectTrace : List String
  operationHistory : List String
  operationRequestHistory : List Nat
  operationActorHistory : List Nat
  operationDayHistory : List Nat
  deriving Repr, DecidableEq

def emptyQuintHistory : QuintHistory := {
  trace := [], actorTrace := [], dayTrace := [], statusHistory := [], usedHistory := [],
  actorHistory := [], requestHistory := [], effectTrace := [], operationHistory := [],
  operationRequestHistory := [], operationActorHistory := [], operationDayHistory := []
}

def recordQuintApproval (history : QuintHistory) (actorId requestId requestDays : Nat)
    (result : Rails.ApplicationWorld.State × Nat) (effects : List String) : QuintHistory :=
  { history with
    trace := history.trace ++ [requestId]
    actorTrace := history.actorTrace ++ [actorId]
    dayTrace := history.dayTrace ++ [requestDays]
    statusHistory := history.statusHistory ++ [result.2]
    usedHistory := history.usedHistory ++ [result.1.usedDays]
    actorHistory := history.actorHistory ++ [actorId]
    requestHistory := history.requestHistory ++ [requestId]
    effectTrace := history.effectTrace ++ effects
    operationHistory := history.operationHistory ++ ["approve"]
    operationRequestHistory := history.operationRequestHistory ++ [requestId]
    operationActorHistory := history.operationActorHistory ++ [actorId]
    operationDayHistory := history.operationDayHistory ++ [requestDays] }

def recordQuintCreate (history : QuintHistory) (actorId requestId requestDays : Nat)
    (result : Rails.ApplicationWorld.State × Nat) (effects : List String) : QuintHistory :=
  { history with
    statusHistory := history.statusHistory ++ [result.2]
    usedHistory := history.usedHistory ++ [result.1.usedDays]
    effectTrace := history.effectTrace ++ effects
    operationHistory := history.operationHistory ++ ["create_request"]
    operationRequestHistory := history.operationRequestHistory ++ [requestId]
    operationActorHistory := history.operationActorHistory ++ [actorId]
    operationDayHistory := history.operationDayHistory ++ [requestDays] }

structure QuintHistoryCounts where
  trace : Nat
  actorTrace : Nat
  dayTrace : Nat
  statusHistory : Nat
  usedHistory : Nat
  actorHistory : Nat
  requestHistory : Nat
  operationHistory : Nat
  operationRequestHistory : Nat
  operationActorHistory : Nat
  operationDayHistory : Nat
  deriving Repr, DecidableEq

def projectQuintHistoryCounts (history : QuintHistory) : QuintHistoryCounts := {
  trace := history.trace.length
  actorTrace := history.actorTrace.length
  dayTrace := history.dayTrace.length
  statusHistory := history.statusHistory.length
  usedHistory := history.usedHistory.length
  actorHistory := history.actorHistory.length
  requestHistory := history.requestHistory.length
  operationHistory := history.operationHistory.length
  operationRequestHistory := history.operationRequestHistory.length
  operationActorHistory := history.operationActorHistory.length
  operationDayHistory := history.operationDayHistory.length
}

def incrementApprovalHistoryCounts (counts : QuintHistoryCounts) : QuintHistoryCounts := {
  trace := counts.trace + 1
  actorTrace := counts.actorTrace + 1
  dayTrace := counts.dayTrace + 1
  statusHistory := counts.statusHistory + 1
  usedHistory := counts.usedHistory + 1
  actorHistory := counts.actorHistory + 1
  requestHistory := counts.requestHistory + 1
  operationHistory := counts.operationHistory + 1
  operationRequestHistory := counts.operationRequestHistory + 1
  operationActorHistory := counts.operationActorHistory + 1
  operationDayHistory := counts.operationDayHistory + 1
}

def incrementCreateHistoryCounts (counts : QuintHistoryCounts) : QuintHistoryCounts := {
  counts with
  statusHistory := counts.statusHistory + 1
  usedHistory := counts.usedHistory + 1
  operationHistory := counts.operationHistory + 1
  operationRequestHistory := counts.operationRequestHistory + 1
  operationActorHistory := counts.operationActorHistory + 1
  operationDayHistory := counts.operationDayHistory + 1
}

def quintHistoryCountsAligned (counts : QuintHistoryCounts) : Prop :=
  counts.statusHistory = counts.usedHistory ∧
  counts.statusHistory = counts.operationHistory ∧
  counts.operationHistory = counts.operationRequestHistory ∧
  counts.operationHistory = counts.operationActorHistory ∧
  counts.operationHistory = counts.operationDayHistory ∧
  counts.trace = counts.actorTrace ∧
  counts.trace = counts.dayTrace ∧
  counts.trace = counts.actorHistory ∧
  counts.trace = counts.requestHistory ∧
  counts.trace ≤ counts.operationHistory

theorem recordQuintApproval_projects_to_count_increment
    (history : QuintHistory) (actorId requestId requestDays : Nat)
    (result : Rails.ApplicationWorld.State × Nat) (effects : List String) :
    projectQuintHistoryCounts
      (recordQuintApproval history actorId requestId requestDays result effects) =
      incrementApprovalHistoryCounts (projectQuintHistoryCounts history) := by
  simp [projectQuintHistoryCounts, recordQuintApproval,
    incrementApprovalHistoryCounts, List.length_append]

theorem recordQuintCreate_projects_to_count_increment
    (history : QuintHistory) (actorId requestId requestDays : Nat)
    (result : Rails.ApplicationWorld.State × Nat) (effects : List String) :
    projectQuintHistoryCounts
      (recordQuintCreate history actorId requestId requestDays result effects) =
      incrementCreateHistoryCounts (projectQuintHistoryCounts history) := by
  simp [projectQuintHistoryCounts, recordQuintCreate,
    incrementCreateHistoryCounts, List.length_append]

theorem approval_history_count_increment_preserves_alignment
    (counts : QuintHistoryCounts) (hAligned : quintHistoryCountsAligned counts) :
    quintHistoryCountsAligned (incrementApprovalHistoryCounts counts) := by
  simp only [quintHistoryCountsAligned, incrementApprovalHistoryCounts] at hAligned ⊢
  omega

theorem create_history_count_increment_preserves_alignment
    (counts : QuintHistoryCounts) (hAligned : quintHistoryCountsAligned counts) :
    quintHistoryCountsAligned (incrementCreateHistoryCounts counts) := by
  simp only [quintHistoryCountsAligned, incrementCreateHistoryCounts] at hAligned ⊢
  omega

inductive QuintHistoryOperation where
  | approve
  | create
  deriving Repr, DecidableEq

/-- One concrete observation-history update produced by an admitted operation.
    The business result and ordered effect labels are retained in the full
    history transition; the length projection deliberately forgets their
    values. -/
inductive QuintHistoryEvent where
  | approval (actorId requestId requestDays : Nat)
      (result : Rails.ApplicationWorld.State × Nat) (effects : List String)
  | creation (actorId requestId requestDays : Nat)
      (result : Rails.ApplicationWorld.State × Nat) (effects : List String)
  deriving Repr, DecidableEq

def QuintHistoryEvent.operation : QuintHistoryEvent → QuintHistoryOperation
  | .approval .. => .approve
  | .creation .. => .create

def QuintHistoryEvent.effects : QuintHistoryEvent → List String
  | .approval _ _ _ _ effects => effects
  | .creation _ _ _ _ effects => effects

def QuintHistoryEvent.status : QuintHistoryEvent → Nat
  | .approval _ _ _ result _ => result.2
  | .creation _ _ _ result _ => result.2

def QuintHistoryEvent.usedDays : QuintHistoryEvent → Nat
  | .approval _ _ _ result _ => result.1.usedDays
  | .creation _ _ _ result _ => result.1.usedDays

def QuintHistoryEvent.operationName : QuintHistoryEvent → String
  | .approval .. => "approve"
  | .creation .. => "create_request"

def stepQuintHistory (history : QuintHistory) (event : QuintHistoryEvent) : QuintHistory :=
  match event with
  | .approval actorId requestId requestDays result effects =>
      recordQuintApproval history actorId requestId requestDays result effects
  | .creation actorId requestId requestDays result effects =>
      recordQuintCreate history actorId requestId requestDays result effects

def runQuintHistory (history : QuintHistory) (events : List QuintHistoryEvent) : QuintHistory :=
  events.foldl stepQuintHistory history

/-- Executing a concatenated event trace is the same as executing its prefix
    and then its suffix. This is the fold law used to lift per-operation
    history correspondence to a complete finite scenario. -/
theorem runQuintHistory_append (history : QuintHistory)
    (firstEvents suffix : List QuintHistoryEvent) :
    runQuintHistory history (firstEvents ++ suffix) =
      runQuintHistory (runQuintHistory history firstEvents) suffix := by
  induction firstEvents generalizing history with
  | nil => rfl
  | cons event rest ih =>
      simp only [List.cons_append, runQuintHistory, List.foldl_cons]
      exact ih (stepQuintHistory history event)

/-- The concrete effect log after any finite event trace is exactly the
    initial log followed by each operation's ordered effects, in trace order. -/
theorem runQuintHistory_effectTrace (history : QuintHistory)
    (events : List QuintHistoryEvent) :
    (runQuintHistory history events).effectTrace =
      history.effectTrace ++ events.flatMap QuintHistoryEvent.effects := by
  induction events generalizing history with
  | nil => simp [runQuintHistory]
  | cons event rest ih =>
      change (runQuintHistory (stepQuintHistory history event) rest).effectTrace = _
      rw [ih]
      cases event <;>
        simp [stepQuintHistory, recordQuintApproval, recordQuintCreate,
          QuintHistoryEvent.effects, List.append_assoc]

/-- Status and usage observations retain one value per event, in the same
    order as the operation trace. -/
theorem runQuintHistory_observations (history : QuintHistory)
    (events : List QuintHistoryEvent) :
    (runQuintHistory history events).statusHistory =
        history.statusHistory ++ events.map QuintHistoryEvent.status ∧
    (runQuintHistory history events).usedHistory =
        history.usedHistory ++ events.map QuintHistoryEvent.usedDays ∧
    (runQuintHistory history events).operationHistory =
        history.operationHistory ++ events.map QuintHistoryEvent.operationName := by
  induction events generalizing history with
  | nil => simp [runQuintHistory]
  | cons event rest ih =>
      change (runQuintHistory (stepQuintHistory history event) rest).statusHistory = _ ∧
        (runQuintHistory (stepQuintHistory history event) rest).usedHistory = _ ∧
        (runQuintHistory (stepQuintHistory history event) rest).operationHistory = _
      rcases ih (stepQuintHistory history event) with
        ⟨hStatus, hUsed, hOperation⟩
      rw [hStatus, hUsed, hOperation]
      cases event <;>
        simp [stepQuintHistory, recordQuintApproval, recordQuintCreate,
          QuintHistoryEvent.status, QuintHistoryEvent.usedDays,
          QuintHistoryEvent.operationName, List.append_assoc]

def stepQuintHistoryCounts (counts : QuintHistoryCounts)
    (operation : QuintHistoryOperation) : QuintHistoryCounts :=
  match operation with
  | .approve => incrementApprovalHistoryCounts counts
  | .create => incrementCreateHistoryCounts counts

def runQuintHistoryCounts (counts : QuintHistoryCounts)
    (operations : List QuintHistoryOperation) : QuintHistoryCounts :=
  operations.foldl stepQuintHistoryCounts counts

/-- History-length projection commutes with every full observation update. -/
theorem projectQuintHistory_step_is_count_step
    (history : QuintHistory) (event : QuintHistoryEvent) :
    projectQuintHistoryCounts (stepQuintHistory history event) =
      stepQuintHistoryCounts (projectQuintHistoryCounts history) event.operation := by
  cases event with
  | approval actorId requestId requestDays result effects =>
      exact recordQuintApproval_projects_to_count_increment history actorId requestId
        requestDays result effects
  | creation actorId requestId requestDays result effects =>
      exact recordQuintCreate_projects_to_count_increment history actorId requestId
        requestDays result effects

/-- The full list-valued observation history and its finite length abstraction
    have exactly matching transitions for every finite operation trace. -/
theorem projectQuintHistory_run_is_count_run
    (history : QuintHistory) (events : List QuintHistoryEvent) :
    projectQuintHistoryCounts (runQuintHistory history events) =
      runQuintHistoryCounts (projectQuintHistoryCounts history)
        (events.map QuintHistoryEvent.operation) := by
  induction events generalizing history with
  | nil => rfl
  | cons event rest ih =>
      change projectQuintHistoryCounts
          (runQuintHistory (stepQuintHistory history event) rest) =
        runQuintHistoryCounts
          (stepQuintHistoryCounts (projectQuintHistoryCounts history) event.operation)
          (rest.map QuintHistoryEvent.operation)
      calc
        projectQuintHistoryCounts
            (runQuintHistory (stepQuintHistory history event) rest) =
          runQuintHistoryCounts
            (projectQuintHistoryCounts (stepQuintHistory history event))
            (rest.map QuintHistoryEvent.operation) :=
              ih (stepQuintHistory history event)
        _ = runQuintHistoryCounts
            (stepQuintHistoryCounts (projectQuintHistoryCounts history) event.operation)
            (rest.map QuintHistoryEvent.operation) := by
              rw [projectQuintHistory_step_is_count_step]

theorem quintHistoryCounts_empty_aligned :
    quintHistoryCountsAligned (projectQuintHistoryCounts {
      trace := [], actorTrace := [], dayTrace := [], statusHistory := [], usedHistory := [],
      actorHistory := [], requestHistory := [], effectTrace := [], operationHistory := [],
      operationRequestHistory := [], operationActorHistory := [], operationDayHistory := [] }) := by
  simp [quintHistoryCountsAligned, projectQuintHistoryCounts]

theorem runQuintHistoryCounts_preserves_alignment
    (counts : QuintHistoryCounts) (operations : List QuintHistoryOperation)
    (hAligned : quintHistoryCountsAligned counts) :
    quintHistoryCountsAligned (runQuintHistoryCounts counts operations) := by
  induction operations generalizing counts with
  | nil => simpa [runQuintHistoryCounts] using hAligned
  | cons operation rest ih =>
      simp only [runQuintHistoryCounts, List.foldl_cons]
      apply ih
      cases operation with
      | approve => exact approval_history_count_increment_preserves_alignment _ hAligned
      | create => exact create_history_count_increment_preserves_alignment _ hAligned

theorem full_history_alignment_after_any_event_trace
    (events : List QuintHistoryEvent) :
    quintHistoryCountsAligned
      (projectQuintHistoryCounts (runQuintHistory emptyQuintHistory events)) := by
  rw [projectQuintHistory_run_is_count_run]
  exact runQuintHistoryCounts_preserves_alignment _
    (events.map QuintHistoryEvent.operation) quintHistoryCounts_empty_aligned

/-- For each admitted approval action, the entire generated Quint history delta
    is the same delta recorded from the Rails application result and its
    abstract effect contract. This includes the per-operation and per-field
    histories that the earlier state/effect theorem did not mention. -/
theorem fixed_policy_approval_history_matches_template_action
    (history : QuintHistory) (actorId total requestId : Nat)
    (row : Rails.RequestCreation.RequestRow)
    (state : Rails.ApplicationWorld.State)
    (hActor : actorId = 10 ∨ actorId = 11)
    (hWithin : state.usedDays ≤ total)
    (hPositive : ∀ row ∈ state.requests, 0 < row.requestedDays)
    (hRow : state.requests.find? (fun candidate => candidate.id == requestId) = some row) :
    recordQuintApproval history actorId requestId row.requestedDays
        (quintApprovalTemplateAction actorId total requestId state)
        (emittedQuintApprovalEffectLabels (quintApprovalAuthorized actorId)
          (decide (requestId ∈ state.approvedRequestIds))
          (decide (state.usedDays + row.requestedDays ≤ total))) =
      recordQuintApproval history actorId requestId row.requestedDays
        (applicationStepProjection
          (Rails.ApplicationWorld.approve
            { owner := finiteOwner, actor := actorForId actorId, totalDays := total,
              requestDays := 1, tenureMonths := 12, policy := ⟨5, 6, false⟩ }
            requestId state))
        ((Rails.LeaveApproval.approvalEffects
          (fixedApprovalEffectConfig actorId total row.requestedDays)
          (fixedApprovalEffectState state.usedDays
            (decide (requestId ∈ state.approvedRequestIds)))).map
              Rails.LeaveApproval.effectLabel) := by
  have hContract := fixed_policy_application_approval_contract_matches_template_action
    actorId total requestId row state hActor hWithin hPositive hRow
  exact congrArg
    (fun pair : (Rails.ApplicationWorld.State × Nat) × List String =>
      recordQuintApproval history actorId requestId row.requestedDays pair.1 pair.2)
    hContract.symm

/-- The generated create and fixture actions share the same observation
    history updates: status, usage, effect, and operation histories advance;
    approval-only histories remain unchanged. The contract theorem ties those
    updates to the Rails create result and ordered effect labels. -/
theorem fixed_policy_create_history_matches_template_action
    (history : QuintHistory) (total used requestDays requestId actorId : Nat)
    (key : String) (state : Rails.ApplicationWorld.State)
    (hWithin : state.usedDays ≤ total)
    (hPositive : 0 < requestDays)
    (hPolicyUsed : used = state.usedDays)
    (hCreateConsistent :
      match Rails.RequestCreation.findByKey key state.requests with
      | some row => row.id = requestId ∧ row.requestedDays = requestDays
      | none => requestId ∉ state.requests.map Rails.RequestCreation.RequestRow.id) :
    recordQuintCreate history actorId requestId requestDays
        (quintCreateTemplateAction total requestDays requestId key state)
        (emittedQuintCreationEffectLabels true true
          (match Rails.RequestCreation.findByKey key state.requests with
          | some row => decide (row.id == requestId && row.requestedDays == requestDays)
          | none => false)
          (decide (state.usedDays + requestDays ≤ total))) =
      recordQuintCreate history actorId requestId requestDays
        (applicationCreateProjection
          (Rails.ApplicationWorld.create
            { owner := finiteOwner, actor := finiteOwner, totalDays := total,
              usedDays := used, requestDays := requestDays, tenureMonths := 12,
              policy := ⟨5, 6, false⟩ }
            requestId key state))
        ((Rails.LeaveApproval.creationEffects true true
          (match Rails.RequestCreation.findByKey key state.requests with
          | some row => decide (row.id == requestId && row.requestedDays == requestDays)
          | none => false)
          (decide (state.usedDays + requestDays ≤ total))).map
            Rails.LeaveApproval.effectLabel) := by
  have hContract := fixed_policy_application_create_contract_matches_template_action
    total used requestDays requestId key state hWithin hPositive hPolicyUsed
    hCreateConsistent
  dsimp only at hContract
  exact congrArg
    (fun pair : (Rails.ApplicationWorld.State × Nat) × List String =>
      recordQuintCreate history actorId requestId requestDays pair.1 pair.2)
    hContract.symm

end Rails.QuintCorrespondence
