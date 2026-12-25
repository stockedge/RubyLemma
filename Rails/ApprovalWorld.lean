import Examples.Authorization
import Examples.PaidLeave

namespace Rails.ApprovalWorld

open Examples.Authorization
open Examples.PaidLeave

/-- Shared application state for the finite multi-request Rails/Quint sample.
    Request IDs stand for rows already created by the fixture or create endpoint.
    The model intentionally abstracts SQL rows and stores only the state needed
    to decide approvals. -/
structure State where
  usedDays : Nat
  approvedRequestIds : List Nat
  deriving Repr, BEq, DecidableEq

structure Config where
  owner : LeaveParty
  actor : LeaveParty
  totalDays : Nat
  requestDays : Nat
  tenureMonths : Nat
  policy : LeavePolicy

inductive StatusCode where
  | ok
  | unprocessable
  | forbidden
  deriving Repr, BEq, DecidableEq

def approve (config : Config) (requestId : Nat) (state : State) : State × StatusCode :=
  if !authorizeLeave config.actor .approve config.owner then
    (state, .forbidden)
  else if requestId ∈ state.approvedRequestIds then
    (state, .ok)
  else
    match evaluateLeaveRequest config.totalDays state.usedDays config.requestDays
        config.tenureMonths config.policy with
    | .approved _ =>
        ({ usedDays := state.usedDays + config.requestDays,
           approvedRequestIds := state.approvedRequestIds ++ [requestId] }, .ok)
    | .rejected _ => (state, .unprocessable)

def withinBalance (totalDays : Nat) (state : State) : Prop :=
  state.usedDays ≤ totalDays

theorem approved_decision_fits_balance (config : Config) (state : State) (remaining : Nat)
    (hAllowNegative : config.policy.allowNegative = false)
    (hDecision : evaluateLeaveRequest config.totalDays state.usedDays config.requestDays
      config.tenureMonths config.policy = .approved remaining) :
    state.usedDays + config.requestDays ≤ config.totalDays := by
  by_cases hTenure : config.tenureMonths < config.policy.minTenureMonths
  · simp [evaluateLeaveRequest, hTenure] at hDecision
  · by_cases hZero : config.requestDays == 0
    · simp [evaluateLeaveRequest, hTenure, hZero] at hDecision
    · have hNonzero : config.requestDays ≠ 0 := by
        intro hEq
        have hZeroEq : (config.requestDays == 0) = true := by simp [hEq]
        exact hZero hZeroEq
      have hPositive : 0 < config.requestDays := by omega
      by_cases hFits : config.requestDays ≤ remainingLeave config.totalDays state.usedDays
      · simp [evaluateLeaveRequest, hTenure, hZero, hFits] at hDecision
        unfold remainingLeave at hFits
        omega
      · simp [evaluateLeaveRequest, hTenure, hZero, hFits, hAllowNegative] at hDecision

theorem approve_preserves_balance (config : Config) (state : State) (requestId : Nat)
    (hWithin : withinBalance config.totalDays state)
    (hAllowNegative : config.policy.allowNegative = false) :
    withinBalance config.totalDays (approve config requestId state).1 := by
  unfold withinBalance approve
  split
  · exact hWithin
  · split
    · exact hWithin
    · split
      · rename_i remaining hDecision
        simp only
        have hFits := approved_decision_fits_balance config state remaining hAllowNegative hDecision
        omega
      · exact hWithin

/-- Approval never decreases the accumulated usage: forbidden, retry, and
    rejected branches preserve it, while a successful approval adds days. -/
theorem approve_usedDays_monotone (config : Config) (state : State) (requestId : Nat) :
    state.usedDays ≤ (approve config requestId state).1.usedDays := by
  unfold approve
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · cases hDecision : evaluateLeaveRequest config.totalDays state.usedDays
          config.requestDays config.tenureMonths config.policy with
      | approved remaining => simp <;> omega
      | rejected reason => simp

theorem retry_does_not_consume (config : Config) (state : State) (requestId : Nat)
    (hAuthorized : authorizeLeave config.actor .approve config.owner = true)
    (hAlreadyApproved : requestId ∈ state.approvedRequestIds) :
    (approve config requestId state).1 = state ∧ (approve config requestId state).2 = .ok := by
  simp [approve, hAuthorized, hAlreadyApproved]

theorem unauthorized_preserves_state (config : Config) (state : State) (requestId : Nat)
    (hUnauthorized : authorizeLeave config.actor .approve config.owner = false) :
    (approve config requestId state).1 = state ∧
      (approve config requestId state).2 = .forbidden := by
  simp [approve, hUnauthorized]

/-- Every non-OK approval outcome is state-atomic in the finite model: an
    unauthorized or policy-rejected approval changes neither usage nor the
    approved request identities. This covers modeled business failures, not
    database exceptions or Rails transaction rollback. -/
theorem non_ok_approval_preserves_state (config : Config) (state : State)
    (requestId : Nat)
    (hNonOk : (approve config requestId state).2 ≠ .ok) :
    (approve config requestId state).1 = state := by
  by_cases hAuthorized : authorizeLeave config.actor .approve config.owner
  · by_cases hAlreadyApproved : requestId ∈ state.approvedRequestIds
    · simp [approve, hAuthorized, hAlreadyApproved] at hNonOk
    · cases hDecision : evaluateLeaveRequest config.totalDays state.usedDays
          config.requestDays config.tenureMonths config.policy with
      | approved remaining => simp [approve, hAuthorized, hAlreadyApproved, hDecision] at hNonOk
      | rejected reason => simp [approve, hAuthorized, hAlreadyApproved, hDecision]
  · simp [approve, hAuthorized]

theorem approval_appends_unseen_id (config : Config) (state : State) (requestId : Nat)
    (hAuthorized : authorizeLeave config.actor .approve config.owner = true)
    (hNotApproved : requestId ∉ state.approvedRequestIds)
    (remaining : Nat)
    (hDecision : evaluateLeaveRequest config.totalDays state.usedDays config.requestDays
      config.tenureMonths config.policy = .approved remaining) :
    (approve config requestId state).1.approvedRequestIds = state.approvedRequestIds ++ [requestId] := by
  simp [approve, hAuthorized, hNotApproved, hDecision]

end Rails.ApprovalWorld
