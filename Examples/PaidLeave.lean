namespace Examples.PaidLeave

/-- Paid-leave balance function:
    In Lean, `Nat` subtraction saturates at 0 (`total - used = 0` when `used > total`). -/
def remainingLeave (total used : Nat) : Nat :=
  total - used

theorem remainingLeave_le_total (total used : Nat) :
    remainingLeave total used ≤ total := by
  exact Nat.sub_le total used

theorem remainingLeave_zero_when_exceeded (total used : Nat) (h : total ≤ used) :
    remainingLeave total used = 0 := by
  exact Nat.sub_eq_zero_of_le h

structure LeavePolicy where
  maxCarryover : Nat
  minTenureMonths : Nat
  allowNegative : Bool
  deriving Repr, BEq

inductive LeaveDecision where
  | approved (remainingAfter : Nat)
  | rejected (reason : String)
  deriving Repr, BEq

def carryoverDays (unusedDays : Nat) (policy : LeavePolicy) : Nat :=
  if unusedDays <= policy.maxCarryover then unusedDays else policy.maxCarryover

theorem carryoverDays_le_cap (unusedDays : Nat) (policy : LeavePolicy) :
    carryoverDays unusedDays policy ≤ policy.maxCarryover := by
  unfold carryoverDays
  split <;> omega

theorem carryoverDays_le_unused (unusedDays : Nat) (policy : LeavePolicy) :
    carryoverDays unusedDays policy ≤ unusedDays := by
  unfold carryoverDays
  split <;> omega

def evaluateLeaveRequest (total used requested tenureMonths : Nat) (policy : LeavePolicy) : LeaveDecision :=
  let avail := remainingLeave total used
  if tenureMonths < policy.minTenureMonths then
    .rejected "insufficient_tenure"
  else if requested == 0 then
    .rejected "zero_days_requested"
  else if requested <= avail then
    .approved (avail - requested)
  else if policy.allowNegative then
    .approved 0
  else
    .rejected "insufficient_balance"

theorem approved_never_exceeds_total
    (total used requested tenureMonths : Nat) (policy : LeavePolicy) (rem : Nat)
    (h : evaluateLeaveRequest total used requested tenureMonths policy = .approved rem) :
    rem ≤ total := by
  unfold evaluateLeaveRequest at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
        have h1 := remainingLeave_le_total total used
        omega
      · split at h
        · cases h; omega
        · cases h

/-- The finite Rails/Quint adapter fixes this policy and uses an owner with
    twelve months of tenure. Under the invariant that current usage is within
    the balance and a positive request, the full policy evaluator reduces to
    the scalar guard emitted in Quint. -/
theorem fixed_policy_decision_matches_balance_guard
    (total used requested : Nat)
    (hWithin : used ≤ total)
    (hRequested : 0 < requested) :
    evaluateLeaveRequest total used requested 12 ⟨5, 6, false⟩ =
      if used + requested ≤ total then
        .approved (total - (used + requested))
      else
        .rejected "insufficient_balance" := by
  unfold evaluateLeaveRequest
  have hTenure : ¬ 12 < 6 := by omega
  have hNonzero : (requested == 0) = false := by
    apply beq_eq_false_iff_ne.mpr
    omega
  simp only [hTenure, ↓reduceIte, hNonzero, Bool.false_eq_true, ↓reduceIte]
  by_cases hFits : requested ≤ total - used
  · have hSum : used + requested ≤ total := by omega
    simp [hFits, hSum, remainingLeave]
    omega
  · have hFits' : ¬ requested ≤ remainingLeave total used := by
      simpa [remainingLeave] using hFits
    have hSum : ¬ used + requested ≤ total := by omega
    simp [hFits, hSum, remainingLeave]

end Examples.PaidLeave
