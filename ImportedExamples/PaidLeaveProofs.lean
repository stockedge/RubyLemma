import ImportedExamples.PaidLeave

/-!
Theorems about `import_examples/paid_leave.rb`, written by hand against the Lean that
`lean_ruby import-ruby` generated (`ImportedExamples/PaidLeave.lean`). If the Ruby changes and a
property stops holding, `lake build` fails here, which is the point of keeping proofs separate
from generated code.
-/

namespace PaidLeave

theorem remaining_nonneg (total used : Int) : 0 ≤ remaining total used := by
  unfold remaining
  split <;> omega

theorem remaining_le_total (total used : Int) (ht : 0 ≤ total) (hu : 0 ≤ used) : remaining total used ≤ total := by
  unfold remaining
  split <;> omega

theorem remaining_eq_zero_of_overdrawn (total used : Int) (h : total < used) : remaining total used = 0 := by
  unfold remaining
  split <;> omega

theorem carryover_nonneg (remaining_days cap : Int) (h : 0 ≤ cap) : 0 ≤ carryover remaining_days cap := by
  unfold carryover
  split <;> (try split) <;> omega

theorem carryover_le_cap (remaining_days cap : Int) (h : 0 ≤ cap) : carryover remaining_days cap ≤ cap := by
  unfold carryover
  split <;> (try split) <;> omega

theorem carryover_le_remaining (remaining_days cap : Int) : carryover remaining_days cap ≤ max remaining_days 0 := by
  unfold carryover
  split <;> (try split) <;> omega

/-- A blocked employee can never request leave. -/
theorem can_request_false_when_blocked (remaining_days requested_days : Int) :
    can_request remaining_days requested_days true = false := by
  simp [can_request]

/-- A permitted request never asks for more days than remain. -/
theorem can_request_within_balance (remaining_days requested_days : Int) (blocked : Bool)
    (h : can_request remaining_days requested_days blocked = true) :
    requested_days ≤ remaining_days := by
  cases blocked <;> simp [can_request] at h <;> omega

/-- Requesting leave never increases the balance. The hypothesis is needed: the Ruby does not
reject a negative request, and `balance_after_request(10, 0, -3)` is 13. -/
theorem balance_after_request_le_remaining (total used requested : Int) (h : 0 ≤ requested) :
    balance_after_request total used requested ≤ remaining total used := by
  unfold balance_after_request
  simp only
  split <;> omega

theorem balance_after_request_nonneg (total used requested : Int) :
    0 ≤ balance_after_request total used requested := by
  have := remaining_nonneg total used
  unfold balance_after_request
  simp only
  split <;> omega

end PaidLeave
