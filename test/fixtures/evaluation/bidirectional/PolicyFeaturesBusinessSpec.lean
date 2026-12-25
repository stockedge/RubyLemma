import ImportedExamples.PolicyFeatures

/-!
Reduced business spec for the Ruby→Lean import of `import_examples/policy_features.rb`: the grace
period, where electric charging may happen, and how vouchers relate to overstaying. Proved against
the imported definitions rather than a rewritten model.
-/

open PolicyFeatures

namespace EvaluationPolicyFeatures

/-- A stay of up to fifteen minutes costs nothing, whatever the bay. -/
theorem grace_period_is_free (ticket : Ticket) (bay : Option Bay) (h : ticket.minutes ≤ 15) :
    stay_fee_cents ticket bay = 0 := by
  simp [stay_fee_cents, h]

/-- Charging is only ever allowed in a bay that also carries the surcharge. -/
theorem charging_is_surcharged (ticket : Ticket) (bay : Option Bay)
    (h : may_charge ticket bay = true) : surcharged_bay bay = true := by
  unfold may_charge at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hbay, _⟩ := h
  subst hbay
  rfl

/-- One ticket never both holds a usable voucher and counts as overstayed. -/
theorem voucher_excludes_overstay (ticket : Ticket) :
    ¬ (voucher_usable ticket = true ∧ overstayed ticket = true) := by
  intro ⟨husable, hover⟩
  unfold voucher_usable at husable
  unfold overstayed at hover
  cases hv : ticket.voucher <;> simp [hv] at husable hover

end EvaluationPolicyFeatures
