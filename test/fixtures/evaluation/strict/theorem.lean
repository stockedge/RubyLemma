-- Formal model and mutant-killing proof for StrictCalculator.total (unit, quantity)
def strictTotal (unit quantity : Int) : Option Int :=
  if unit < 0 ∨ quantity < 0 then none else some (unit * quantity)

def mutantAddTotal (unit quantity : Int) : Option Int :=
  if unit < 0 ∨ quantity < 0 then none else some (unit + quantity)

theorem strictTotal_spec_sound (unit quantity : Int) (hu : 0 ≤ unit) (hq : 0 ≤ quantity) :
    strictTotal unit quantity = some (unit * quantity) ∧ 0 ≤ unit * quantity := by
  have h1 : ¬ (unit < 0 ∨ quantity < 0) := by omega
  have h2 : 0 ≤ unit * quantity := Int.mul_nonneg hu hq
  exact ⟨by simp [strictTotal, h1], h2⟩

theorem strictTotal_negative_rejected (unit quantity : Int) (hneg : unit < 0 ∨ quantity < 0) :
    strictTotal unit quantity = none := by
  simp [strictTotal, hneg]

theorem strictTotal_kills_mutantAddTotal :
    strictTotal 2 3 = some 6 ∧ mutantAddTotal 2 3 = some 5 ∧ strictTotal 2 3 ≠ mutantAddTotal 2 3 := by
  decide
