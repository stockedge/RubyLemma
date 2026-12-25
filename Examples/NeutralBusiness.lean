/-
A neutral business function used by the proof-carrying full-equivalence fixture.

The approved specification applies a discount only when the order's gross total
covers it. The implementation uses saturating subtraction. The theorem below
proves that the two functions agree for every order, and the proof-carrying
checker constructs the expected proposition from this file's approved claim
rather than trusting a JSON `proposition` field.
-/
namespace Examples.NeutralBusiness

structure Order where
  units : Nat
  unitPrice : Nat
  discount : Nat
deriving DecidableEq, Repr

def gross (o : Order) : Nat := o.units * o.unitPrice

/-- Approved specification: a discount is applied only when it is covered. -/
def specTotal (o : Order) : Nat :=
  if o.discount ≤ gross o then gross o - o.discount else 0

/-- Implementation: saturating subtraction of the discount from the gross total. -/
def implTotal (o : Order) : Nat :=
  gross o - o.discount

/-- The neutral observation: both functions return the same net total. -/
theorem specTotal_eq_implTotal (o : Order) : specTotal o = implTotal o := by
  unfold specTotal implTotal
  by_cases h : o.discount ≤ o.units * o.unitPrice
  · simp [gross, h]
  · have hle : o.units * o.unitPrice ≤ o.discount := Nat.le_of_not_ge h
    simp [gross, h, Nat.sub_eq_zero_of_le hle]

end Examples.NeutralBusiness
