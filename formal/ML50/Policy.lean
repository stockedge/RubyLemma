namespace ML50.Policy

structure Decision where
  authorized : Bool
  fee : Int
  approved : Bool
  net : Int
  deriving DecidableEq, Repr

/-- Independent requirements in integer units. Rejected requests incur no payment.
    A quote is visible to authorized requesters even when awaiting approval. -/
def Meets (role amount : Int) (d : Decision) : Prop :=
  (d.authorized = true ↔ (role = 1 ∨ role = 2) ∧ 1 ≤ amount ∧ amount ≤ 1000) ∧
  (d.approved = true ↔ d.authorized = true ∧ (role = 2 ∨ amount ≤ 500)) ∧
  (if d.authorized then d.fee = 5 + amount / 10 - (if amount ≥ 500 then 2 else 0)
   else d.fee = 0) ∧
  (if d.approved then d.net = amount + d.fee else d.net = 0)

def decideRequest (role amount : Int) : Decision :=
  if role < 1 ∨ role > 2 ∨ amount ≤ 0 ∨ amount > 1000 then
    ⟨false, 0, false, 0⟩
  else
    let fee := amount / 10 + (if amount < 500 then 5 else 3)
    if role = 1 ∧ amount > 500 then ⟨true, fee, false, 0⟩
    else ⟨true, fee, true, amount + fee⟩

theorem correct (role amount : Int) : Meets role amount (decideRequest role amount) := by
  unfold decideRequest
  split
  · simp [Meets] <;> omega
  · dsimp
    split <;> simp [Meets] <;> (repeat' first | omega | split)

theorem payment_bound (role amount : Int) :
    let d := decideRequest role amount
    0 ≤ d.net ∧ d.net ≤ 1103 ∧ (d.net > 0 ↔ d.approved = true) := by
  unfold decideRequest
  split
  · simp
  · dsimp
    split <;> simp <;> (repeat' first | omega | split)

theorem boundary : decideRequest 1 500 = ⟨true, 53, true, 553⟩ := by decide

def render (role amount : Int) : String :=
  let d := decideRequest role amount
  s!"[{role},{amount},{d.authorized.toNat},{d.fee},{d.approved.toNat},{d.net}]"

end ML50.Policy
