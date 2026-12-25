namespace ML50.DogfoodPolicy

structure Decision where
  allowed : Bool
  approved : Bool
  fee : Int
  net : Int
  deriving DecidableEq, Repr

/-- Current Issue #95 shared contract, kept separate from the legacy leave profile. -/
def Meets (role amount : Int) (d : Decision) : Prop :=
  (d.allowed = true ↔ (role = 1 ∨ role = 2) ∧ 1 ≤ amount ∧ amount ≤ 750) ∧
  (d.approved = true ↔ d.allowed = true ∧ (role = 2 ∨ amount ≤ 250)) ∧
  d.fee = amount / 10 + (if amount < 375 then 5 else 3) ∧
  d.net = if d.approved then amount + d.fee else 0

def decide (role amount : Int) : Decision :=
  let allowed := (role == 1 || role == 2) && 1 ≤ amount && amount ≤ 750
  let approved := allowed && (role == 2 || amount ≤ 250)
  let fee := amount / 10 + (if amount < 375 then 5 else 3)
  let net := if approved then amount + fee else 0
  ⟨allowed, approved, fee, net⟩

theorem correct (role amount : Int) : Meets role amount (decide role amount) := by
  simp [Meets, decide, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem boundary_1_250 : decide 1 250 = ⟨true, true, 30, 280⟩ := by decide
theorem boundary_1_251 : decide 1 251 = ⟨true, false, 30, 0⟩ := by decide
theorem boundary_2_375 : decide 2 375 = ⟨true, true, 40, 415⟩ := by decide
theorem boundary_0_100 : decide 0 100 = ⟨false, false, 15, 0⟩ := by decide
theorem boundary_2_750 : decide 2 750 = ⟨true, true, 78, 828⟩ := by decide
theorem boundary_2_751 : decide 2 751 = ⟨false, false, 78, 0⟩ := by decide

def render (role amount : Int) : String :=
  let d := decide role amount
  s!"{role},{amount},{d.allowed.toNat},{d.approved.toNat},{d.fee},{d.net}"

def rows : List String :=
  (List.range 4).flatMap fun role =>
    (List.range 752).map fun amount => render (Int.ofNat role) (Int.ofNat amount)

def main : IO Unit := IO.println (String.intercalate "\n" rows)

#print axioms correct
#print axioms boundary_1_250
#print axioms boundary_1_251
#print axioms boundary_2_375
#print axioms boundary_0_100
#print axioms boundary_2_750
#print axioms boundary_2_751

end ML50.DogfoodPolicy

def main : IO Unit := ML50.DogfoodPolicy.main
