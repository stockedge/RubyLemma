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

/-- Pure ABI model. None denotes a null pointer, some n an initialized output slot. -/
def abiFee (amount : Nat) (out : Option Nat) : Nat × Option Nat :=
  match out with
  | none => (2, none)
  | some old =>
    if amount > 750 then (1, some old)
    else (0, some (amount / 10 + if amount ≤ 374 then 5 else 3))

theorem null_output (amount : Nat) : abiFee amount none = (2, none) := rfl

theorem range_preserves (amount old : Nat) (h : 750 < amount) :
    abiFee amount (some old) = (1, some old) := by
  simp [abiFee, h]

theorem shared_fee (role : Int) (amount old : Nat) (h : amount ≤ 750) :
    ∃ fee : Nat, abiFee amount (some old) = (0, some fee) ∧
      (fee : Int) = (decide role amount).fee ∧ fee ≤ 78 := by
  refine ⟨amount / 10 + if amount ≤ 374 then 5 else 3, ?_, ?_⟩
  · simp [abiFee, Nat.not_lt.mpr h]
  · simp only [decide]
    split <;> split <;> omega

theorem incompatible_751 (role : Int) (old : Nat) :
    abiFee 751 (some old) = (1, some old) ∧
      decide role 751 = ⟨false, false, 78, 0⟩ := by
  exact ⟨range_preserves 751 old (by decide), by simp [decide]⟩

/-- Compose the successful native value or the high-range Ruby formula.
    The application accepts only 0..751. This arithmetic identity is more general. -/
def fullFee (amount old : Nat) : Option Int :=
  match abiFee amount (some old) with
  | (0, some fee) => some fee
  | (1, _) => some ((amount : Int) / 10 + 3)
  | _ => none

theorem fallback_correct (role : Int) (amount old : Nat) :
    fullFee amount old = some (decide role amount).fee := by
  unfold fullFee
  by_cases h : amount ≤ 750
  · obtain ⟨fee, result, agree, _⟩ := shared_fee role amount old h
    rw [result]
    exact congrArg some agree
  · rw [range_preserves amount old (by omega)]
    simp [decide, show ¬ (amount : Int) < 375 by omega]

def wordFee (amount : UInt32) (out : Option UInt32) : Nat × Option UInt32 :=
  match out with
  | none => (2, none)
  | some old =>
    if amount > 750 then (1, some old)
    else (0, some (amount / 10 + if amount < 375 then 5 else 3))

theorem word_refines (amount : UInt32) (out : Option UInt32) :
    let result := wordFee amount out
    (result.1, result.2.map UInt32.toNat) = abiFee amount.toNat (out.map UInt32.toNat) := by
  cases out with
  | none => rfl
  | some old =>
    simp [wordFee, abiFee, UInt32.lt_iff_toNat_lt]
    split
    · rfl
    · split <;> simp [UInt32.toNat_add, UInt32.toNat_div] <;> split <;> omega

#print axioms word_refines

def renderAbi (amount : UInt32) (out : Option UInt32) : String :=
  let (status, value) := wordFee amount out
  let input := if out.isSome then toString amount else "null"
  let result := (value.map toString).getD "null"
  s!"[{input},{status},{result}]"

def abiRows : List String :=
  ((List.range 752 ++ [4294967295]).map fun a => renderAbi (Nat.toUInt32 a) (some 2779096485)) ++
    [renderAbi 0 none]

#print axioms null_output
#print axioms range_preserves
#print axioms shared_fee
#print axioms incompatible_751
#print axioms fallback_correct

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

def main (args : List String) : IO Unit :=
  match args with
  | [] => ML50.DogfoodPolicy.main
  | ["--abi"] => IO.println (String.intercalate "\n" ML50.DogfoodPolicy.abiRows)
  | _ => throw (IO.userError "expected no arguments or --abi")
