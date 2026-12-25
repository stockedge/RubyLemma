import ML50.Core

namespace ML50.Numeric

inductive FPClass where
  | nan | infinity (negative : Bool) | zero (negative : Bool) | finite
  deriving DecidableEq, Repr

def classify (bits : UInt64) : FPClass :=
  let negative := decide (bits.toNat ≥ 2^63)
  let magnitude := bits.toNat % 2^63
  if magnitude > 2047 * 2^52 then .nan
  else if magnitude = 2047 * 2^52 then .infinity negative
  else if magnitude = 0 then .zero negative
  else .finite

inductive Contract where
  | exactBits | bounded (units : Nat) | unconditionalReal
  deriving DecidableEq

def accepts (c : Contract) (a b : UInt64) : Bool :=
  match c with
  | .unconditionalReal => false
  | .exactBits => a == b
  | .bounded n =>
    decide (classify a = .finite ∧ classify b = .finite ∧ a.toNat / 2^63 = b.toNat / 2^63 ∧
      a.toNat ≤ b.toNat + n ∧ b.toNat ≤ a.toNat + n)

theorem reject_real (a b : UInt64) : accepts .unconditionalReal a b = false := rfl

theorem exact_bits (a b : UInt64) : accepts .exactBits a b = true ↔ a = b := by
  simp [accepts]

theorem ulp_bound (a b : UInt64) (n : Nat) (ok : accepts (.bounded n) a b = true) :
    classify a = .finite ∧ classify b = .finite ∧
    ((a.toNat : Int) - b.toNat).natAbs ≤ n := by
  simp only [accepts, decide_eq_true_eq] at ok
  exact ⟨ok.1, ok.2.1, by omega⟩

-- x denotes signed thousandths of a currency unit. Return integer cents.
def cents (x : Int) : Int :=
  let q := x / 10
  let r := x % 10
  if r > 5 ∨ (r = 5 ∧ q % 2 = 1) then q + 1 else q

theorem exact_cents (x : Int) (h : x % 10 = 0) : 10 * cents x = x := by
  simp only [cents]
  split <;> omega

theorem half_cent_bound (x : Int) : (10 * cents x - x).natAbs ≤ 5 := by
  simp only [cents]
  split <;> omega

theorem even_tie (x : Int) (h : x % 10 = 5) : cents x % 2 = 0 := by
  simp only [cents]
  split <;> omega

abbrev Shape := List Nat

def mergeAxes : Shape → Shape → Option Shape
  | [], ys => some ys
  | xs, [] => some xs
  | x :: xs, y :: ys => do
    if x ≠ y ∧ x ≠ 1 ∧ y ≠ 1 then none
    let tail ← mergeAxes xs ys
    return (if x = 1 then y else x) :: tail

def broadcast (a b : Shape) := (mergeAxes a.reverse b.reverse).map List.reverse

def normalize (size : Nat) (i : Int) : Option Nat :=
  let j := if i < 0 then i + size else i
  if 0 ≤ j ∧ j < (size : Int) then some j.toNat else none

def offset : Shape → List Int → Option Nat
  | [], [] => some 0
  | d :: ds, i :: is => do
    let j ← normalize d i
    let k ← offset ds is
    return j * ds.prod + k
  | _, _ => none

theorem normalized_bound (d j : Nat) (i : Int) (h : normalize d i = some j) : j < d := by
  unfold normalize at h
  split at h <;> simp_all <;> omega

theorem offset_bound (ds : Shape) (is : List Int) (k : Nat) (h : offset ds is = some k) :
    k < ds.prod := by
  induction ds generalizing is k with
  | nil => cases is <;> simp_all [offset]
  | cons d ds ih =>
    cases is with
    | nil => simp [offset] at h
    | cons i is =>
      cases hn : normalize d i with
      | none => simp [offset, hn] at h
      | some j =>
        cases ho : offset ds is with
        | none => simp [offset, hn, ho] at h
        | some r =>
          simp [offset, hn, ho] at h
          have hr := ih is r ho
          have bound := Nat.mul_le_mul_right ds.prod (normalized_bound d j i hn)
          rw [Nat.succ_mul] at bound
          rw [List.prod_cons]
          omega

theorem zero_axis : broadcast [0, 3] [1, 3] = some [0, 3] := by decide

end ML50.Numeric
