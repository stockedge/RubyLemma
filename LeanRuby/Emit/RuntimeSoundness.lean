import Lean

/-!
# Runtime arithmetic, guard, and array model soundness

This module defines pure Lean models of the arithmetic and boundary-guard helpers in
`LeanRuby/Emit/lean_runtime.rb`, and states the elementary properties needed to relate
those Ruby formulas to Lean's total `Nat` operators and Euclidean `Int` operators.

Scope and honesty of the claims here:

* `natDiv` and `natMod` model `LeanRuntime.nat_div` and `nat_mod`, including `b = 0`.
* `intEdiv` and `intEmod` model `LeanRuntime.int_ediv` and `int_emod`, written in Ruby's
  floor-division shape; the theorems below check the Euclidean identities and bounds
  for those models on all `Int` inputs (with `intEdiv 0`/`intEmod 0` totalized).
* `maxZeroSub` models the emitted Ruby `[a - b, 0].max` for `Nat` subtraction.
* `natGuard` models the acceptance predicate of `nat!`: non-negative integers are
  accepted, negative integers are rejected. `intGuard` and `boolGuard` model the
  acceptance of `int!` and `bool!` at the value-type level (the Ruby runtime separately
  checks the Ruby class).
* `optionGuard` models `option!`: `nil` maps to `some none`, while a present option's
  element is checked by the supplied element guard. `listGuard` models element-wise
  validation of a Lean `List` (as guarded by `array!` in recursive ADT guards).
  `utf8StringGuard` models the acceptance predicate of `str!`: it abstracts the UTF-8
  validity/encoding check and the `MAX_INPUT_SIZE` boundary check performed by
  `LeanRuntime.str!`.
* These are models of the Ruby helper formulas, not proofs about the Ruby VM or the
  emitted program; differential CRuby tests cover the concrete Ruby execution.
-/

namespace LeanRuby.Emit.RuntimeSoundness

/-- `LeanRuntime.nat_div`: total `Nat` division, with `b = 0` returning `0`. -/
def natDiv (a b : Nat) : Nat :=
  if b = 0 then 0 else a / b

/-- `LeanRuntime.nat_mod`: total `Nat` modulo, with `b = 0` returning `a`. -/
def natMod (a b : Nat) : Nat :=
  if b = 0 then a else a % b

/-- `LeanRuntime.int_ediv`: Ruby floor division on the positive divisor, then adjusted for
negative divisors to match Euclidean `Int` division, with `b = 0` returning `0`. -/
def intEdiv (a b : Int) : Int :=
  if b = 0 then 0
  else if 0 < b then a / b
  else -(a / (-b))

/-- `LeanRuntime.int_emod`: Ruby modulo by `b.abs`, with `b = 0` returning `a`. -/
def intEmod (a b : Int) : Int :=
  if b = 0 then a else a % Int.ofNat b.natAbs

/-- The Ruby expression `[a - b, 0].max` for `Nat` subtraction. -/
def maxZeroSub (a b : Nat) : Int :=
  max ((a : Int) - (b : Int)) 0

/-- `nat!` acceptance for a Lean `Int` value: accepts `x ≥ 0` as `x.toNat`. -/
def natGuard (x : Int) : Option Nat :=
  if 0 ≤ x then some x.toNat else none

/-- `int!` accepts every Integer / `Int` value at the value-type level. -/
def intGuard (x : Int) : Option Int := some x

/-- `bool!` accepts every `Bool` value at the value-type level. -/
def boolGuard (b : Bool) : Option Bool := some b

theorem natDiv_zero_total (a : Nat) : natDiv a 0 = 0 := by
  simp [natDiv]

#print axioms natDiv_zero_total

theorem natMod_zero_total (a : Nat) : natMod a 0 = a := by
  simp [natMod]

#print axioms natMod_zero_total

/-- Total `Nat` division and modulo emitted by the runtime reconstruct the dividend,
including at `b = 0`. -/
theorem natDiv_mod_identity (a b : Nat) :
    b * natDiv a b + natMod a b = a := by
  by_cases hb : b = 0
  · subst hb
    simp [natDiv, natMod]
  · simp only [natDiv, natMod, ite_eq_right hb]
    exact Nat.div_add_mod a b

#print axioms natDiv_mod_identity

theorem natMod_lt_of_pos (a b : Nat) (hb : 0 < b) : natMod a b < b := by
  have hbne : b ≠ 0 := by omega
  simp only [natMod, ite_eq_right hbne]
  exact Nat.mod_lt a hb

#print axioms natMod_lt_of_pos

theorem intEdiv_zero_total (a : Int) : intEdiv a 0 = 0 := by
  simp [intEdiv]

#print axioms intEdiv_zero_total

theorem intEmod_zero_total (a : Int) : intEmod a 0 = a := by
  simp [intEmod]

#print axioms intEmod_zero_total

/-- The runtime's Ruby-shaped `int_ediv` and `int_emod` formulas satisfy the Euclidean
division identity on all integer inputs, including zero divisors. -/
theorem intEdiv_emod_identity (a b : Int) :
    b * intEdiv a b + intEmod a b = a := by
  by_cases hb0 : b = 0
  · subst hb0
    simp [intEdiv, intEmod]
  · by_cases hbpos : 0 < b
    · have hnat : Int.ofNat b.natAbs = b :=
        Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hbpos)
      have hediv : intEdiv a b = a / b := by
        simp [intEdiv, hb0, hbpos]
      have hemd : intEmod a b = a % Int.ofNat b.natAbs := by
        simp [intEmod, hb0]
      rw [hediv, hemd, hnat]
      exact Int.mul_ediv_add_emod a b
    · have hneg : b < 0 := by omega
      have hnat : Int.ofNat b.natAbs = -b :=
        Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hneg)
      have hediv : intEdiv a b = -(a / (-b)) := by
        simp [intEdiv, hb0, hbpos]
      have hemd : intEmod a b = a % Int.ofNat b.natAbs := by
        simp [intEmod, hb0]
      have hscale : b * intEdiv a b = (-b) * (a / (-b)) := by
        rw [hediv, Int.mul_neg, Int.neg_mul]
      rw [hscale, hemd, hnat]
      exact Int.mul_ediv_add_emod a (-b)

#print axioms intEdiv_emod_identity

theorem intEmod_nonneg (a b : Int) (hb : b ≠ 0) : 0 ≤ intEmod a b := by
  have hposNat : 0 < b.natAbs := Int.natAbs_pos.mpr hb
  have hpos : (Int.ofNat b.natAbs) ≠ 0 :=
    Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hposNat)
  simp only [intEmod, ite_eq_right hb]
  exact Int.emod_nonneg a hpos

#print axioms intEmod_nonneg

theorem intEmod_lt_natAbs (a b : Int) (hb : b ≠ 0) :
    intEmod a b < Int.ofNat b.natAbs := by
  have hposNat : 0 < b.natAbs := Int.natAbs_pos.mpr hb
  have hpos : 0 < (Int.ofNat b.natAbs) := Int.ofNat_lt.mpr hposNat
  simp only [intEmod, ite_eq_right hb]
  exact Int.emod_lt_of_pos a hpos

#print axioms intEmod_lt_natAbs

/-- `[a - b, 0].max` on integers equals Lean's saturating `Nat` subtraction promoted back
to `Int`. -/
theorem maxZeroSub_eq_natSub (a b : Nat) :
    max ((a : Int) - (b : Int)) 0 = Int.ofNat (a - b) := by
  rw [Int.max_def]
  by_cases h : (a : Int) - (b : Int) ≤ 0
  · rw [ite_eq_left h]
    have hle : a ≤ b := by omega
    simp [Nat.sub_eq_zero_of_le hle]
  · rw [ite_eq_right h]
    have hlt : b < a := by omega
    have hsub : ((a - b : Nat) : Int) + (b : Int) = (a : Int) := by
      rw [← Int.natCast_add, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
    have hEq : (a : Int) - (b : Int) = ((a - b : Nat) : Int) := by omega
    exact hEq

#print axioms maxZeroSub_eq_natSub

theorem natGuard_accepts_nonneg (x : Int) (h : 0 ≤ x) :
    natGuard x = some x.toNat := by
  simp [natGuard, h]

#print axioms natGuard_accepts_nonneg

theorem natGuard_rejects_negative (x : Int) (h : x < 0) :
    natGuard x = none := by
  have hnot : ¬ 0 ≤ x := by omega
  simp [natGuard, hnot]

#print axioms natGuard_rejects_negative

/-- `option!` acceptance for a nullable option value: `nil` becomes `some none`, and a
present option's element is checked by `elemGuard` before being rewrapped with `some`. -/
def optionGuard {α β : Type} (elemGuard : α → Option β) : Option α → Option (Option β)
  | none => some none
  | some a => (elemGuard a).map some

/-- Element-wise `array!` / Lean `List` acceptance: every element is checked by `elemGuard`,
preserving order and rejecting the whole list as soon as any element fails. -/
def listGuard {α β : Type} (elemGuard : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: as =>
    match elemGuard a, listGuard elemGuard as with
    | some b, some bs => some (b :: bs)
    | _, _ => none

/-- Boundary predicate abstracting `LeanRuntime.str!`: a string is accepted exactly when
the UTF-8 validity/encoding check (`validUtf8`) and the `MAX_INPUT_SIZE` boundary check
(`withinLimit`) both pass. This is a pure model of those runtime predicates, not a proof
of Ruby's encoding implementation. -/
def utf8StringGuard (validUtf8 : Bool) (withinLimit : Bool) (s : String) : Option String :=
  if validUtf8 && withinLimit then some s else none

theorem optionGuard_none {α β : Type} (elemGuard : α → Option β) :
    optionGuard elemGuard none = some none := by
  rfl

#print axioms optionGuard_none

theorem optionGuard_some_iff {α β : Type} (elemGuard : α → Option β)
    (a : α) (b : β) :
    optionGuard elemGuard (some a) = some (some b) ↔ elemGuard a = some b := by
  cases h : elemGuard a <;> simp [optionGuard, h]

#print axioms optionGuard_some_iff

theorem listGuard_nil {α β : Type} (elemGuard : α → Option β) :
    listGuard elemGuard [] = some [] := by
  rfl

#print axioms listGuard_nil

theorem listGuard_cons_some_iff {α β : Type} (elemGuard : α → Option β)
    (a : α) (as : List α) (bs : List β) :
    listGuard elemGuard (a :: as) = some bs ↔
      ∃ b rest, elemGuard a = some b ∧ listGuard elemGuard as = some rest ∧
        bs = b :: rest := by
  cases hhead : elemGuard a with
  | none => simp [listGuard, hhead]
  | some b =>
    cases htail : listGuard elemGuard as with
    | none => simp [listGuard, hhead, htail]
    | some rest =>
      simp [listGuard, hhead, htail]
      exact ⟨fun h => h.symm, fun h => h.symm⟩

#print axioms listGuard_cons_some_iff

theorem listGuard_rejects_bad_head {α β : Type} (elemGuard : α → Option β)
    (a : α) (as : List α) (h : elemGuard a = none) :
    listGuard elemGuard (a :: as) = none := by
  simp [listGuard, h]

#print axioms listGuard_rejects_bad_head

theorem utf8StringGuard_accepts_valid (s : String) (validUtf8 withinLimit : Bool)
    (hv : validUtf8 = true) (hl : withinLimit = true) :
    utf8StringGuard validUtf8 withinLimit s = some s := by
  simp [utf8StringGuard, hv, hl]

#print axioms utf8StringGuard_accepts_valid

theorem utf8StringGuard_rejects_invalid (s : String) (validUtf8 withinLimit : Bool)
    (h : validUtf8 = false ∨ withinLimit = false) :
    utf8StringGuard validUtf8 withinLimit s = none := by
  rcases h with h | h <;> simp [utf8StringGuard, h]

#print axioms utf8StringGuard_rejects_invalid

theorem intEdiv_zero_dividend (b : Int) : intEdiv 0 b = 0 := by
  by_cases hb0 : b = 0
  · subst hb0
    simp [intEdiv]
  · by_cases hpos : 0 < b
    · simp [intEdiv, hb0, hpos]
    · simp [intEdiv, hb0, hpos]

#print axioms intEdiv_zero_dividend

theorem intEmod_zero_dividend (b : Int) : intEmod 0 b = 0 := by
  by_cases hb0 : b = 0
  · simp [intEmod, hb0]
  · simp [intEmod, hb0]

#print axioms intEmod_zero_dividend

theorem intEdiv_neg_divisor (a b : Int) (h : b < 0) :
    intEdiv a b = -(a / (-b)) := by
  have hb0 : b ≠ 0 := by omega
  have hpos : ¬ 0 < b := by omega
  simp [intEdiv, hb0, hpos]

#print axioms intEdiv_neg_divisor

end LeanRuby.Emit.RuntimeSoundness
