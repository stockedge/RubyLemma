import ML50.ExtendedIR

namespace ML50.ExtendedIR.DLang

abbrev modulus : Nat := 4294967296
abbrev Word := Fin modulus

inductive Answer where
  | rangeError
  | overflow
  | ok (total : Nat)
  deriving DecidableEq, Repr

def low (n : Nat) : Word := ⟨n % modulus, Nat.mod_lt n (by decide)⟩

def charge (base : Word) : List Word → Answer
  | [] => .ok base.val
  | x :: xs =>
    let next := low (base.val + x.val)
    if next < base then .overflow else charge next xs

def total : List Word → Nat
  | [] => 0
  | x :: xs => x.val + total xs

theorem carry (a b : Word) :
    low (a.val + b.val) < a ↔ modulus ≤ a.val + b.val := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [Fin.lt_def,low,modulus] at *
  omega

theorem charge_correct (base : Word) (xs : List Word) :
    charge base xs = if base.val + total xs < modulus then
      .ok (base.val + total xs) else .overflow := by
  induction xs generalizing base with
  | nil => simp [charge,total,base.isLt]
  | cons x xs ih =>
    simp only [charge,carry,total]
    by_cases h : base.val + x.val < modulus
    · have n : ¬ modulus ≤ base.val + x.val := by omega
      simp only [n, ite_false, ih, low, Nat.mod_eq_of_lt h, Nat.add_assoc]
      rfl
    · have y : modulus ≤ base.val + x.val := by omega
      have z : ¬ base.val + (x.val + total xs) < modulus := by omega
      simp [y,z]

structure Invoice where
  base : Word
  items : List Word

def quote (bill : Invoice) (lo hi : Nat) : Answer :=
  if lo ≤ hi ∧ hi ≤ bill.items.length then
    charge bill.base ((bill.items.drop lo).take (hi-lo))
  else .rangeError

theorem invalid (b : Invoice) (i j : Nat)
    (h : j < i ∨ b.items.length < j) : quote b i j = .rangeError := by
  unfold quote
  split <;> first | rfl | omega

theorem empty (b : Invoice) (i : Nat) (h : i ≤ b.items.length) :
    quote b i i = .ok b.base.val := by simp [quote,h,charge]

theorem successesFit (b : Invoice) (i j n : Nat) (h : quote b i j = .ok n) :
    n < modulus := by
  unfold quote at h
  split at h
  · rw [charge_correct] at h
    split at h <;> simp_all
  · contradiction

def emit : String := String.intercalate "\n" [
  "module invoice;",
  "",
  "struct Invoice {",
  "    uint base;",
  "    const(uint)[] items;",
  "",
  "    uint quote(size_t lo, size_t hi) const @safe {",
  "        if (hi < lo || items.length < hi)",
  "            throw new Exception(\"range\");",
  "        uint amount = base;",
  "        foreach (x; items[lo .. hi]) {",
  "            uint next = amount + x;",
  "            if (amount > next)",
  "                throw new Exception(\"overflow\");",
  "            amount = next;",
  "        }",
  "        return amount;",
  "    }",
  "}"]

end ML50.ExtendedIR.DLang
