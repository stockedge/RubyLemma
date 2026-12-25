namespace Rails.Gen04

theorem add_sub_cancel (a b : Int) : a + b - b = a := by omega

theorem mul_add_distrib (a b c : Int) : a * (b + c) = a * b + a * c := Int.mul_add a b c

/-- Floor division and modulo satisfy the Euclidean decomposition for every Int. -/
theorem fdiv_fmod_roundtrip (a b : Int) : b * Int.fdiv a b + Int.fmod a b = a :=
  Int.mul_fdiv_add_fmod a b

theorem fdiv_negative_dividend : Int.fdiv (-11) 10 = -2 := by decide

theorem fdiv_negative_divisor : Int.fdiv 11 (-10) = -2 := by decide

/-- Lean Euclidean division differs from Ruby floor division for negative divisors. -/
theorem tdiv_negative_divisor_differs :
    (11 : Int) / (-10) = -1 ∧ Int.fdiv 11 (-10) = -2 := by decide

theorem fmod_negative_divisor : Int.fmod 11 (-10) = -9 := by decide

/-- Lean returns 0 for division by zero; Ruby raises ZeroDivisionError instead. -/
theorem fdiv_zero_lean_value : Int.fdiv 11 0 = 0 := by decide

/-- Lean clamps negative Int to Nat 0; Gen04 never converts negative inputs implicitly. -/
theorem toNat_negative_clamps : Int.toNat (-1) = 0 := by decide

theorem eq_decide_iff (a b : Int) : decide (a = b) = true ↔ a = b := by simp

theorem lt_decide_iff (a b : Int) : decide (a < b) = true ↔ a < b := by simp

theorem le_decide_iff (a b : Int) : decide (a ≤ b) = true ↔ a ≤ b := by simp

theorem bool_not_iff (a : Bool) : (!a) = true ↔ a = false := by
  cases a <;> simp

theorem bool_and_iff (a b : Bool) : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> simp

theorem bool_or_iff (a b : Bool) : (a || b) = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> simp

end Rails.Gen04
