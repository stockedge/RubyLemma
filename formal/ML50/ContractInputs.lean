import ML50.IntegerImport

namespace ML50.ContractInputs

def inputs (u q : Int) : Env := [("unit", .int u), ("qty", .int q)]

def policy : Expr :=
  .bin .add (.bin .mul (.var "unit") (.var "qty")) (.lit (.int 7))

def model : Expr :=
  .bin .add (.bin .mul (.bin .sub (.var "unit") (.lit (.int 2))) (.var "qty"))
    (.lit (.int 3))

private theorem small (p : SemanticProfile) (n : Int) (h : n.natAbs ≤ 2147483647) :
    normalizeInt p n = .ok (.int n) := by
  cases hw : p.intWidth <;> simp [normalizeInt, hw, intBounds] <;>
    split <;> first | rfl | omega

theorem policy_eval (p : SemanticProfile) (u q : Int)
    (hu : u.natAbs ≤ 32767) (hq : q.natAbs ≤ 32767) (fuel : Nat) :
    eval p (fuel + 4) (inputs u q) policy = .ok (.int (u * q + 7)) := by
  have prod : (u * q).natAbs ≤ 32767 * 32767 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hu hq
  have different : "unit" ≠ "qty" := by decide
  simp [policy, inputs, eval, lookupEnv, different, toIntWithProfile,
    small p 7 (by decide), small p (u * q) (by omega), small p (u * q + 7) (by omega)]

theorem model_eval (p : SemanticProfile) (u q : Int)
    (hu : u.natAbs ≤ 32767) (hq : q.natAbs ≤ 32767) (fuel : Nat) :
    eval p (fuel + 4) (inputs u q) model = .ok (.int (u * q - 2 * q + 3)) := by
  have shifted : (u - 2).natAbs ≤ 32769 := by omega
  have prod : ((u - 2) * q).natAbs ≤ 32769 * 32767 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul shifted hq
  have different : "unit" ≠ "qty" := by decide
  rw [← Int.sub_mul]
  simp [model, inputs, eval, lookupEnv, different, toIntWithProfile,
    small p 2 (by decide), small p 3 (by decide), small p (u - 2) (by omega),
    small p ((u - 2) * q) (by omega), small p ((u - 2) * q + 3) (by omega)]

end ML50.ContractInputs
