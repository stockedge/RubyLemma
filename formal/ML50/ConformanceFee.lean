import ML50.Core

namespace ML50.ConformanceFee

/-- Integer observation used by the unit/qty conformance corpus. This
    projection identifies both signs of zero. It is not a binary64 model. -/
def charge (u q : Int) : Int :=
  if u ≤ 100 ∧ q ≤ 50 then u * q else 0

def program : Expr :=
  .ite (.bin .and (.bin .le (.var "unit") (.lit (.int 100)))
                  (.bin .le (.var "qty") (.lit (.int 50))))
       (.bin .mul (.var "unit") (.var "qty")) (.lit (.int 0))

def inputs (u q : Int) : Env := [("unit", .int u), ("qty", .int q)]

private theorem small (p : SemanticProfile) (n : Int) (h : n.natAbs ≤ 1073676289) :
    normalizeInt p n = .ok (.int n) := by
  cases hw : p.intWidth <;> simp [normalizeInt, hw, intBounds] <;>
    split <;> first | rfl | omega

private theorem truth (m : TruthinessMode) (b : Bool) :
    isTruthy m (.bool b) = some b := by cases m <;> rfl

/-- Every legal replay input, including both negative operands and zero.
    The product fits even the narrowest checked profile. -/
theorem preserves (p : SemanticProfile) (u q : Int)
    (hu : u.natAbs ≤ 32767) (hq : q.natAbs ≤ 32767) (fuel : Nat) :
    eval p (fuel + 4) (inputs u q) program = .ok (.int (charge u q)) := by
  have product : (u * q).natAbs ≤ 1073676289 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hu hq
  have different : "unit" ≠ "qty" := by decide
  by_cases a : u ≤ 100 <;> by_cases b : q ≤ 50 <;>
    simp [program, inputs, eval, lookupEnv, different, toIntWithProfile, truth, logicalResult,
      small p 100 (by decide), small p 50 (by decide), small p 0 (by decide),
      small p _ product, charge, a, b]

/-- Recover the zero sign for a conditional selecting a product of two
    integer inputs or a literal. Other result forms are outside this fragment. -/
def zeroSign (p : SemanticProfile) (env : Env) (fuel : Nat) : Expr → Option Bool
  | .lit (.int _) => some false
  | .bin .mul (.var l) (.var r) =>
    match eval p fuel env (.var l), eval p fuel env (.var r) with
    | .ok (.int a), .ok (.int b) =>
      some (decide (a * b = 0) && xor (decide (a < 0)) (decide (b < 0)))
    | _, _ => none
  | .ite c t f =>
    match eval p fuel env c with
    | .ok (.bool true) => zeroSign p env fuel t
    | .ok (.bool false) => zeroSign p env fuel f
    | _ => none
  | _ => none

def signedCharge (u q : Int) : Outcome × Option Bool :=
  (.ok (.int (charge u q)), some (decide ((u = 0 ∧ q < 0) ∨ (q = 0 ∧ u < 0))))

def observe (p : SemanticProfile) (fuel : Nat) (env : Env) (e : Expr) :=
  (eval p fuel env e, zeroSign p env fuel e)

theorem signed_preserves (p : SemanticProfile) (u q : Int)
    (hu : u.natAbs ≤ 32767) (hq : q.natAbs ≤ 32767) (fuel : Nat) :
    observe p (fuel + 4) (inputs u q) program = signedCharge u q := by
  have different : "unit" ≠ "qty" := by decide
  unfold observe signedCharge
  rw [preserves p u q hu hq]
  by_cases a : u ≤ 100 <;> by_cases b : q ≤ 50 <;>
    simp [program, inputs, zeroSign, eval, lookupEnv, different, toIntWithProfile, truth, logicalResult,
      small p 100 (by decide), small p 50 (by decide), a, b, Int.mul_eq_zero] <;>
    try omega
  by_cases x : u = 0 <;> by_cases y : q = 0 <;> simp [x, y]

end ML50.ConformanceFee
