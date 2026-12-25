import ML50.JavaPolicy

namespace ML50.ExtendedIR.CSharpPayroll

structure Plan where
  fallback : Nat
  digits : Nat
  checkedStep : Nat
  uncheckedStep : Nat
  deriving DecidableEq

def checkedPlan : Plan := ⟨0, 2, 1, 1⟩

def first (fallback : Int) : List (Option Int) → Int
  | [] => fallback
  | none :: rest => first fallback rest
  | some x :: _ => x

def roundEven (quantum x : Int) : Int :=
  let q := x / quantum
  let r := x % quantum
  if 2*r < quantum ∨ (2*r = quantum ∧ q % 2 = 0) then q else q + 1

inductive Result where
  | missing | overflow | pay (cents revision : Int)
  deriving DecidableEq

def run (p : Plan) (gross : Option Int) (adjustments : List (Option Int))
    (revision : Int) (strict : Bool) : Result :=
  match gross with
  | none => .missing
  | some g =>
    let net := roundEven (1000 / (10 ^ p.digits)) (g + first (1000 * p.fallback) adjustments)
    let n := revision + (if strict then p.checkedStep else p.uncheckedStep : Nat)
    if strict && decide (n > 2147483647) then .overflow
    else .pay net (JavaPolicy.wrap 2147483648 n)

theorem first_in_order (fallback x : Int) (rest : List (Option Int)) (k : Nat) :
    first fallback (List.replicate k none ++ some x :: rest) = x := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ, first] using ih

theorem closest_cent (x : Int) :
    -5 ≤ 10 * roundEven 10 x - x ∧ 10 * roundEven 10 x - x ≤ 5 := by
  simp only [roundEven]
  split <;> omega

theorem even_midpoint (x : Int) (tie : x % 10 = 5) : roundEven 10 x % 2 = 0 := by
  simp only [roundEven]
  split <;> omega

theorem missing_first (xs : List (Option Int)) (r : Int) (strict : Bool) :
    run checkedPlan none xs r strict = .missing := by rfl

theorem checked_limit (g : Int) (xs : List (Option Int)) :
    run checkedPlan (some g) xs 2147483647 true = .overflow := by rfl

theorem unchecked_limit (g : Int) (xs : List (Option Int)) :
    run checkedPlan (some g) xs 2147483647 false =
      .pay (roundEven 10 (g + first 0 xs)) (-2147483648) := by
  have hw : JavaPolicy.wrap 2147483648 2147483648 = -2147483648 := by decide +kernel
  simp [run, checkedPlan, hw]

theorem payroll_correct (g r : Int) (xs : List (Option Int)) (strict : Bool)
    (lo : -2147483648 ≤ r) (hi : r < 2147483647) :
    run checkedPlan (some g) xs r strict = .pay (roundEven 10 (g + first 0 xs)) (r+1) := by
  have no : ¬ (r + 1 > 2147483647) := by omega
  cases strict <;> simp [run, checkedPlan, no, JavaPolicy.wrap_identity 2147483648 (r+1) (by omega) (by omega)]

def emit (p : Plan) (_ : p = checkedPlan) : String :=
  "using System;\nusing System.Linq;\npublic static class Payroll {\n" ++
  "    public static (decimal, int)? Pay(decimal? gross, decimal?[] adjustments, int revision, bool strict) {\n" ++
  "        if (!gross.HasValue) return null;\n" ++
  "        decimal first = adjustments.FirstOrDefault(a => a.HasValue) ?? " ++ toString p.fallback ++ "m;\n" ++
  "        decimal net = decimal.Round(gross.Value + first, " ++ toString p.digits ++ ", MidpointRounding.ToEven);\n" ++
  "        int next = strict ? checked(revision + " ++ toString p.checkedStep ++ ") : unchecked(revision + " ++
  toString p.uncheckedStep ++ ");\n        return (net, next);\n    }\n" ++
  "    static bool Valid(decimal? x) => x == null || (x >= -1000000000000000m && x <= 1000000000000000m && decimal.Round(x.Value, 3) == x);\n" ++
  "    public static (decimal, int)? Guarded(decimal? gross, decimal?[] adjustments, long r, int s) {\n" ++
  "        if (r < int.MinValue || r > int.MaxValue || s < 0 || s > 1 || !Valid(gross) || adjustments == null || !adjustments.All(Valid))\n" ++
  "            throw new ArgumentOutOfRangeException();\n" ++
  "        return Pay(gross, adjustments, (int)r, s == 1);\n    }\n}\n"

end ML50.ExtendedIR.CSharpPayroll
