
namespace NestedAssign

def sixSum (n i d q l b : Int) : Int :=
  q * (6 * n * i * i + 6 * i * d * n * (n - 1) +
    d * d * n * (n - 1) * (2 * n - 1)) +
  l * (6 * n * i + 3 * d * n * (n - 1)) +
  6 * n * b

theorem quadraticExit
    (keep : Int → Int → Option Bool)
    (step : Int → Int → Option (Int × Int))
    (dist : Int → Int)
    (move q l b : Int)
    (hg : ∀ i a, keep i a = some (decide (0 < dist i)))
    (hs : ∀ i a, step i a = some (i + move, a + (q * i * i + l * i + b)))
    (hd : ∀ i, dist (i + move) = dist i - 1)
    (n : Nat) (i a : Int)
    (h : (dist i).toNat = n) :
    pairRun keep step n i a =
      some (i + (n : Int) * move,
        a + sixSum (n : Int) i move q l b / 6) := by
  have recurrence : ∀ k x,
      sixSum (k + 1) x move q l b =
        sixSum k (x + move) move q l b +
          6 * (q * x * x + l * x + b) := by
    intro k x
    unfold sixSum
    grind
  induction n generalizing i a with
  | zero =>
      have hdist : dist i ≤ 0 := by omega
      simp [pairRun, hg, show Not (0 < dist i) by omega, sixSum]
  | succ n ih =>
      have hdist : 0 < dist i := by omega
      simp [pairRun, hg, hdist, hs]
      rw [ih (i + move) (a + (q * i * i + l * i + b))]
      · rw [recurrence]
        simp only [Int.add_mul, Int.mul_add, Int.one_mul, Prod.mk.injEq,
          Option.some.injEq]
        constructor <;> omega
      · rw [hd]
        omega

theorem squareSumFacts (z : Int) :
    (z * (z - 1) * (2 * z - 1) = 2 * (z * z * z) - 3 * (z * z) + z) ∧
    (3 * z * (z - 1) = 3 * (z * z) - 3 * z) ∧
    (0 < z -> 0 <= z * (z - 1) * (2 * z - 1)) ∧
    (z <= 0 -> z * (z - 1) * (2 * z - 1) <= 0) ∧
    (0 < z -> 0 <= 3 * z * (z - 1)) ∧
    (z = 0 -> z * z = 0 ∧ z * z * z = 0) := by
  refine And.intro (by grind) (And.intro (by grind) ?_)
  have h : 0 <= z * (z - 1) := by
    by_cases hz : 0 < z
    · exact Int.mul_nonneg (by omega) (by omega)
    · have hp := Int.mul_nonneg (show 0 <= -z by omega) (show 0 <= -(z - 1) by omega)
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hp
      exact hp
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  · intro hz; exact Int.mul_nonneg h (by omega)
  · intro hz
    have hp := Int.mul_nonneg h (show 0 <= -(2 * z - 1) by omega)
    rw [Int.mul_neg] at hp
    omega
  · intro hz; exact Int.mul_nonneg (by omega) (by omega)
  · intro hz; simp [hz]

end NestedAssign
