
namespace NestedAssign

private theorem triangular_succ (n : Int) :
    ((n + 1) * (n + 1) - (n + 1)) / 2 = (n * n - n) / 2 + n := by
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

theorem seriesBounds (n : Int) :
    (0 < n -> 0 <= n * n - n) ∧ (n = 1 -> n * n = 1) := by
  constructor
  · intro h
    have hn := Int.mul_nonneg (show 0 <= n by omega) (show 0 <= n - 1 by omega)
    rw [Int.mul_sub, Int.mul_one] at hn
    exact hn
  · intro h
    rw [h, Int.one_mul]

theorem seriesExit
    (keep : Int → Int → Option Bool)
    (step : Int → Int → Option (Int × Int))
    (dist : Int → Int)
    (move offset sign : Int)
    (hg : ∀ i a, keep i a = some (decide (0 < dist i)))
    (hs : ∀ i a, step i a = some (i + move, a + sign * (i + offset)))
    (hd : ∀ i, dist (i + move) = dist i - 1)
    (n : Nat) (i a : Int)
    (h : (dist i).toNat = n) :
    pairRun keep step n i a =
      some (i + (n : Int) * move,
        a + sign * ((n : Int) * (i + offset) +
          (((n : Int) * (n : Int) - (n : Int)) / 2) * move)) := by
  induction n generalizing i a with
  | zero =>
      have hdist : dist i ≤ 0 := by omega
      simp [pairRun, hg, show Not (0 < dist i) by omega]
  | succ n ih =>
      have hdist : 0 < dist i := by omega
      simp [pairRun, hg, hdist, hs]
      rw [ih (i + move) (a + sign * (i + offset))]
      · rw [triangular_succ]
        simp only [Int.add_mul, Int.mul_add, Int.one_mul, Prod.mk.injEq, Option.some.injEq]
        constructor <;> omega
      · rw [hd]
        omega

theorem affineSeriesExit
    (keep : Int → Int → Option Bool)
    (step : Int → Int → Option (Int × Int))
    (dist : Int → Int)
    (move slope bias : Int)
    (hg : ∀ i a, keep i a = some (decide (0 < dist i)))
    (hs : ∀ i a, step i a = some (i + move, a + (slope * i + bias)))
    (hd : ∀ i, dist (i + move) = dist i - 1)
    (n : Nat) (i a : Int)
    (h : (dist i).toNat = n) :
    pairRun keep step n i a =
      some (i + (n : Int) * move,
        a + (slope * ((n : Int) * i +
          (((n : Int) * (n : Int) - (n : Int)) / 2) * move) +
          (n : Int) * bias)) := by
  induction n generalizing i a with
  | zero =>
      have hdist : dist i ≤ 0 := by omega
      simp [pairRun, hg, show Not (0 < dist i) by omega]
  | succ n ih =>
      have hdist : 0 < dist i := by omega
      simp [pairRun, hg, hdist, hs]
      rw [ih (i + move) (a + (slope * i + bias))]
      · rw [triangular_succ]
        simp only [Int.add_mul, Int.mul_add, Int.one_mul, Prod.mk.injEq, Option.some.injEq]
        constructor <;> omega
      · rw [hd]
        omega

end NestedAssign
