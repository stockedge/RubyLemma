
namespace NestedAssign

theorem polynomialExit
    (keep : Int → Int → Option Bool)
    (step : Int → Int → Option (Int × Int))
    (dist : Int → Int)
    (move scale : Int)
    (delta primitive : Int → Int)
    (nz : scale ≠ 0)
    (diff : ∀ x, primitive (x + move) - primitive x = scale * delta x)
    (hg : ∀ i a, keep i a = some (decide (0 < dist i)))
    (hs : ∀ i a, step i a = some (i + move, a + delta i))
    (hd : ∀ i, dist (i + move) = dist i - 1)
    (n : Nat) (i a : Int)
    (h : (dist i).toNat = n) :
    pairRun keep step n i a =
      some (i + (n : Int) * move, a + (primitive (i + (n : Int) * move) - primitive i) / scale) := by
  induction n generalizing i a with
  | zero =>
      have hdist : dist i ≤ 0 := by omega
      simp [pairRun, hg, show Not (0 < dist i) by omega]
  | succ n ih =>
      have hdist : 0 < dist i := by omega
      simp [pairRun, hg, hdist, hs]
      rw [ih (i + move) (a + delta i)]
      · have last : i + ((n : Int) + 1) * move = i + move + (n : Int) * move := by
          rw [Int.add_mul, Int.one_mul]; omega
        rw [last]
        have split : primitive (i + move + (n : Int) * move) - primitive i =
            (primitive (i + move + (n : Int) * move) - primitive (i + move)) +
              scale * delta i := by
          rw [← diff i]; omega
        rw [split, Int.add_mul_ediv_left _ _ nz]
        simp only [Prod.mk.injEq, Option.some.injEq]
        exact And.intro trivial (by omega)
      · rw [hd]
        omega

end NestedAssign
