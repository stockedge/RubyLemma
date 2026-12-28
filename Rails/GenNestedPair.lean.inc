
namespace NestedAssign

def pairRun (keep : Int → Int → Option Bool)
    (step : Int → Int → Option (Int × Int)) : Nat → Int → Int → Option (Int × Int)
  | 0, i, a =>
      match keep i a with
      | some false => some (i, a)
      | some true => none
      | none => none
  | fuel + 1, i, a =>
      match keep i a with
      | some false => some (i, a)
      | some true =>
          match step i a with
          | some (nextI, nextA) => pairRun keep step fuel nextI nextA
          | none => none
      | none => none

theorem pairExit
    (keep : Int → Int → Option Bool)
    (step : Int → Int → Option (Int × Int))
    (dist : Int → Int)
    (move add : Int)
    (hg : ∀ i a, keep i a = some (decide (0 < dist i)))
    (hs : ∀ i a, step i a = some (i + move, a + add))
    (hd : ∀ i, dist (i + move) = dist i - 1)
    (n : Nat) (i a : Int)
    (h : (dist i).toNat = n) :
    pairRun keep step n i a =
      some (i + (n : Int) * move, a + (n : Int) * add) := by
  induction n generalizing i a with
  | zero =>
      have hdist : dist i ≤ 0 := by omega
      simp [pairRun, hg, show Not (0 < dist i) by omega]
  | succ n ih =>
      have hdist : 0 < dist i := by omega
      simp [pairRun, hg, hdist, hs]
      rw [ih (i + move) (a + add)]
      · congr 1 <;> simp [Int.add_mul, Int.add_assoc, Int.add_comm] <;> omega
      · rw [hd]
        omega

end NestedAssign
