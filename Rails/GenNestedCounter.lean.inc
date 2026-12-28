
namespace NestedAssign

def countRun (keep : Int → Option Bool) (step : Int → Option Int) : Nat → Int → Option Int
  | 0, i =>
      match keep i with
      | some false => some i
      | some true => none
      | none => none
  | fuel + 1, i =>
      match keep i with
      | some false => some i
      | some true =>
          match step i with
          | some next => countRun keep step fuel next
          | none => none
      | none => none

theorem countUp
    (keep : Int → Option Bool)
    (step : Int → Option Int)
    (bound : Int)
    (hg : ∀ i, keep i = some (decide (i < bound)))
    (hs : ∀ i, step i = some (i + 1))
    (fuel : Nat)
    (start : Int)
    (h : bound - start ≤ (fuel : Int)) :
    countRun keep step fuel start = some (max start bound) := by
  induction fuel generalizing start with
  | zero =>
      have hn : Not (start < bound) := by omega
      simp [countRun, hg, hn]
      omega
  | succ fuel ih =>
      by_cases hstart : start < bound
      · simp [countRun, hg, hstart, hs]
        rw [ih (start + 1) (by omega)]
        congr 1 <;> omega
      · simp [countRun, hg, hstart]
        omega

theorem countDown
    (keep : Int → Option Bool)
    (step : Int → Option Int)
    (bound : Int)
    (hg : ∀ i, keep i = some (decide (i > bound)))
    (hs : ∀ i, step i = some (i - 1))
    (fuel : Nat)
    (start : Int)
    (h : start - bound ≤ (fuel : Int)) :
    countRun keep step fuel start = some (min start bound) := by
  induction fuel generalizing start with
  | zero =>
      have hn : Not (bound < start) := by omega
      simp [countRun, hg, hn]
      omega
  | succ fuel ih =>
      by_cases hstart : bound < start
      · simp [countRun, hg, hstart, hs]
        rw [ih (start - 1) (by omega)]
        congr 1 <;> omega
      · simp [countRun, hg, hstart]
        omega

def counterRead (slot : Nat) (state : Option (List (Option Value))) : Option Int := do
  let slots <- state
  let some (.atom value) := (slots[slot]?).join | none
  return value

end NestedAssign
