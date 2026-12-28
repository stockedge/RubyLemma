import Std

namespace GenMatcherRecursive

/-! (A) Termination-measure recursion helpers. -/

def sumDown (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => (k + 1) + sumDown k

theorem sumDown_closed_form (n : Nat) : 2 * sumDown n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumDown]
    calc
      2 * (k + 1 + sumDown k) = 2 * (k + 1) + 2 * sumDown k := Nat.mul_add _ _ _
      _ = 2 * (k + 1) + k * (k + 1) := by rw [ih]
      _ = (2 + k) * (k + 1) := (Nat.add_mul 2 k (k + 1)).symm
      _ = (k + 2) * (k + 1) := by rw [Nat.add_comm 2 k]
      _ = (k + 1) * (k + 2) := by rw [Nat.mul_comm]

def stepDown (step : Nat) (n : Nat) : Nat :=
  if h : step > 0 ∧ n > 0 then
    1 + stepDown step (n - step)
  else 0
termination_by n
decreasing_by omega

theorem stepDown_strict_decrease (step n : Nat) (hstep : step > 0) (hn : n > 0) :
    n - step < n := by
  omega

theorem stepDown_terminates (step : Nat) (_hstep : step > 0) (n : Nat) :
    ∃ v, stepDown step n = v :=
  ⟨stepDown step n, rfl⟩

def evalRec (fuel : Nat) (step : Int) (n : Int) : Option Int :=
  match fuel with
  | 0 => if n ≤ 0 then some 0 else none
  | f + 1 =>
      if n ≤ 0 then some 0
      else if step > 0 then evalRec f step (n - step)
      else none

theorem evalRec_nonpos (fuel : Nat) (step : Int) (n : Int) (hn : n ≤ 0) :
    evalRec fuel step n = some 0 := by
  cases fuel <;> simp [evalRec, hn]

theorem evalRec_pos_some (step : Nat) (hpos : step > 0) :
    ∀ k fuel : Nat, k < fuel →
      ∃ v, evalRec fuel (step : Int) (k : Int) = some v := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro fuel hk
    cases fuel with
    | zero => omega
    | succ f =>
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨0, ?_⟩
        have hle : ((0 : Nat) : Int) ≤ 0 := by omega
        exact evalRec_nonpos (f + 1) (step : Int) 0 hle
      · have hkpos : (0 : Int) < (k : Int) := by omega
        have hsteppos : (step : Int) > 0 := by omega
        have hknle : ¬ ((k : Int) ≤ 0) := by omega
        simp only [evalRec, hknle, hsteppos]
        by_cases hle : (k : Int) - (step : Int) ≤ 0
        · exact ⟨0, evalRec_nonpos f (step : Int) _ hle⟩
        · have hkgt : step < k := by omega
          let j := k - step
          have hjltk : j < k := by dsimp [j]; omega
          have hjltf : j < f := by omega
          have hcast : ((j : Nat) : Int) = (k : Int) - (step : Int) := by
            dsimp [j]; omega
          rcases ih j hjltk f hjltf with ⟨v, hv⟩
          refine ⟨v, ?_⟩
          rw [← hcast]
          exact hv

theorem decreasing_rec_terminates (step : Nat) (hpos : step > 0) (n : Int) :
    ∃ v, evalRec (n.toNat + 1) (step : Int) n = some v := by
  by_cases hn : n ≤ 0
  · exact ⟨0, evalRec_nonpos _ (step : Int) n hn⟩
  · have hposn : (0 : Int) < n := by omega
    have hcast : ((n.toNat : Nat) : Int) = n := by omega
    have hlt : n.toNat < n.toNat + 1 := by omega
    rcases evalRec_pos_some step hpos n.toNat (n.toNat + 1) hlt with ⟨v, hv⟩
    refine ⟨v, ?_⟩
    rw [← hcast]
    exact hv

theorem non_decreasing_rec_diverges (n : Int) (hn : n > 0) (step : Int)
    (hstep : step ≤ 0) : ∀ fuel : Nat, evalRec fuel step n = none := by
  intro fuel
  have hnot : ¬ step > 0 := by omega
  cases fuel <;> simp [evalRec, hn, hnot]

def sumDownInt (n : Int) : Nat :=
  if n ≤ 0 then 0 else sumDown n.toNat

theorem sumDownInt_nonpos (n : Int) (hn : n ≤ 0) : sumDownInt n = 0 := by
  simp [sumDownInt, hn]

theorem sumDownInt_closed_form (n : Int) (hn : n > 0) :
    2 * sumDownInt n = n.toNat * (n.toNat + 1) := by
  have hnot : ¬ n ≤ 0 := by omega
  simp [sumDownInt, hnot, sumDown_closed_form]

/-! (B) Compound matchers and pure failure_message non-interference. -/

inductive CompMatcher where
  | leaf (p : Int → Bool)
  | both (a b : CompMatcher)
  | either (a b : CompMatcher)
  | neg (a : CompMatcher)

def evalComp : CompMatcher → Int → Bool
  | .leaf p, x => p x
  | .both a b, x => evalComp a x && evalComp b x
  | .either a b, x => evalComp a x || evalComp b x
  | .neg a, x => !(evalComp a x)

theorem compound_matcher_de_morgan (a b : CompMatcher) (x : Int) :
    evalComp (CompMatcher.neg (CompMatcher.both a b)) x =
        evalComp (CompMatcher.either (CompMatcher.neg a) (CompMatcher.neg b)) x ∧
      evalComp (CompMatcher.neg (CompMatcher.either a b)) x =
        evalComp (CompMatcher.both (CompMatcher.neg a) (CompMatcher.neg b)) x := by
  cases ha : evalComp a x <;> cases hb : evalComp b x <;> simp [evalComp, ha, hb]

abbrev MatcherObj := Int × Int
abbrev MsgFn := MatcherObj → Int → String
abbrev MutHook := MatcherObj → MatcherObj

def runPureFailureMessage (st : MatcherObj) (actual : Int) (msg : MsgFn) : String :=
  msg st actual

def applyMutHook (hook : MutHook) (st : MatcherObj) : MatcherObj :=
  hook st

theorem pure_failure_message_noninterference (st : MatcherObj) (actual : Int)
    (msg : MatcherObj → Int → String) (pred : MatcherObj → Int → Bool) :
    (let _ := msg st actual; st) = st ∧
      (let _ := msg st actual; pred st actual) = pred st actual := by
  exact ⟨rfl, rfl⟩

end GenMatcherRecursive
