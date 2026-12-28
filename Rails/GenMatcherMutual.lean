import Std

namespace GenMatcherMutual

/-! (A) Mutual recursion termination and non-decreasing divergence. -/

mutual
  def evenFuel : Nat → Int → Option Bool
    | 0, n => if n ≤ 0 then some true else none
    | f + 1, n =>
        if n ≤ 0 then some true
        else oddFuel f (n - 1)

  def oddFuel : Nat → Int → Option Bool
    | 0, n => if n ≤ 0 then some false else none
    | f + 1, n =>
        if n ≤ 0 then some false
        else evenFuel f (n - 1)
end

theorem evenFuel_nonpos (fuel : Nat) (n : Int) (hn : n ≤ 0) :
    evenFuel fuel n = some true := by
  cases fuel <;> simp [evenFuel, hn]

theorem oddFuel_nonpos (fuel : Nat) (n : Int) (hn : n ≤ 0) :
    oddFuel fuel n = some false := by
  cases fuel <;> simp [oddFuel, hn]

theorem parity_step_even (k : Nat) (hk : 0 < k) :
    decide ((k - 1) % 2 = 1) = decide (k % 2 = 0) := by
  have hk' : k = (k - 1) + 1 := by omega
  have h2 : k % 2 = ((k - 1) + 1) % 2 := congrArg (fun x => x % 2) hk'
  rw [h2]
  have hmod : (k - 1) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hcases : (k - 1) % 2 = 0 ∨ (k - 1) % 2 = 1 := by omega
  rcases hcases with h0 | h1
  · simp [Nat.add_mod, h0]
  · simp [Nat.add_mod, h1]

theorem parity_step_odd (k : Nat) (hk : 0 < k) :
    decide ((k - 1) % 2 = 0) = decide (k % 2 = 1) := by
  have hk' : k = (k - 1) + 1 := by omega
  have h2 : k % 2 = ((k - 1) + 1) % 2 := congrArg (fun x => x % 2) hk'
  rw [h2]
  have hmod : (k - 1) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hcases : (k - 1) % 2 = 0 ∨ (k - 1) % 2 = 1 := by omega
  rcases hcases with h0 | h1
  · simp [Nat.add_mod, h0]
  · simp [Nat.add_mod, h1]

theorem mutual_pos (k : Nat) :
    ∀ fuel : Nat, k < fuel →
      evenFuel fuel (k : Int) = some (decide (k % 2 = 0)) ∧
        oddFuel fuel (k : Int) = some (decide (k % 2 = 1)) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro fuel hk
    cases fuel with
    | zero => omega
    | succ f =>
      by_cases hk0 : k = 0
      · subst hk0
        constructor
        · simp [evenFuel]
        · simp [oddFuel]
      · have hkpos : 0 < k := by omega
        have hkint : ¬ ((k : Int) ≤ 0) := by omega
        have hsub : ((k : Int) - 1) = ((k - 1 : Nat) : Int) := by omega
        have hlt : k - 1 < k := by omega
        rcases ih (k - 1) hlt f (by omega) with ⟨he, ho⟩
        constructor
        · simp only [evenFuel, hkint, ite_false]
          rw [hsub]
          rw [ho]
          rw [parity_step_even k hkpos]
        · simp only [oddFuel, hkint, ite_false]
          rw [hsub]
          rw [he]
          rw [parity_step_odd k hkpos]

theorem mutual_rec_terminates (n : Int) :
    ∃ v, evenFuel (n.toNat + 1) n = some v ∧
      v = (if n ≤ 0 then true else decide (n.toNat % 2 = 0)) := by
  by_cases hn : n ≤ 0
  · refine ⟨true, ?_, ?_⟩
    · exact evenFuel_nonpos (n.toNat + 1) n hn
    · simp [hn]
  · have hpos : (0 : Int) < n := by omega
    have hcast : ((n.toNat : Nat) : Int) = n := by omega
    have hlt : n.toNat < n.toNat + 1 := by omega
    rcases mutual_pos n.toNat (n.toNat + 1) hlt with ⟨he, _⟩
    refine ⟨decide (n.toNat % 2 = 0), ?_, ?_⟩
    · rw [← hcast]
      exact he
    · simp [hn]

mutual
  def badEvenFuel : Nat → Int → Option Bool
    | 0, _ => none
    | f + 1, n =>
        if n ≤ 0 then some true
        else badOddFuel f (n + 1)

  def badOddFuel : Nat → Int → Option Bool
    | 0, _ => none
    | f + 1, n =>
        if n ≤ 0 then some false
        else badEvenFuel f (n + 1)
end

theorem bad_mutual_diverges (fuel : Nat) :
    ∀ n : Int, 0 < n →
      badEvenFuel fuel n = none ∧ badOddFuel fuel n = none := by
  induction fuel with
  | zero => intro n _; simp [badEvenFuel, badOddFuel]
  | succ f ih =>
    intro n hn
    have hpos : ¬ n ≤ 0 := by omega
    have hnext : 0 < n + 1 := by omega
    simp only [badEvenFuel, badOddFuel, hpos, ite_false]
    rcases ih (n + 1) hnext with ⟨he, ho⟩
    exact ⟨ho, he⟩

theorem non_decreasing_mutual_diverges (k : Nat) (hk : 0 < k) :
    ∀ fuel : Nat,
      badEvenFuel fuel (k : Int) = none ∧ badOddFuel fuel (k : Int) = none := by
  intro fuel
  exact bad_mutual_diverges fuel (k : Int) (by omega)

/-! (B) Compound Boolean algebra and description hook purity. -/

inductive CompoundMatcher where
  | leaf (p : Int → Bool)
  | conj (a b : CompoundMatcher)
  | disj (a b : CompoundMatcher)
  | neg (a : CompoundMatcher)

def evalCompound : CompoundMatcher → Int → Bool
  | .leaf p, x => p x
  | .conj a b, x => evalCompound a x && evalCompound b x
  | .disj a b, x => evalCompound a x || evalCompound b x
  | .neg a, x => !(evalCompound a x)

theorem compound_and_or_distributive (P Q R : Bool) :
    (P && (Q || R)) = ((P && Q) || (P && R)) ∧
      (P || (Q && R)) = ((P || Q) && (P || R)) := by
  cases P <;> cases Q <;> cases R <;> exact ⟨rfl, rfl⟩

theorem compound_nested_distributive (P Q R : CompoundMatcher) (x : Int) :
    evalCompound (.conj P (.disj Q R)) x =
        evalCompound (.disj (.conj P Q) (.conj P R)) x ∧
      evalCompound (.disj P (.conj Q R)) x =
        evalCompound (.conj (.disj P Q) (.disj P R)) x := by
  cases hp : evalCompound P x <;> cases hq : evalCompound Q x <;>
    cases hr : evalCompound R x <;> simp [evalCompound, hp, hq, hr]

theorem compound_negation_involutive (P Q : Bool) :
    ((!(!P)) = P) ∧
      ((!(P && Q)) = ((!P) || (!Q))) ∧
      ((!(P || Q)) = ((!P) && (!Q))) := by
  cases P <;> cases Q <;> simp

theorem compound_nested_negation_involutive (P Q : CompoundMatcher) (x : Int) :
    evalCompound (.neg (.neg P)) x = evalCompound P x ∧
      evalCompound (.neg (.conj P Q)) x =
        evalCompound (.disj (.neg P) (.neg Q)) x ∧
      evalCompound (.neg (.disj P Q)) x =
        evalCompound (.conj (.neg P) (.neg Q)) x := by
  cases hp : evalCompound P x <;> cases hq : evalCompound Q x <;>
    simp [evalCompound, hp, hq]

abbrev MatcherState := Int × Int
abbrev HookFn := MatcherState → String

theorem description_hook_noninterference (st : MatcherState) (actual : Int)
    (description : HookFn) (failureMessageWhenNegated : HookFn)
    (verdict : MatcherState → Int → Bool) :
    (let _ := description st; st) = st ∧
      (let _ := failureMessageWhenNegated st; st) = st ∧
      (let _ := description st
       let _ := failureMessageWhenNegated st
       verdict st actual) = verdict st actual := by
  exact ⟨rfl, rfl, rfl⟩

/-! (C) Diagonalization: no total decider for arbitrary matcher predicates. -/

theorem no_total_halting_decider_for_matchers (D : Nat → Nat → Bool) :
    ∃ P : Nat → Nat → Bool, ∀ i : Nat, P i i ≠ D i i := by
  refine ⟨fun _ i => !(D i i), ?_⟩
  intro i
  cases h : D i i <;> simp [h]

theorem no_universal_matcher_decider :
    ¬ ∃ D : Nat → Nat → Bool,
        ∀ (P : Nat → Nat → Bool) (i : Nat), D i i = P i i := by
  intro h
  rcases h with ⟨D, hD⟩
  have hdiag := hD (fun _ i => !(D i i)) 0
  cases h : D 0 0 <;> simp [h] at hdiag

end GenMatcherMutual
