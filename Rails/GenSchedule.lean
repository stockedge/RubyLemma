import Std

namespace GenSchedule

inductive Reachable (succ : Nat → List Nat) (init : Nat) : Nat → Prop where
  | init : Reachable succ init init
  | step {s t : Nat} : Reachable succ init s → t ∈ succ s → Reachable succ init t

def Terminal (succ : Nat → List Nat) (s : Nat) : Prop := succ s = []

structure Cert (succ : Nat → List Nat) (init : Nat) (safe : Nat → Prop) where
  states : List Nat
  mem_init : init ∈ states
  closed : ∀ s ∈ states, ∀ t ∈ succ s, t ∈ states
  safe_mem : ∀ s ∈ states, safe s
  rank : Nat → Nat
  rank_decreases : ∀ s ∈ states, ∀ t ∈ succ s, rank t < rank s
  nonterminal_progress : ∀ s ∈ states, ¬ Terminal succ s → ∃ t, t ∈ succ s

namespace Cert
variable {succ : Nat → List Nat} {init : Nat} {safe : Nat → Prop}
theorem reachable_trans {a b c : Nat} (h1 : Reachable succ a b)
    (h2 : Reachable succ b c) : Reachable succ a c := by
  induction h2 with
  | init => exact h1
  | step _ hmem ih => exact Reachable.step ih hmem
theorem reachable_mem (c : Cert succ init safe) :
    ∀ s, Reachable succ init s → s ∈ c.states := by
  intro s h
  induction h with
  | init => exact c.mem_init
  | step _ hmem ih => exact c.closed _ ih _ hmem
theorem reachable_safe (c : Cert succ init safe) :
    ∀ s, Reachable succ init s → safe s := by
  intro s h
  exact c.safe_mem s (c.reachable_mem s h)

theorem exists_terminal_from_mem (c : Cert succ init safe) :
    ∀ s ∈ c.states, ∃ t, Reachable succ s t ∧ Terminal succ t := by
  let P : Nat → Prop := fun n => ∀ s, s ∈ c.states → c.rank s = n →
    ∃ t, Reachable succ s t ∧ Terminal succ t
  have hP : ∀ n, P n := fun n =>
    Nat.strongRecOn n (fun k ih => by
      intro s hs hrank
      by_cases hterm : Terminal succ s
      · exact ⟨s, Reachable.init, hterm⟩
      · obtain ⟨t, hts⟩ := c.nonterminal_progress s hs hterm
        have htm : t ∈ c.states := c.closed s hs t hts
        have hdec : c.rank t < k := by
          rw [← hrank]
          exact c.rank_decreases s hs t hts
        obtain ⟨u, htu, hterm_u⟩ := ih (c.rank t) hdec t htm rfl
        have hst : Reachable succ s t := Reachable.step Reachable.init hts
        exact ⟨u, reachable_trans hst htu, hterm_u⟩)
  exact fun s hs => hP (c.rank s) s hs rfl
def Run (succ : Nat → List Nat) (init : Nat) (f : Nat → Nat) : Prop :=
  f 0 = init ∧ ∀ n, f (n + 1) ∈ succ (f n)
theorem no_infinite_run (c : Cert succ init safe) {f : Nat → Nat}
    (hf : Run succ init f) : False := by
  have hreach : ∀ n, Reachable succ init (f n) := by
    intro n
    induction n with
    | zero =>
      rw [hf.1]
      exact Reachable.init
    | succ n ih => exact Reachable.step ih (hf.2 n)
  have hmem : ∀ n, f n ∈ c.states := fun n => c.reachable_mem (f n) (hreach n)
  have hdec : ∀ n, c.rank (f (n + 1)) < c.rank (f n) := fun n =>
    c.rank_decreases (f n) (hmem n) (f (n + 1)) (hf.2 n)
  have hbound : ∀ n, c.rank (f n) + n ≤ c.rank (f 0) := by
    intro n
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      have hlt := hdec n
      omega
  have h := hbound (c.rank (f 0) + 1)
  omega
end Cert

structure Node where
  rank : Nat
  edges : List Nat
  sums : List (List Int × Int)
  jobs : List (Nat × Bool)
  finalValues : List (Int × Int)
  resources : Nat
  deriving Inhabited

def Node.safe (n : Node) : Bool :=
  n.sums.all (fun p => p.1.sum == p.2) &&
  n.jobs.all (fun p => p.1 <= 1) &&
  (!n.edges.isEmpty ||
   (n.rank == 0 && n.resources == 0 && n.jobs.all (fun p => p.1 == 1 && p.2) &&
    n.finalValues.all (fun p => p.1 == p.2)))

abbrev node (g : List Node) (i : Nat) := g[i]?.getD default
abbrev edges (g : List Node) (i : Nat) := (node g i).edges

def check (g : List Node) : Bool :=
  !g.isEmpty && (List.range g.length).all fun i =>
    (node g i).safe && (edges g i).all fun j =>
      j < g.length && (node g j).rank < (node g i).rank

def certificate (g : List Node) (ok : check g = true) :
    Cert (edges g) 0 (fun i => (node g i).safe = true) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  refine ⟨List.range g.length, ?_, ?_, ?_, fun i => (node g i).rank, ?_, ?_⟩
  · cases g <;> simp_all
  · intro i hi j hj
    exact List.mem_range.mpr ((ok.2 i hi).2 j hj).1
  · exact fun i hi => (ok.2 i hi).1
  · exact fun i hi j hj => ((ok.2 i hi).2 j hj).2
  · intro i _ h
    unfold Terminal at h
    cases he : edges g i with
    | nil => exact False.elim (h he)
    | cons j js => exact ⟨j, by simp⟩

theorem no_deadlock (g : List Node) (ok : check g = true) (i : Nat)
    (h : Reachable (edges g) 0 i) (stop : Terminal (edges g) i) :
    (node g i).rank = 0 := by
  have hs := (certificate g ok).reachable_safe i h
  change (node g i).edges = [] at stop
  simp [Node.safe, stop] at hs
  grind

end GenSchedule
