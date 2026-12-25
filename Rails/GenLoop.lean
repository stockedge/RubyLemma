import Rails.GenLocals

namespace GenLoop
open GenLocals

structure Loop (α : Type) where
  setup : α
  lhs : α
  cmp : Cmp
  rhs : α
  body : α
  finish : α

def lowerLoop (p : Loop Program) : Loop (List Op) :=
  ⟨lower p.setup, lower p.lhs, p.cmp, lower p.rhs, lower p.body, lower p.finish⟩

def guard (p : Loop Program) (s : Env) :=
  p.cmp.test (denote p.lhs s).2 (denote p.rhs s).2

def source (p : Loop Program) : Nat → Env → Option (Env × Int)
  | 0, _ => none
  | n+1, s => if guard p s then source p n (denote p.body s).1 else some (denote p.finish s)

def machine (p : Loop (List Op)) : Nat → Env → Option (Env × Int)
  | 0, _ => none
  | n+1, s => do
    let (_,a) ← exec 0 p.lhs s []
    let (_,b) ← exec 0 p.rhs s []
    if p.cmp.test a b then
      let (next,_) ← exec 0 p.body s []
      machine p n next
    else exec 0 p.finish s []

theorem preserves (p : Loop Program) (fuel : Nat) (s : Env) :
    machine (lowerLoop p) fuel s = source p fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [machine, source]
    simp only [lowerLoop, GenLocals.preserves, Option.bind_eq_bind, Option.bind_some]
    cases h : guard p s <;> simp [guard] at h <;> simp [h, lowerLoop] at *
    all_goals apply ih

def Decreases (p : Loop Program) (rank : Env → Nat) : Prop :=
  ∀ s, guard p s = true → rank (denote p.body s).1 < rank s

theorem terminates (p : Loop Program) (rank : Env → Nat) (h : Decreases p rank)
    (n : Nat) (s : Env) (bound : rank s < n) : ∃ result, source p n s = some result := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rw [source]
    split
    · rename_i test
      exact ih _ (Nat.lt_of_lt_of_le (h s test) (Nat.le_of_lt_succ bound))
    · exact ⟨_,rfl⟩

def executes (p : Loop (List Op)) (fuel : Nat) (s : Env) := do
  let (initial,_) ← exec 0 p.setup s []
  machine p fuel initial

theorem total (p : Loop Program) (rank : Env → Nat) (h : Decreases p rank) (s : Env) :
    ∃ fuel result, source p fuel (denote p.setup s).1 = some result ∧
      executes (lowerLoop p) fuel s = some result := by
  let initial := (denote p.setup s).1
  obtain ⟨result,hr⟩ := terminates p rank h (rank initial + 1) initial (Nat.lt_succ_self _)
  refine ⟨_,result,hr,?_⟩
  unfold executes
  have start : exec 0 (lowerLoop p).setup s [] = some (denote p.setup s) :=
    GenLocals.preserves _ _
  rw [start]
  exact (preserves p _ initial).trans hr

/-- The caller proves the invariant at entry and after every taken backedge. -/
structure Progress (p : Loop Program) (rank : Env → Nat) (inv : Env → Prop) : Prop where
  start : ∀ s, inv (denote p.setup s).1
  step : ∀ s, inv s → guard p s = true →
    inv (denote p.body s).1 ∧ rank (denote p.body s).1 < rank s

theorem totalInvariant (p : Loop Program) (rank : Env → Nat) (inv : Env → Prop)
    (progress : Progress p rank inv) (s : Env) :
    ∃ fuel result, source p fuel (denote p.setup s).1 = some result ∧
      executes (lowerLoop p) fuel s = some result := by
  have stops (n : Nat) (e : Env) (valid : inv e) (bound : rank e < n) :
      ∃ result, source p n e = some result := by
    induction n generalizing e with
    | zero => omega
    | succ n ih =>
      rw [source]
      split
      · rename_i test
        obtain ⟨next, decrease⟩ := progress.step e valid test
        exact ih _ next (Nat.lt_of_lt_of_le decrease (Nat.le_of_lt_succ bound))
      · exact ⟨_,rfl⟩
  let initial := (denote p.setup s).1
  obtain ⟨result, hr⟩ := stops (rank initial + 1) initial (progress.start s) (Nat.lt_succ_self _)
  refine ⟨_,result,hr,?_⟩
  unfold executes
  have start : exec 0 (lowerLoop p).setup s [] = some (denote p.setup s) :=
    GenLocals.preserves _ _
  rw [start]
  exact (preserves p _ initial).trans hr

end GenLoop
