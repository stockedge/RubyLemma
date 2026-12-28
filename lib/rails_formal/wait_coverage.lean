import Std

namespace WaitCoverage

abbrev Edge := Nat × Nat × Nat
abbrev Graph := List Edge
abbrev Snapshot := Graph × List Nat

def ring (xs : Graph) : Bool :=
  let ids := xs.map Prod.fst
  ids.length >= 2 && decide ids.Nodup &&
    xs.map (fun e => e.2.1) == ids.drop 1 ++ ids.take 1

def active (g xs : Graph) : Bool :=
  ring xs && xs.all fun e => g.contains e

def covers (catalog : List Graph) (s : Snapshot) : Bool :=
  decide (s.1.map Prod.fst).Nodup && s.1.all fun e =>
    decide (s.2[e.2.1]?.getD 0 < s.2[e.1]?.getD 0) ||
    catalog.any fun xs => active s.1 xs && xs.contains e

theorem intersects (catalog : List Graph) (s : Snapshot) (ok : covers catalog s = true)
    (part : Graph) (nonempty : part ≠ []) (sub : ∀ e ∈ part, e ∈ s.1)
    (closed : ∀ e ∈ part, ∃ f ∈ part, f.1 = e.2.1) :
    ∃ xs ∈ catalog, active s.1 xs = true ∧ ∃ e ∈ part, e ∈ xs := by
  simp only [covers, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.any_eq_true, List.contains_iff_mem] at ok
  apply Classical.byContradiction
  intro missing
  have descent : ∀ n, ∀ e ∈ part, s.2[e.1]?.getD 0 = n → False := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro e he hn
      rcases ok.2 e (sub e he) with lt | ⟨xs, hx, ha, member⟩
      · obtain ⟨f,hf,eq⟩ := closed e he
        rw [hn] at lt
        exact ih _ lt f hf (by rw [eq])
      · exact missing ⟨xs,hx,ha,e,he,member⟩
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil part nonempty
  exact descent _ e he rfl

end WaitCoverage
