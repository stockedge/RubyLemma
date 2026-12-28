import Std

namespace WaitGraph

abbrev Edges := List (Nat × Nat)

-- The trace lists successful advances after the snapshot, not failed polls.
def Respects (edges : Edges) (trace : List Nat) : Prop :=
  ∀ e ∈ edges, ∀ pre post : List Nat,
    trace = pre ++ e.1 :: post → e.2 ∈ pre

theorem noMemberAdvances (edges : Edges)
    (closed : ∀ e ∈ edges, e.2 ∈ edges.map Prod.fst)
    (trace : List Nat) (order : Respects edges trace) :
    ∀ w ∈ edges.map Prod.fst, w ∉ trace := by
  induction trace with
  | nil => simp
  | cons x xs ih =>
    have outside : x ∉ edges.map Prod.fst := by
      intro hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact List.not_mem_nil (order e he [] xs rfl)
    have tail : Respects edges xs := by
      intro e he pre post eq
      have earlier := order e he (x :: pre) post (by simp [eq])
      rcases List.mem_cons.mp earlier with head | rest
      · exact (outside (head ▸ closed e he)).elim
      · exact rest
    intro w hw member
    rcases List.mem_cons.mp member with head | rest
    · exact outside (head ▸ hw)
    · exact ih tail w hw rest

theorem respects_iff (edges : Edges)
    (closed : ∀ e ∈ edges, e.2 ∈ edges.map Prod.fst) (trace : List Nat) :
    Respects edges trace ↔ ∀ w ∈ edges.map Prod.fst, w ∉ trace := by
  refine ⟨noMemberAdvances edges closed trace, ?_⟩
  intro absent e he pre post eq
  have hw : e.1 ∈ edges.map Prod.fst := List.mem_map.mpr ⟨e, he, rfl⟩
  exact (absent e.1 hw (by rw [eq]; simp)).elim

def attached (seen : List Nat) : Edges → Bool
  | [] => true
  | e :: rest => seen.contains e.2 && !seen.contains e.1 && attached (seen ++ [e.1]) rest

theorem extendClosed (base extra : Edges)
    (closed : ∀ e ∈ base, e.2 ∈ base.map Prod.fst)
    (ok : attached (base.map Prod.fst) extra = true) :
    ∀ e ∈ base ++ extra, e.2 ∈ (base ++ extra).map Prod.fst := by
  induction extra generalizing base with
  | nil => simpa using closed
  | cons e rest ih =>
    simp only [attached, Bool.and_eq_true, List.contains_iff_mem] at ok
    have step : ∀ p ∈ base ++ [e], p.2 ∈ (base ++ [e]).map Prod.fst := by
      intro p hp
      rw [List.map_append]
      apply List.mem_append_left
      rcases List.mem_append.mp hp with h | h
      · exact closed p h
      · simp at h
        exact h.symm ▸ ok.1.1
    have next := ih (base ++ [e]) step (by simpa using ok.2)
    simpa using next

def validComponent (g : Edges × Edges) : Bool :=
  let ids := g.1.map Prod.fst
  ids.length >= 2 && g.1.map Prod.snd == ids.drop 1 ++ ids.take 1 && attached ids g.2

end WaitGraph
