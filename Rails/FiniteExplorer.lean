namespace Rails.FiniteExplorer

section
variable {α : Type} [DecidableEq α]

def dedupAdd (x : α) (xs : List α) : List α :=
  if x ∈ xs then xs else x :: xs

theorem mem_dedupAdd {x y : α} {xs : List α} :
    y ∈ dedupAdd x xs ↔ y = x ∨ y ∈ xs := by
  unfold dedupAdd
  split
  · rename_i h
    constructor
    · intro hy; exact Or.inr hy
    · intro hy
      rcases hy with rfl | hy
      · exact h
      · exact hy
  · simp

theorem nodup_dedupAdd {x : α} {xs : List α} (h : xs.Nodup) :
    (dedupAdd x xs).Nodup := by
  unfold dedupAdd
  split
  · exact h
  · rename_i hnot
    exact List.nodup_cons.mpr ⟨hnot, h⟩

theorem length_dedupAdd_ge {x : α} {xs : List α} :
    xs.length ≤ (dedupAdd x xs).length := by
  unfold dedupAdd
  split
  · exact Nat.le_refl _
  · simp

def addAll (items acc : List α) : List α :=
  items.foldl (fun a x => dedupAdd x a) acc

theorem mem_addAll {items acc : List α} {y : α} :
    y ∈ addAll items acc ↔ y ∈ items ∨ y ∈ acc := by
  unfold addAll
  induction items generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rw [ih, mem_dedupAdd]
    constructor
    · rintro (htl | rfl | hacc)
      · exact Or.inl (List.mem_cons_of_mem _ htl)
      · exact Or.inl (List.mem_cons_self ..)
      · exact Or.inr hacc
    · rintro (hmem | hacc)
      · rcases List.mem_cons.mp hmem with rfl | htl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl htl
      · exact Or.inr (Or.inr hacc)

theorem nodup_addAll {items acc : List α} (h : acc.Nodup) :
    (addAll items acc).Nodup := by
  unfold addAll
  induction items generalizing acc with
  | nil => exact h
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    exact ih (nodup_dedupAdd h)

theorem length_addAll_ge {items acc : List α} :
    acc.length ≤ (addAll items acc).length := by
  unfold addAll
  induction items generalizing acc with
  | nil => exact Nat.le_refl _
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans length_dedupAdd_ge ih

def expandStep (step : α → List α) (univ visited : List α) : List α :=
  let nexts := visited.flatMap (fun s => (step s).filter (fun t => t ∈ univ))
  addAll nexts visited

theorem mem_expandStep {step : α → List α} {univ visited : List α} {y : α} :
    y ∈ expandStep step univ visited ↔
      (∃ s ∈ visited, y ∈ step s ∧ y ∈ univ) ∨ y ∈ visited := by
  unfold expandStep
  rw [mem_addAll]
  simp [List.mem_flatMap, List.mem_filter]

theorem nodup_expandStep {step : α → List α} {univ visited : List α} (h : visited.Nodup) :
    (expandStep step univ visited).Nodup :=
  nodup_addAll h

theorem length_expandStep_ge {step : α → List α} {univ visited : List α} :
    visited.length ≤ (expandStep step univ visited).length :=
  length_addAll_ge

theorem subset_expandStep {step : α → List α} {univ visited : List α}
    (hsub : ∀ x ∈ visited, x ∈ univ) :
    ∀ x ∈ expandStep step univ visited, x ∈ univ := by
  intro x hx
  rcases mem_expandStep.mp hx with ⟨s, _, _, hxu⟩ | hxv
  · exact hxu
  · exact hsub x hxv

def exploreFuel (step : α → List α) (univ : List α) : Nat → List α → List α
  | 0, visited => visited
  | fuel + 1, visited => exploreFuel step univ fuel (expandStep step univ visited)

def explore (step : α → List α) (univ init : List α) : List α :=
  exploreFuel step univ univ.length (addAll init [])

inductive Reachable (step : α → List α) (univ init : List α) : α → Prop
  | init {x} : x ∈ init → x ∈ univ → Reachable step univ init x
  | step {s t} : Reachable step univ init s → t ∈ step s → t ∈ univ →
      Reachable step univ init t

theorem exploreFuel_mono {step : α → List α} {univ : List α} :
    ∀ fuel visited {x : α}, x ∈ visited → x ∈ exploreFuel step univ fuel visited
  | 0, _, _, hx => hx
  | fuel + 1, visited, _, hx =>
    exploreFuel_mono fuel (expandStep step univ visited) (mem_expandStep.mpr (Or.inr hx))

theorem exploreFuel_subset_universe {step : α → List α} {univ : List α} :
    ∀ fuel visited, (∀ x ∈ visited, x ∈ univ) →
      ∀ x ∈ exploreFuel step univ fuel visited, x ∈ univ
  | 0, _, hsub, _, hx => hsub _ hx
  | fuel + 1, visited, hsub, x, hx =>
    exploreFuel_subset_universe fuel (expandStep step univ visited)
      (subset_expandStep hsub) x hx

theorem exploreFuel_sound {step : α → List α} {univ init : List α} :
    ∀ fuel visited,
      (∀ x ∈ visited, Reachable step univ init x) →
      ∀ x ∈ exploreFuel step univ fuel visited, Reachable step univ init x
  | 0, _, hreach, _, hx => hreach _ hx
  | fuel + 1, visited, hreach, x, hx => by
    apply exploreFuel_sound fuel (expandStep step univ visited) _ x hx
    intro y hy
    rcases mem_expandStep.mp hy with ⟨s, hs, hys, hyu⟩ | hyv
    · exact Reachable.step (hreach s hs) hys hyu
    · exact hreach y hyv

theorem explore_sound {step : α → List α} {univ init : List α}
    (hinit : ∀ x ∈ init, x ∈ univ) :
    ∀ x ∈ explore step univ init, Reachable step univ init x := by
  unfold explore
  apply exploreFuel_sound
  intro x hx
  have hmem : x ∈ init := by
    rcases mem_addAll.mp hx with h | h
    · exact h
    · simp at h
  exact Reachable.init hmem (hinit x hmem)

omit [DecidableEq α] in
private theorem length_lt_of_strict_superset {xs ys : List α}
    (hnodup : xs.Nodup)
    (hsub : ∀ a ∈ xs, a ∈ ys)
    (hnew : ∃ b ∈ ys, b ∉ xs) :
    xs.length < ys.length := by
  rcases hnew with ⟨b, hby, hbnx⟩
  have hsub2 : ∀ a ∈ b :: xs, a ∈ ys := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hax
    · exact hby
    · exact hsub a hax
  have hnodup2 : (b :: xs).Nodup := List.nodup_cons.mpr ⟨hbnx, hnodup⟩
  have hle : (b :: xs).length ≤ ys.length := List.Nodup.length_le_of_subset hnodup2 hsub2
  simp only [List.length_cons] at hle
  omega

omit [DecidableEq α] in
private theorem reachable_of_closed {step : α → List α} {univ init visited : List α}
    (hinit : ∀ x ∈ init, x ∈ visited)
    (hclosed : ∀ s ∈ visited, ∀ t ∈ step s, t ∈ univ → t ∈ visited) :
    ∀ x, Reachable step univ init x → x ∈ visited := by
  intro x hreach
  induction hreach with
  | init hx _ => exact hinit _ hx
  | step _ hst htu ih => exact hclosed _ ih _ hst htu

private theorem exploreFuel_complete_aux {step : α → List α} {univ init : List α} :
    ∀ fuel visited,
      (∀ x ∈ init, x ∈ visited) →
      visited.Nodup →
      (∀ x ∈ visited, x ∈ univ) →
      univ.length ≤ visited.length + fuel →
      ∀ x, Reachable step univ init x → x ∈ exploreFuel step univ fuel visited
  | 0, visited, _hinit, hnodup, hsub, hbound, x, hreach => by
    have hfull : ∀ u ∈ univ, u ∈ visited := fun u hu =>
      if h : u ∈ visited then h
      else False.elim (Nat.not_lt.mpr (by simpa using hbound)
        (length_lt_of_strict_superset hnodup hsub ⟨u, hu, h⟩))
    have hx_u : x ∈ univ := by
      induction hreach with
      | init _ hxu => exact hxu
      | step _ _ htu _ => exact htu
    exact hfull x hx_u
  | fuel + 1, visited, hinit, hnodup, hsub, hbound, x, hreach => by
    by_cases hclosed : ∀ s ∈ visited, ∀ t ∈ step s, t ∈ univ → t ∈ visited
    · have hx_vis : x ∈ visited :=
        reachable_of_closed hinit hclosed x hreach
      exact exploreFuel_mono (fuel + 1) visited hx_vis
    · have hnew : ∃ t ∈ expandStep step univ visited, t ∉ visited := by
        have : ∃ s ∈ visited, ∃ t ∈ step s, t ∈ univ ∧ t ∉ visited := by
          simpa using hclosed
        rcases this with ⟨s, hs, t, hts, htu, htnot⟩
        exact ⟨t, mem_expandStep.mpr (Or.inl ⟨s, hs, hts, htu⟩), htnot⟩
      have hlt : visited.length < (expandStep step univ visited).length :=
        length_lt_of_strict_superset hnodup (fun a ha => mem_expandStep.mpr (Or.inr ha)) hnew
      have hinit2 : ∀ y ∈ init, y ∈ expandStep step univ visited :=
        fun y hy => mem_expandStep.mpr (Or.inr (hinit y hy))
      have hnodup2 : (expandStep step univ visited).Nodup := nodup_expandStep hnodup
      have hsub2 : ∀ y ∈ expandStep step univ visited, y ∈ univ := subset_expandStep hsub
      have hbound2 : univ.length ≤ (expandStep step univ visited).length + fuel := by omega
      exact exploreFuel_complete_aux fuel (expandStep step univ visited)
        hinit2 hnodup2 hsub2 hbound2 x hreach

theorem explore_complete {step : α → List α} {univ init : List α}
    (hinit : ∀ x ∈ init, x ∈ univ) :
    ∀ x, Reachable step univ init x → x ∈ explore step univ init := by
  unfold explore
  have hinit_acc : ∀ x ∈ init, x ∈ addAll init ([] : List α) :=
    fun x hx => mem_addAll.mpr (Or.inl hx)
  have hnodup_acc : (addAll init ([] : List α)).Nodup :=
    nodup_addAll List.nodup_nil
  have hsub_acc : ∀ x ∈ addAll init ([] : List α), x ∈ univ := by
    intro x hx
    rcases mem_addAll.mp hx with h | h
    · exact hinit x h
    · simp at h
  have hbound : univ.length ≤ (addAll init ([] : List α)).length + univ.length :=
    Nat.le_add_left _ _
  exact exploreFuel_complete_aux univ.length (addAll init [])
    hinit_acc hnodup_acc hsub_acc hbound

theorem partial_fuel_incomplete_witness :
    let step : Nat → List Nat := fun n => if n == 0 then [1] else []
    let univ : List Nat := [0, 1]
    let init : List Nat := [0]
    Reachable step univ init 1 ∧ 1 ∉ exploreFuel step univ 0 init := by
  intro step univ init
  constructor
  · exact Reachable.step (s := 0)
      (Reachable.init (by simp [init]) (by simp [univ]))
      (by simp [step]) (by simp [univ])
  · simp [exploreFuel, init]

end
end Rails.FiniteExplorer
