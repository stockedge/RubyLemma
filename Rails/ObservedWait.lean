namespace ObservedWait

structure Wait where
  actor : Nat
  wanted : Nat
  held : List Nat

inductive Resource where
  | mutex (key : Nat)
  | completion (actor : Nat)

-- Each actor alone can complete its own thread. Mutex IDs use even keys.
def waitFor (actor : Nat) (target : Resource) (held : List Nat) : Wait :=
  let wanted := match target with
    | .mutex key => 2 * key
    | .completion thread => 2 * thread + 1
  ⟨actor, wanted, (2 * actor + 1) :: held.map (fun key => 2 * key)⟩

def edge (a b : Wait) : Bool :=
  a.actor != b.actor && !a.held.contains a.wanted && b.held.contains a.wanted

theorem mutexEdge (a b key : Nat) (other : Resource) (xs ys : List Nat) :
    edge (waitFor a (.mutex key) xs) (waitFor b other ys) = true ↔
      a ≠ b ∧ key ∉ xs ∧ key ∈ ys := by
  have even (n : Nat) : 2 * key ≠ 2 * n + 1 := by omega
  have same (n : Nat) : 2 * n = 2 * key ↔ n = key := by omega
  simp [edge, waitFor, List.mem_map, even, same, and_assoc]

theorem completionEdge (a b target : Nat) (other : Resource) (xs ys : List Nat) :
    edge (waitFor a (.completion target) xs) (waitFor b other ys) = true ↔
      a ≠ b ∧ target = b := by
  have odd (n : Nat) : 2 * n ≠ 2 * target + 1 := by omega
  simp [edge, waitFor, List.mem_map, odd]
  grind

def ring (first current : Wait) : List Wait → Bool
  | [] => edge current first
  | next :: rest => edge current next && ring first next rest

def check (first : Wait) (rest : List Wait) : Bool :=
  let actors := (first :: rest).map Wait.actor
  let locks := (first :: rest).flatMap Wait.held
  actors.eraseDups.length == actors.length && locks.eraseDups.length == locks.length &&
    ring first first rest

/-- With no cancellation or external release, a blocked owner must advance
    before the waiter can acquire the mutex it requested. -/
def precedes (time : Nat → Nat) (a b : Wait) : Prop :=
  edge a b = true → time b.actor < time a.actor

def order (time : Nat → Nat) (first current : Wait) : List Wait → Prop
  | [] => precedes time current first
  | next :: rest => precedes time current next ∧ order time first next rest

theorem chain (time : Nat → Nat) (first current : Wait) (rest : List Wait)
    (links : ring first current rest = true) (h : order time first current rest) :
    time first.actor < time current.actor := by
  induction rest generalizing current with
  | nil => exact (show precedes time current first from h) links
  | cons next tail ih =>
    simp only [ring, Bool.and_eq_true] at links
    rw [order] at h
    exact Nat.lt_trans (ih next links.2 h.2) (h.1 links.1)

theorem noFirstAdvance (first : Wait) (rest : List Wait)
    (ok : check first rest = true) (time : Nat → Nat) :
    ¬ order time first first rest := by
  simp only [check, Bool.and_eq_true] at ok
  exact fun h => Nat.lt_irrefl _ (chain time first first rest ok.2 h)

theorem successor (first current a : Wait) (rest : List Wait)
    (links : ring first current rest = true) (member : a ∈ current :: rest) :
    ∃ b ∈ first :: rest, edge a b = true := by
  induction rest generalizing current with
  | nil =>
    simp at member
    subst a
    exact ⟨first, by simp, links⟩
  | cons next tail ih =>
    simp only [ring, Bool.and_eq_true] at links
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨next, by simp, links.1⟩
    · obtain ⟨b, hb, e⟩ := ih next links.2 later
      exact ⟨b, by simp at hb ⊢; grind, e⟩

/-- An actor may never resume. Every actual resumption requires a prior
    advance by the owner of the requested resource in this closed cycle. -/
def respects (rows : List Wait) (advanced : Nat → Nat → Prop) : Prop :=
  ∀ a ∈ rows, ∀ b ∈ rows, edge a b = true →
    ∀ t, advanced a.actor t → ∃ s < t, advanced b.actor s

theorem noMemberAdvances (first : Wait) (rest : List Wait)
    (ok : check first rest = true) (advanced : Nat → Nat → Prop)
    (h : respects (first :: rest) advanced) (t : Nat) :
    ∀ a ∈ first :: rest, ¬ advanced a.actor t := by
  simp only [check, Bool.and_eq_true] at ok
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro a ha move
    obtain ⟨b, hb, e⟩ := successor first first a rest ok.2 ha
    obtain ⟨s, lt, prior⟩ := h a ha b hb e t move
    exact ih s lt b hb prior

end ObservedWait
