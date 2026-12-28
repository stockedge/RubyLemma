namespace ObservedMemory

def earlierParents (ordinal : Nat) : List (Option Nat) → Bool
  | [] => true
  | parent :: rest => parent.all (· < ordinal) && earlierParents (ordinal+1) rest

theorem parentBeforeChild (i parent : Nat) (rest : List (Option Nat))
    (ok : earlierParents i (some parent :: rest) = true) : parent < i := by
  simp [earlierParents] at ok
  exact ok.1

theorem everyParentBeforeChild (i parent : Nat) (prior rest : List (Option Nat))
    (ok : earlierParents i (prior ++ some parent :: rest) = true) :
    parent < i + prior.length := by
  induction prior generalizing i with
  | nil => exact parentBeforeChild i parent rest ok
  | cons head tail ih =>
    simp only [List.cons_append, earlierParents, Bool.and_eq_true] at ok
    have h := ih (i+1) ok.2
    simpa [Nat.add_assoc, Nat.add_comm 1] using h

inductive Op where
  | read | write | beginUpdate | finishUpdate

structure Access where
  actor : Nat
  site : Nat
  op : Op
  value : Int

structure State where
  value : Option Int := none
  version : Nat := 0
  pending : List (Nat × Nat × Nat) := []

def step (s : State) (a : Access) : Option (State × Bool) := do
  let prior := s.pending.lookup a.actor
  let matchesValue := s.value.all (· == a.value)
  match a.op with
  | .read =>
    guard matchesValue
    return ({s with value := some a.value}, false)
  | .write =>
    guard prior.isNone
    return ({s with value := some a.value, version := s.version + 1}, false)
  | .beginUpdate =>
    guard (matchesValue && prior.isNone)
    return (⟨some a.value,s.version,(a.actor,a.site,s.version) :: s.pending⟩, false)
  | .finishUpdate =>
    let (site,v) ← prior
    guard (site == a.site && v ≤ s.version)
    return (⟨some a.value,s.version + 1,s.pending.filter (fun p => p.1 != a.actor)⟩,
      v != s.version)

def replay (s : State) (i : Nat) : List Access → Option (List Nat)
  | [] => if s.pending.isEmpty then some [] else none
  | a :: rest => do
    let (next,stale) ← step s a
    let tail ← replay next (i+1) rest
    return if stale then i :: tail else tail

theorem staleWrite (s : State) (actor site v : Nat) (value : Int)
    (saved : s.pending.lookup actor = some (site,v)) (older : v < s.version) :
    step s ⟨actor,site,.finishUpdate,value⟩ =
      some (⟨some value,s.version+1,s.pending.filter (fun p => p.1 != actor)⟩,true) := by
  simp [step,saved,guard, Nat.le_of_lt older, Nat.ne_of_lt older]

theorem freshWrite (s : State) (actor site : Nat) (value : Int)
    (saved : s.pending.lookup actor = some (site,s.version)) :
    step s ⟨actor,site,.finishUpdate,value⟩ =
      some (⟨some value,s.version+1,s.pending.filter (fun p => p.1 != actor)⟩,false) := by
  simp [step,saved,guard]

theorem staleReported (s : State) (actor site v i : Nat) (value : Int)
    (rest : List Access) (indices : List Nat)
    (saved : s.pending.lookup actor = some (site,v)) (older : v < s.version)
    (ok : replay s i (⟨actor,site,.finishUpdate,value⟩ :: rest) = some indices) :
    indices.head? = some i := by
  rw [replay, staleWrite s actor site v value saved older] at ok
  simp [bind, Option.bind] at ok
  split at ok <;> simp_all
  rw [← ok]
  rfl

theorem wrongInvocation (s : State) (actor opened closed v : Nat) (value : Int)
    (saved : s.pending.lookup actor = some (opened,v)) (different : opened ≠ closed) :
    step s ⟨actor,closed,.finishUpdate,value⟩ = none := by
  simp [step,saved,guard,different]

end ObservedMemory
