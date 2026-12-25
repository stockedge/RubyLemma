import ML50.Memory

namespace ML50.Concurrency

inductive Mode where
  | plain | splitSC | fetchAddSC | ordered | inverted
  deriving DecidableEq, Repr

inductive Op where
  | load | store | increment | take (lock : Bool) | drop (lock : Bool)
  deriving DecidableEq

def program (m : Mode) (thread : Bool) : List Op :=
  match m with
  | .plain | .splitSC => [.load, .store]
  | .fetchAddSC => [.increment]
  | .ordered | .inverted =>
    let first := decide (m = .inverted) && thread
    [.take first, .take (!first), .load, .store, .drop (!first), .drop first]

structure Machine where
  todo : Bool → List Op
  localVal : Bool → Nat := fun _ => 0
  counter : Nat := 0
  owner : Bool → Option Bool := fun _ => none

def initial (m : Mode) : Machine := { todo := program m }

def perform (s : Machine) (t : Bool) : Op → Option Machine
  | .load => some { s with localVal := fun u => if t = u then s.counter else s.localVal u }
  | .store => some { s with counter := s.localVal t + 1 }
  | .increment => some { s with counter := s.counter + 1 }
  | .take k =>
    if (s.owner k).isSome then none
    else some { s with owner := fun j => if j = k then some t else s.owner j }
  | .drop k =>
    if s.owner k = some t then some { s with owner := fun j => if j = k then none else s.owner j }
    else none

def step (s : Machine) (t : Bool) : Option Machine := do
  let op :: tail := s.todo t | none
  let next ← perform s t op
  return { next with todo := fun u => if t = u then tail else s.todo u }

def remaining (s : Machine) := (s.todo false).length + (s.todo true).length

theorem progress_rank (s s' : Machine) (t : Bool) (ok : step s t = some s') :
    remaining s = remaining s' + 1 := by
  cases t <;> unfold step at ok <;> split at ok <;> try contradiction
  all_goals
    simp only [bind, Option.bind] at ok
    split at ok <;> try contradiction
    simp only [pure, Option.some.injEq] at ok
    subst s'
    simp_all [remaining] <;> omega

-- In the plain profile each worker accesses one shared cell, load then store.
-- There are no synchronizes-with edges between the two workers.
def race (m : Mode) (s : Machine) : Bool :=
  decide (m = .plain) &&
    (((s.todo false).isEmpty && decide ((s.todo true).length < 2)) ||
     ((s.todo true).isEmpty && decide ((s.todo false).length < 2)))

def deadlocked (s : Machine) : Bool :=
  decide (remaining s > 0) && (step s false).isNone && (step s true).isNone

def run (s : Machine) : List Bool → Option Machine
  | [] => some s
  | t :: ts => (step s t).bind fun next => run next ts

theorem opposite_cycle :
    ((run (initial .inverted) [false, true]).map deadlocked) = some true := by decide

theorem lost_update :
    ((run (initial .splitSC) [false, true, false, true]).map Machine.counter) = some 1 := by decide

theorem conflict_before_finish :
    ((run (initial .plain) [true, false, true]).map (race .plain)) = some true := by decide

theorem sc_increment (s : Machine) (t : Bool) :
    (perform s t .increment).map Machine.counter = some (s.counter + 1) := rfl

def schedules (s : Machine) : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
    let paths := [false, true].flatMap fun t =>
      match step s t with
      | none => []
      | some next => (schedules next n).map (t :: ·)
    if paths.isEmpty then [[]] else paths

def allFinish (m : Mode) (s : Machine) : Nat → Bool
  | 0 => decide (remaining s = 0) && decide (s.counter = 2) && !race m s
  | n + 1 =>
    let successors := [false, true].filterMap (step s)
    !successors.isEmpty && successors.all fun next => allFinish m next n

theorem atomic_safe : allFinish .fetchAddSC (initial .fetchAddSC) 2 = true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem ordered_safe : allFinish .ordered (initial .ordered) 12 = true := by decide

end ML50.Concurrency
