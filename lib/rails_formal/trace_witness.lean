import Std

namespace TraceWitness

inductive Op where
  | lock (k : Nat) | unlock (k : Nat)
  | awaitExit (target : Nat)
  | guardedJoin (target : Nat) (timed : Bool) (routes : List (String × Nat))
  | fault (name : String)
  | pollExit (target : Nat)
  | savePoll (target slot : Nat)
  | saveHandle (target slot : Nat)
  | copyHandle (src dst : Nat)
  | joinSaved (slot : Nat)
  | branchMemory (k cmp : Nat) (rhs : Int) (offset : Nat)
  | branchSaved (slot offset : Nat)
  | branchExit (target offset : Nat)
  | skip (offset : Nat)
  | read (k r : Nat) | write (k r : Nat)
  | inc (n : Int) (r : Nat) | add (k : Nat) (n : Int)
  | startTx | commit | rollback | savepoint | release | rollbackTo | dbAdd (k : Nat) (n : Int)
  deriving DecidableEq, BEq

abbrev Registers := Nat → Nat → Option (Int × Nat × Nat)

def store (regs : Registers) (i r : Nat) (value : Int × Nat × Nat) : Registers :=
  fun j q => if i = j ∧ r = q then some value else regs j q

theorem otherRegister (regs : Registers) (i r j q : Nat) (value : Int × Nat × Nat)
    (distinct : i ≠ j ∨ r ≠ q) : store regs i r value j q = regs j q := by
  rcases distinct with h | h <;> simp [store, h]

structure State where
  todo : List (List Op)
  locks : List (Option Nat)
  cells : List (Int × Nat)
  regs : Registers := fun _ _ => none
  handles : Nat → Nat → Option (Option Nat) := fun _ _ => none
  stale : Option Nat := none
  failures : List (Option String) := []
  db : List Int := []
  owner : Option Nat := none
  pending : List Int := []
  saves : List (List Int) := []

def State.polls (s : State) (i slot : Nat) : Option Bool :=
  (s.handles i slot).map Option.isSome

def initial (programs : List (List Op)) (n : Nat) (values : List Int) : State :=
  { todo := programs, locks := List.replicate n none,
    failures := List.replicate programs.length none,
    cells := values.map (fun x => (x, 0)) }

def failWorker (s : State) (i : Nat) (name : String) : State :=
  { s with todo := s.todo.set i [],
           owner := if s.owner == some i then none else s.owner,
           pending := if s.owner == some i then [] else s.pending,
           saves := if s.owner == some i then [] else s.saves,
           failures := s.failures.set i (some name),
           locks := s.locks.map (fun owner => if owner == some i then none else owner) }

theorem failureRollback (s : State) (i : Nat) (name : String) (h : s.owner = some i) :
    let t := failWorker s i name
    t.db = s.db ∧ t.owner = none ∧ t.pending = [] ∧ t.saves = [] := by
  simp [failWorker, h]

theorem failurePreservesOtherWriter (s : State) (i : Nat) (name : String) (h : s.owner ≠ some i) :
    let t := failWorker s i name
    t.db = s.db ∧ t.owner = s.owner ∧ t.pending = s.pending ∧ t.saves = s.saves := by
  simp [failWorker, h]

theorem failureUnlocks (s : State) (i k : Nat) (name : String) (owner : Option Nat)
    (held : s.locks[k]? = some owner) :
    (failWorker s i name).locks[k]? = some (if owner == some i then none else owner) := by
  simp [failWorker, held]

def pollFailure (s : State) (j : Nat) (pending : List Op) : Option String :=
  if pending.isEmpty then s.failures[j]?.join else none

def step (s : State) (i : Nat) (op : Op) : Option State := do
  let cmd :: rest <- s.todo[i]? | none
  guard (cmd == op && s.stale.isNone)
  let t := {s with todo := s.todo.set i rest}
  match op with
  | .startTx =>
    guard s.owner.isNone
    return {t with owner := some i, pending := s.db}
  | .dbAdd k n =>
    guard (s.owner.isNone || s.owner == some i)
    let current := if s.owner.isNone then s.db else s.pending
    let v <- current[k]?
    let updated := current.set k (v+n)
    if s.owner.isNone then return {t with db := updated}
    else return {t with pending := updated}
  | .savepoint =>
    guard (s.owner == some i)
    return {t with saves := s.pending :: s.saves}
  | .release | .rollbackTo =>
    guard (s.owner == some i)
    let saved :: tail := s.saves | none
    return {t with saves := tail, pending := if op == .release then s.pending else saved}
  | .commit | .rollback =>
    guard (s.owner == some i && s.saves.isEmpty)
    return {t with owner := none, pending := [], db := if op == .commit then s.pending else s.db}
  | .saveHandle j slot =>
    guard (i != j && (s.todo[j]?).isSome)
    return {t with handles := fun w r =>
      if i = w ∧ slot = r then some (some j) else s.handles w r}
  | .copyHandle src dst =>
    let value ← s.handles i src
    return {t with handles := fun w r =>
      if i = w ∧ dst = r then some value else s.handles w r}
  | .guardedJoin j timed routes =>
    let pending ← s.todo[j]?
    guard (i != j && (timed || pending.isEmpty))
    if let some name := pollFailure s j pending then
      let offset ← routes.lookup name
      guard (0 < offset && offset ≤ rest.length)
      return {t with todo := s.todo.set i (rest.drop offset)}
    return t
  | .savePoll j slot =>
    let pending ← s.todo[j]?
    guard (i != j)
    if let some name := pollFailure s j pending then return failWorker t i name
    return {t with handles := fun w r =>
      if i = w ∧ slot = r then some (if pending.isEmpty then some j else none) else s.handles w r}
  | .joinSaved slot =>
    let some j ← s.handles i slot | none
    guard (i != j && s.todo[j]? == some [])
    return match s.failures[j]?.join with
      | some name => failWorker t i name
      | none => t
  | .branchMemory k cmp rhs n =>
    let (v, _) ← s.cells[k]?
    guard (cmp ≤ 5 && 0 < n && n ≤ rest.length)
    let matched : Bool := match cmp with
      | 0 => decide (v = rhs)
      | 1 => decide (v ≠ rhs)
      | 2 => decide (v < rhs)
      | 3 => decide (v ≤ rhs)
      | 4 => decide (v > rhs)
      | 5 => decide (v ≥ rhs)
      | _ => false
    return {t with todo := s.todo.set i (if matched then rest else rest.drop n)}
  | .branchSaved slot n =>
    let finished ← s.polls i slot
    guard (0 < n && n ≤ rest.length)
    return {t with todo := s.todo.set i (if finished then rest else rest.drop n)}
  | .branchExit j n =>
    let pending ← s.todo[j]?
    guard (i != j && 0 < n && n ≤ rest.length)
    if let some name := pollFailure s j pending then return failWorker t i name
    return {t with todo := s.todo.set i (if pending.isEmpty then rest else rest.drop n)}
  | .skip n =>
    guard (n ≤ rest.length)
    return {t with todo := s.todo.set i (rest.drop n)}
  | .fault name => return failWorker t i name
  | .awaitExit j =>
    guard (i != j && s.todo[j]? == some [])
    return match s.failures[j]?.join with
      | some name => failWorker t i name
      | none => t
  | .pollExit j =>
    let pending ← s.todo[j]?
    guard (i != j)
    if let some name := pollFailure s j pending then return failWorker t i name
    return t
  | .lock k =>
    guard (s.locks[k]? == some none)
    return {t with locks := s.locks.set k (some i)}
  | .unlock k =>
    guard (s.locks[k]? == some (some i))
    return {t with locks := s.locks.set k none}
  | .read k r =>
    let (v, ver) <- s.cells[k]?
    return {t with regs := store s.regs i r (v,k,ver)}
  | .inc n r =>
    let (v,k,ver) <- s.regs i r
    return {t with regs := store s.regs i r (v+n,k,ver)}
  | .add k n =>
    let (v, ver) <- s.cells[k]?
    return {t with cells := s.cells.set k (v+n,ver+1)}
  | .write k r =>
    let (v,src,old) <- s.regs i r
    let (_, ver) <- s.cells[k]?
    return {t with cells := s.cells.set k (v,ver+1),
                   regs := store s.regs i r (v,k,ver+1),
                   stale := if src == k && old != ver then some k else none}

def run : State -> List (Nat × Op) -> Option State
  | s, [] => some s
  | s, (i,op) :: rest => (step s i op).bind fun t => run t rest

abbrev Edge := Nat × Nat × Nat

def cycle (s : State) (edges : List Edge) : Bool :=
  !edges.isEmpty && (edges.zip (edges.drop 1 ++ edges.take 1)).all fun
    | ((i,j,k),(next,_,_)) =>
      i != j && j == next &&
      match s.todo[i]?.bind List.head? with
      | some op =>
        (step s i op).isNone &&
        match op with
        | .lock m => k == m && s.locks[k]? == some (some j)
        | .joinSaved slot => s.handles i slot == some (some j) &&
            k == s.locks.length + 1 + j && (s.todo[j]?.map (fun ops => !ops.isEmpty) == some true)
        | .guardedJoin target false _ => target == j && k == s.locks.length + 1 + j &&
            (s.todo[j]?.map (fun ops => !ops.isEmpty) == some true)
        | .awaitExit target => target == j && k == s.locks.length + 1 + j &&
            (s.todo[j]?.map (fun ops => !ops.isEmpty) == some true)
        | .startTx | .dbAdd .. => k == s.locks.length && s.owner == some j
        | _ => false
      | none => false

theorem guardedPending (s : State) (i j : Nat) (timed : Bool)
    (routes : List (String × Nat)) (rest pending : List Op)
    (caller : s.todo[i]? = some (.guardedJoin j timed routes :: rest))
    (live : s.todo[j]? = some pending) (running : pending ≠ [])
    (different : i ≠ j) (clean : s.stale = none) :
    step s i (.guardedJoin j timed routes) =
      if timed then some {s with todo := s.todo.set i rest} else none := by
  have same : (Op.guardedJoin j timed routes == Op.guardedJoin j timed routes) = true := by
    change ((j == j) && ((timed == timed) && (routes == routes))) = true
    simp
  cases timed <;> simp [step, caller, same, clean, live, different, running,
    pollFailure, guard, bind, Option.bind]
  rfl

theorem guardedDispatch (s : State) (i j offset : Nat) (timed : Bool)
    (routes : List (String × Nat)) (rest : List Op) (name : String)
    (caller : s.todo[i]? = some (.guardedJoin j timed routes :: rest))
    (exit : s.todo[j]? = some []) (failed : s.failures[j]? = some (some name))
    (different : i ≠ j) (clean : s.stale = none)
    (hit : routes.lookup name = some offset) (pos : 0 < offset) (bound : offset ≤ rest.length) :
    step s i (.guardedJoin j timed routes) =
      some {s with todo := s.todo.set i (rest.drop offset)} := by
  have same : (Op.guardedJoin j timed routes == Op.guardedJoin j timed routes) = true := by
    change ((j == j) && ((timed == timed) && (routes == routes))) = true
    simp
  simp [step, caller, same, exit, failed, clean, different, pollFailure, hit, pos, bound,
    guard, bind, Option.bind, Option.join]

-- Each wait uses its own relative offset into the same handler suffix.
theorem guardedSkipsRemainder (s : State) (i j : Nat) (timed : Bool)
    (routes : List (String × Nat)) (skipped handler : List Op) (name : String)
    (caller : s.todo[i]? = some (.guardedJoin j timed routes :: (skipped ++ handler)))
    (exit : s.todo[j]? = some []) (failed : s.failures[j]? = some (some name))
    (different : i ≠ j) (clean : s.stale = none)
    (hit : routes.lookup name = some skipped.length) (pos : 0 < skipped.length) :
    step s i (.guardedJoin j timed routes) =
      some {s with todo := s.todo.set i handler} := by
  rw [guardedDispatch s i j skipped.length timed routes (skipped ++ handler) name
    caller exit failed different clean hit pos (by simp)]
  simp

theorem savePollResult (s : State) (i j slot : Nat) (rest target : List Op)
    (caller : s.todo[i]? = some (.savePoll j slot :: rest))
    (other : s.todo[j]? = some target) (different : i ≠ j) (clean : s.stale = none) :
    ∃ t, step s i (.savePoll j slot) = some t ∧
      match pollFailure s j target with
      | some name => t = failWorker {s with todo := s.todo.set i rest} i name
      | none =>
        t.polls i slot = some target.isEmpty ∧
        t.handles i slot = some (if target.isEmpty then some j else none) ∧
        ∀ w r, w ≠ i ∨ r ≠ slot → t.polls w r = s.polls w r := by
  have same : (Op.savePoll j slot == Op.savePoll j slot) = true := by
      change ((j == j) && (slot == slot)) = true
      simp
  cases h : pollFailure s j target with
  | some name =>
    refine ⟨failWorker {s with todo := s.todo.set i rest} i name, ?_, rfl⟩
    simp [step, caller, same, clean, other, different, h, guard, bind, Option.bind]
  | none =>
    refine ⟨{s with todo := s.todo.set i rest, handles := fun w r =>
      if i = w ∧ slot = r then some (if target.isEmpty then some j else none) else s.handles w r}, ?_, ?_, ?_, ?_⟩
    · simp [step, h, caller, same, clean, other, different, guard, bind, Option.bind]
    · cases target <;> simp [State.polls]
    · simp
    · intro w r h
      rcases h with h | h <;> simp [State.polls, Ne.symm h]

theorem copiedHandle (s : State) (i src dst : Nat) (rest : List Op) (value : Option Nat)
    (caller : s.todo[i]? = some (.copyHandle src dst :: rest))
    (saved : s.handles i src = some value) (clean : s.stale = none) :
    ∃ t, step s i (.copyHandle src dst) = some t ∧ t.handles i dst = some value ∧
      ∀ w r, w ≠ i ∨ r ≠ dst → t.handles w r = s.handles w r := by
  refine ⟨{s with todo := s.todo.set i rest, handles := fun w r =>
    if i = w ∧ dst = r then some value else s.handles w r}, ?_, ?_, ?_⟩
  · have same : (Op.copyHandle src dst == Op.copyHandle src dst) = true := by
      change ((src == src) && (dst == dst)) = true
      simp
    simp [step, caller, same, clean, saved, guard, bind, Option.bind]
  · simp
  · intro w r h
    rcases h with h | h <;> simp [Ne.symm h]

theorem pendingHandleBlocks (s : State) (i j slot : Nat) (rest todo : List Op) (op : Op)
    (caller : s.todo[i]? = some (.joinSaved slot :: rest))
    (saved : s.handles i slot = some (some j)) (pending : s.todo[j]? = some (op :: todo)) :
    step s i (.joinSaved slot) = none := by
  have blocked : (some (op :: todo) == some ([] : List Op)) = false := rfl
  simp [step, caller, saved, pending, blocked, guard, bind, Option.bind]
  split <;> rfl

theorem joinSavedResult (s : State) (i j slot : Nat) (rest : List Op)
    (caller : s.todo[i]? = some (.joinSaved slot :: rest))
    (exit : s.todo[j]? = some []) (different : i ≠ j) (clean : s.stale = none)
    (saved : s.handles i slot = some (some j)) :
    step s i (.joinSaved slot) = some (match s.failures[j]?.join with
      | some name => failWorker {s with todo := s.todo.set i rest} i name
      | none => {s with todo := s.todo.set i rest}) := by
  have same : (Op.joinSaved slot == Op.joinSaved slot) = true := by
    change (slot == slot) = true
    simp
  simp [step, caller, same, saved, exit, different, clean, guard, bind, Option.bind]

theorem joinSavedPropagates (s : State) (i j slot : Nat) (rest : List Op) (name : String)
    (caller : s.todo[i]? = some (.joinSaved slot :: rest))
    (exit : s.todo[j]? = some []) (failed : s.failures[j]? = some (some name))
    (different : i ≠ j) (clean : s.stale = none)
    (saved : s.handles i slot = some (some j)) :
    step s i (.joinSaved slot) =
      some (failWorker {s with todo := s.todo.set i rest} i name) := by
  have same : (Op.joinSaved slot == Op.joinSaved slot) = true := by
    change (slot == slot) = true
    simp
  simp [step, caller, same, saved, exit, failed, different, clean, guard, bind, Option.bind,
    Option.join]

theorem nilJoinRejected (s : State) (i slot : Nat) (rest : List Op)
    (caller : s.todo[i]? = some (.joinSaved slot :: rest))
    (saved : s.handles i slot = some none) :
    step s i (.joinSaved slot) = none := by
  simp [step, caller, saved, guard, bind, Option.bind]
  split <;> rfl

theorem branchUsesSaved (s : State) (i slot n : Nat) (rest : List Op) (finished : Bool)
    (caller : s.todo[i]? = some (.branchSaved slot n :: rest))
    (saved : s.polls i slot = some finished) (clean : s.stale = none)
    (pos : 0 < n) (bound : n ≤ rest.length) :
    ∃ t, step s i (.branchSaved slot n) = some t ∧
      t.todo[i]? = some (if finished then rest else rest.drop n) := by
  refine ⟨{s with todo := s.todo.set i (if finished then rest else rest.drop n)}, ?_, ?_⟩
  · have same : (Op.branchSaved slot n == Op.branchSaved slot n) = true := by
      change ((slot == slot) && (n == n)) = true
      simp
    simp [step, caller, same, clean, saved, pos, bound, guard, bind, Option.bind]
  · have valid : i < s.todo.length := List.getElem?_eq_some_iff.mp caller |>.choose
    simp [valid]

theorem joinPropagates (s : State) (i j : Nat) (rest : List Op) (name : String)
    (caller : s.todo[i]? = some (.awaitExit j :: rest))
    (exit : s.todo[j]? = some []) (failed : s.failures[j]? = some (some name))
    (different : i ≠ j) (clean : s.stale = none) :
    step s i (.awaitExit j) = some (failWorker {s with todo := s.todo.set i rest} i name) := by
  have same : (Op.awaitExit j == Op.awaitExit j) = true := by
    change (j == j) = true
    simp
  simp [step, caller, same, clean, exit, failed, different, guard, bind, Option.bind, Option.join]

theorem awaitPreservesSaved (s t : State) (i j : Nat)
    (h : step s i (.awaitExit j) = some t) : t.polls = s.polls := by
  cases hc : s.todo[i]? with
  | none => simp [step, hc] at h
  | some ops =>
    cases ops with
    | nil => simp [step, hc] at h
    | cons cmd rest =>
      simp [step, hc, guard, bind, Option.bind] at h
      split at h <;> simp_all
      split at h <;> simp_all
      subst t
      split <;> rfl

theorem branchOnExit (s : State) (i j n : Nat) (rest target : List Op)
    (caller : s.todo[i]? = some (.branchExit j n :: rest))
    (other : s.todo[j]? = some target) (different : i ≠ j) (clean : s.stale = none)
    (pos : 0 < n) (bound : n ≤ rest.length) :
    ∃ t, step s i (.branchExit j n) = some t ∧
      match pollFailure s j target with
      | some name => t = failWorker {s with todo := s.todo.set i rest} i name
      | none =>
        t.todo[i]? = some (if target.isEmpty then rest else rest.drop n) ∧
        t.todo[j]? = some target := by
  have same : (Op.branchExit j n == Op.branchExit j n) = true := by
      change ((j == j) && (n == n)) = true
      simp
  cases h : pollFailure s j target with
  | some name =>
    refine ⟨failWorker {s with todo := s.todo.set i rest} i name, ?_, rfl⟩
    simp [step, caller, same, clean, other, different, h, pos, bound, guard, bind, Option.bind]
  | none =>
    refine ⟨{s with todo := s.todo.set i (if target.isEmpty then rest else rest.drop n)}, ?_, ?_, ?_⟩
    · simp [step, h, caller, same, clean, other, different, pos, bound, guard, bind, Option.bind]
    · have valid : i < s.todo.length := List.getElem?_eq_some_iff.mp caller |>.choose
      simp [valid]
    · simp [different, other]

theorem pollPreservesTarget (s : State) (i j : Nat) (rest target : List Op)
    (caller : s.todo[i]? = some (.pollExit j :: rest))
    (other : s.todo[j]? = some target) (different : i ≠ j) (clean : s.stale = none) :
    ∃ t, step s i (.pollExit j) = some t ∧
      match pollFailure s j target with
      | some name => t = failWorker {s with todo := s.todo.set i rest} i name
      | none =>
        t.todo[i]? = some rest ∧ t.todo[j]? = some target := by
  have same : (Op.pollExit j == Op.pollExit j) = true := by
      change (j == j) = true
      simp
  cases h : pollFailure s j target with
  | some name =>
    refine ⟨failWorker {s with todo := s.todo.set i rest} i name, ?_, rfl⟩
    simp [step, caller, same, clean, other, different, h, guard, bind, Option.bind]
  | none =>
    refine ⟨{s with todo := s.todo.set i rest}, ?_, ?_, ?_⟩
    · simp [step, h, caller, same, clean, other, different, guard, bind, Option.bind]
    · have valid : i < s.todo.length := List.getElem?_eq_some_iff.mp caller |>.choose
      simp [valid]
    · simp [different, other]

theorem joinRequiresExit (s t : State) (i j : Nat)
    (h : step s i (.awaitExit j) = some t) : s.todo[j]? = some [] := by
  cases ht : s.todo[i]? with
  | none => simp [step, ht] at h
  | some ops =>
    cases ops with
    | nil => simp [step, ht] at h
    | cons cmd rest =>
      by_cases pending : s.todo[j]? = some []
      · exact pending
      have blocked : (s.todo[j]? == some []) = false := by
        cases hj : s.todo[j]? with
        | none => rfl
        | some xs =>
          cases xs with
          | nil => exact False.elim (pending hj)
          | cons => rfl
      simp [step, ht, guard, bind, Option.bind, blocked] at h
      split at h <;> simp_all

theorem rollbackPreserves (s t : State) (i : Nat)
    (h : step s i .rollback = some t) :
    t.db = s.db ∧ t.owner = none ∧ t.pending = [] := by
  cases htodo : s.todo[i]? with
  | none => simp [step, htodo] at h
  | some ops =>
    cases ops with
    | nil => simp [step, htodo] at h
    | cons cmd rest =>
      simp [step, htodo, guard, bind, Option.bind] at h
      have cmp : (Op.rollback == Op.commit) = false := rfl
      split at h <;> simp_all
      split at h <;> simp_all
      subst t
      simp

theorem commitPublishes (s t : State) (i : Nat)
    (h : step s i .commit = some t) :
    t.db = s.pending ∧ t.owner = none ∧ t.pending = [] := by
  cases htodo : s.todo[i]? with
  | none => simp [step, htodo] at h
  | some ops =>
    cases ops with
    | nil => simp [step, htodo] at h
    | cons cmd rest =>
      simp [step, htodo, guard, bind, Option.bind] at h
      have cmp : (Op.commit == Op.commit) = true := rfl
      split at h <;> simp_all
      split at h <;> simp_all
      subst t
      simp

end TraceWitness
