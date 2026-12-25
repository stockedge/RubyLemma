namespace Delivery

inductive Phase where
  | absent | callback | outbox | pending | ack | lost
  deriving BEq, DecidableEq

inductive Outcome where
  | ok | crash | retry | drop
  deriving BEq, DecidableEq

inductive Cmd where
  | sql (op : TraceWitness.Op)
  | enqueue (j : Nat) | recover (j : Nat)
  | publish (j : Nat) (choices : List Outcome)
  | once (j : Nat) (choices : List Outcome)
  | attempt (j : Nat) (choices : List Outcome)
  deriving BEq

structure State where
  todo : List (List Cmd)
  core : TraceWitness.State
  mode : Phase
  queue : List Phase
  effects : List Nat
  staged : List Nat := []
  saves : List (List Nat) := []

def initial (tasks : List (List Cmd)) (db : List Int) (mode : Phase) (jobs : Nat) : State :=
  { todo := tasks, mode := mode, queue := List.replicate jobs .absent,
    effects := List.replicate jobs 0,
    core := { (TraceWitness.initial (List.replicate tasks.length []) 0 []) with db := db } }

def put (q : List Phase) (j : Nat) (p : Phase) : Option (List Phase) := do
  guard (q[j]? == some .absent)
  return q.set j p

def effect (once : Bool) (count : Nat) (result : Outcome) : Nat :=
  if result == .ok || result == .crash then
    if once && count > 0 then count else count + 1
  else count

theorem onceBound (results : List Outcome) (n : Nat) (h : n <= 1) :
    results.foldl (effect true) n <= 1 := by
  induction results generalizing n with
  | nil => exact h
  | cons r rs ih =>
    apply ih
    cases n with
    | zero => cases r <;> decide
    | succ n => have : n = 0 := by omega
                subst n
                cases r <;> decide

def nextPhase (p : Phase) (r : Outcome) : Phase :=
  if p != .pending then p else
    if r == .ok then .ack else if r == .drop then .lost else .pending

-- One published job, with the same phase and effect functions as step.
def stream (r : Nat -> Outcome) : Nat -> Prod Phase Nat
  | 0 => (.pending, 0)
  | n+1 =>
    let (p,c) := stream r n
    (nextPhase p (r n), if p == .pending then effect true c (r n) else c)

theorem beforeSuccess (r : Nat -> Outcome) (k : Nat)
    (h : forall i, i < k -> r i = .retry ∨ r i = .crash) :
    stream r k = (.pending,0) ∨ stream r k = (.pending,1) := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    have prev := ih (fun i hi => h i (by omega))
    rcases prev with a | a <;> rcases h k (by omega) with b | b <;>
      (rw [stream, a, b]; decide)

theorem stableAck (r : Nat -> Outcome) (k : Nat)
    (h : forall i, i < k -> r i = .retry ∨ r i = .crash)
    (ok : r k = .ok) (n : Nat) (later : k < n) :
    stream r n = (.ack,1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : n = k
    . subst n
      rcases beforeSuccess r k h with a | a <;> (rw [stream, a, ok]; rfl)
    . rw [stream, ih (by omega)]; rfl

theorem ackRequiresSuccess (r : Nat -> Outcome) (n : Nat)
    (ack : (stream r n).1 = .ack) : Exists fun i => i < n ∧ r i = .ok := by
  induction n with
  | zero => cases ack
  | succ n ih =>
    have prior : nextPhase (stream r n).1 (r n) = .ack := ack
    have stepAck : forall p x, nextPhase p x = .ack -> p = .ack ∨ x = .ok := by
      intro p x
      cases p <;> cases x <;> decide
    rcases stepAck _ _ prior with prev | ok
    . obtain ⟨i,lt,h⟩ := ih prev
      exact ⟨i, by omega, h⟩
    . exact ⟨n, by omega, ok⟩

theorem endlessRetry (n : Nat) : stream (fun _ => .retry) n = (.pending,0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stream, ih]; rfl

theorem endlessCrash (n : Nat) : stream (fun _ => .crash) (n+1) = (.pending,1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stream, ih]; rfl

theorem permanentDrop (r : Nat -> Outcome) (k : Nat)
    (h : forall i, i < k -> r i = .retry ∨ r i = .crash)
    (drop : r k = .drop) (n : Nat) (later : k < n) :
    (stream r n).1 = .lost := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : n = k
    . subst n
      rcases beforeSuccess r k h with a | a <;> (rw [stream, a, drop]; rfl)
    . have prev := ih (by omega)
      rw [stream]
      cases e : stream r n with
      | mk p c =>
        rw [e] at prev
        change p = .lost at prev
        subst p
        rfl

def step (s : State) (i : Nat) (out : Option Outcome) : Option State := do
  let cmd :: rest <- s.todo[i]? | none
  let t := {s with todo := s.todo.set i rest}
  match cmd with
  | .sql op =>
    guard out.isNone
    let core <- TraceWitness.step {s.core with todo := s.core.todo.set i [op]} i op
    let u := {t with core := core}
    match op with
    | .commit =>
      let q <- s.staged.foldlM (fun q j => put q j s.mode) s.queue
      return {u with staged := [], queue := q}
    | .rollback => return {u with staged := []}
    | .savepoint => return {u with saves := s.staged :: s.saves}
    | .release | .rollbackTo =>
      let saved :: tail := s.saves | none
      return {u with saves := tail, staged := if op == .release then s.staged else saved}
    | _ => return u
  | .enqueue j =>
    guard out.isNone
    if s.core.owner == some i then return {t with staged := j :: s.staged}
    guard s.core.owner.isNone
    let q <- put s.queue j .pending
    return {t with queue := q}
  | .recover j =>
    guard (out.isNone && s.queue[j]? == some .outbox)
    return {t with queue := s.queue.set j .pending}
  | .publish j choices =>
    let p <- s.queue[j]?
    guard (p != .absent)
    if p != s.mode then
      guard out.isNone
      return t
    let r <- out
    guard (choices.contains r)
    if r == .ok then return {t with queue := s.queue.set j .pending}
    guard (r == .crash)
    return {t with queue := s.queue.map (fun x => if x == .callback then .lost else x)}
  | .attempt j choices | .once j choices =>
    let p <- s.queue[j]?
    guard (p != .absent && p != .callback && p != .outbox)
    if p != .pending then
      guard out.isNone
      return t
    let r <- out
    guard (choices.contains r)
    let n <- s.effects[j]?
    let count := effect (cmd == .once j choices) n r
    let next := nextPhase p r
    return {t with queue := s.queue.set j next, effects := s.effects.set j count}

def run : State -> List (Prod Nat (Option Outcome)) -> Option State
  | s, [] => some s
  | s, (i,r) :: rest => (step s i r).bind fun t => run t rest

end Delivery
