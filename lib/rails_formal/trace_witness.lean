import Std

namespace TraceWitness

inductive Op where
  | lock (k : Nat) | unlock (k : Nat)
  | read (k : Nat) | write (k : Nat)
  | inc (n : Int) | add (k : Nat) (n : Int)
  | startTx | commit | rollback | savepoint | release | rollbackTo | dbAdd (k : Nat) (n : Int)
  deriving DecidableEq, BEq

structure State where
  todo : List (List Op)
  locks : List (Option Nat)
  cells : List (Int × Nat)
  regs : List (Option (Int × Nat × Nat))
  stale : Option Nat := none
  db : List Int := []
  owner : Option Nat := none
  pending : List Int := []
  saves : List (List Int) := []

def initial (programs : List (List Op)) (n : Nat) (values : List Int) : State :=
  { todo := programs, locks := List.replicate n none,
    cells := values.map (fun x => (x, 0)), regs := List.replicate programs.length none }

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
  | .lock k =>
    guard (s.locks[k]? == some none)
    return {t with locks := s.locks.set k (some i)}
  | .unlock k =>
    guard (s.locks[k]? == some (some i))
    return {t with locks := s.locks.set k none}
  | .read k =>
    let (v, ver) <- s.cells[k]?
    return {t with regs := s.regs.set i (some (v,k,ver))}
  | .inc n =>
    let some (v,k,ver) <- s.regs[i]? | none
    return {t with regs := s.regs.set i (some (v+n,k,ver))}
  | .add k n =>
    let (v, ver) <- s.cells[k]?
    return {t with cells := s.cells.set k (v+n,ver+1)}
  | .write k =>
    let some (v,src,old) <- s.regs[i]? | none
    let (_, ver) <- s.cells[k]?
    return {t with cells := s.cells.set k (v,ver+1),
                   regs := s.regs.set i (some (v,k,ver+1)),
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
        | .startTx | .dbAdd .. => k == s.locks.length && s.owner == some j
        | _ => false
      | none => false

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
