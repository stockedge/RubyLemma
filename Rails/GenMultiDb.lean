import Std

namespace GenMultiDb

structure ClusterState where
  dbA : Int
  dbB : Int
  sagaLog : Nat → Option (Int × Bool)

def commitA (s : ClusterState) (amt : Int) : ClusterState :=
  { s with dbA := s.dbA - amt }

def sagaBeginA (s : ClusterState) (id : Nat) (amt : Int) : ClusterState :=
  { dbA := s.dbA - amt
    dbB := s.dbB
    sagaLog := fun k => if k = id then some (amt, false) else s.sagaLog k }

def sagaCommitB (s : ClusterState) (amt : Int) : ClusterState :=
  { s with dbB := s.dbB + amt }

def sagaCompensateA (s : ClusterState) (id : Nat) : ClusterState :=
  match s.sagaLog id with
  | some (amt, false) =>
      { dbA := s.dbA + amt
        dbB := s.dbB
        sagaLog := fun k => if k = id then some (amt, true) else s.sagaLog k }
  | _ => s

theorem naive_dual_commit_torn_state (s : ClusterState) (amt : Int) (h : amt ≠ 0) :
    (commitA s amt).dbA + (commitA s amt).dbB ≠ s.dbA + s.dbB := by
  simp [commitA]
  intro heq
  apply h
  omega

theorem saga_compensation_restores_total (s : ClusterState) (id : Nat) (amt : Int) :
    (sagaCompensateA (sagaBeginA s id amt) id).dbA +
    (sagaCompensateA (sagaBeginA s id amt) id).dbB = s.dbA + s.dbB := by
  simp [sagaCompensateA, sagaBeginA]

theorem sagaCompensateA_idempotent (s : ClusterState) (id : Nat) :
    sagaCompensateA (sagaCompensateA s id) id = sagaCompensateA s id := by
  unfold sagaCompensateA
  cases h : s.sagaLog id with
  | none => simp [h]
  | some p =>
      obtain ⟨amt, compensated⟩ := p
      cases compensated <;> simp [h]

def compensateN (s : ClusterState) (id : Nat) : Nat → ClusterState
  | 0 => s
  | n + 1 => sagaCompensateA (compensateN s id n) id

theorem saga_compensation_idempotent (s : ClusterState) (id : Nat) (n : Nat) :
    compensateN s id (n + 1) = sagaCompensateA s id := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
      show sagaCompensateA (compensateN s id (n + 1)) id = sagaCompensateA s id
      rw [ih s]
      exact sagaCompensateA_idempotent s id

theorem saga_intermediate_inconsistency_visible (s : ClusterState) (id : Nat) (amt : Int)
    (h : amt > 0) :
    (sagaBeginA s id amt).dbA + (sagaBeginA s id amt).dbB < s.dbA + s.dbB := by
  simp [sagaBeginA]
  omega

inductive Shard where
  | a
  | b
  deriving DecidableEq

def applyOnA (snapA snapB amt minTotal : Int) (s : ClusterState) : ClusterState :=
  if snapA + snapB - amt ≥ minTotal then
    { s with dbA := s.dbA - amt }
  else
    s

def applyOnB (snapA snapB amt minTotal : Int) (s : ClusterState) : ClusterState :=
  if snapA + snapB - amt ≥ minTotal then
    { s with dbB := s.dbB - amt }
  else
    s

theorem cross_db_write_skew_exists :
    let init : ClusterState := ⟨6, 6, fun _ => none⟩
    let snapA : Int := 6
    let snapB : Int := 6
    let minTotal : Int := 6
    let debit : Int := 5
    let t1 := applyOnA snapA snapB debit minTotal init
    let t2 := applyOnB snapA snapB debit minTotal t1
    init.dbA + init.dbB ≥ minTotal ∧
    t1.dbA + t1.dbB ≥ minTotal ∧
    t1.dbA = 1 ∧ t1.dbB = 6 ∧
    t2.dbA = 1 ∧ t2.dbB = 1 ∧
    t2.dbA + t2.dbB < minTotal := by
  decide +kernel

def serializedStep (minTotal : Int) (req : Shard × Int) (s : ClusterState) : ClusterState :=
  let amt := req.2
  if s.dbA + s.dbB - amt ≥ minTotal then
    match req.1 with
    | .a => { s with dbA := s.dbA - amt }
    | .b => { s with dbB := s.dbB - amt }
  else
    s

def runSerialized (minTotal : Int) : List (Shard × Int) → ClusterState → ClusterState
  | [], s => s
  | req :: rest, s => runSerialized minTotal rest (serializedStep minTotal req s)

theorem serializedStep_preserves (minTotal : Int) (req : Shard × Int) (s : ClusterState)
    (h : s.dbA + s.dbB ≥ minTotal) :
    (serializedStep minTotal req s).dbA + (serializedStep minTotal req s).dbB ≥ minTotal := by
  obtain ⟨shard, amt⟩ := req
  simp only [serializedStep]
  by_cases hg : s.dbA + s.dbB - amt ≥ minTotal
  · simp [hg]
    cases shard with
    | a => simp; omega
    | b => simp; omega
  · simp [hg]
    exact h

theorem serialized_cross_db_preserves_invariant (minTotal : Int) (s : ClusterState)
    (reqs : List (Shard × Int)) (h : s.dbA + s.dbB ≥ minTotal) :
    (runSerialized minTotal reqs s).dbA + (runSerialized minTotal reqs s).dbB ≥ minTotal := by
  induction reqs generalizing s with
  | nil => exact h
  | cons req rest ih =>
      exact ih (serializedStep minTotal req s) (serializedStep_preserves minTotal req s h)

end GenMultiDb
