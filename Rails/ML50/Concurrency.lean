import Init.Data.List.Basic

/-!
# ML50-15 Concurrency IR semantics

A finite two-thread shared-memory model used by the Ruby Concurrency IR tests.
It is intentionally small: two threads, one shared counter, read/write registers,
and an abstract exclusive lock. The module proves:

* a concrete lost-update schedule yields `x = 1`;
* a serial or mutex-ordered schedule yields `x = 2`;
* a second lock acquisition is blocked while the lock is held;
* safety (`x <= 2`) does not imply liveness (all threads terminated);
* a read/write conflict is detected.

The model is sequential consistency only. It is not the Ruby VM, a CPU memory
model, or a DBMS lock manager.
-/

namespace Rails.ML50.Concurrency

inductive ThreadId where
  | t1
  | t2
  deriving DecidableEq, Repr

inductive Op where
  | read (thread : ThreadId)
  | write (thread : ThreadId)
  | lock (thread : ThreadId)
  | unlock (thread : ThreadId)
  deriving DecidableEq, Repr

structure State where
  x : Nat
  a : Nat
  b : Nat
  pc1 : Nat
  pc2 : Nat
  owner : Option ThreadId
  deriving DecidableEq, Repr

def initial : State :=
  { x := 0, a := 0, b := 0, pc1 := 0, pc2 := 0, owner := none }

/-- One transition. A read/write is enabled only at that thread's current
    program point; a lock is enabled only when free; unlock requires
    ownership. -/
def step (state : State) : Op -> Option State
  | .read .t1 =>
      if state.pc1 = 0 then
        some { state with a := state.x, pc1 := 1 }
      else none
  | .write .t1 =>
      if state.pc1 = 1 then
        some { state with x := state.a + 1, pc1 := 2 }
      else none
  | .read .t2 =>
      if state.pc2 = 0 then
        some { state with b := state.x, pc2 := 1 }
      else none
  | .write .t2 =>
      if state.pc2 = 1 then
        some { state with x := state.b + 1, pc2 := 2 }
      else none
  | .lock .t1 =>
      if state.owner = none then some { state with owner := some .t1 } else none
  | .unlock .t1 =>
      if state.owner = some .t1 then some { state with owner := none } else none
  | .lock .t2 =>
      if state.owner = none then some { state with owner := some .t2 } else none
  | .unlock .t2 =>
      if state.owner = some .t2 then some { state with owner := none } else none

def run (state : State) : List Op -> Option State
  | [] => some state
  | op :: rest => do
      let next <- step state op
      run next rest

def completed (state : State) : Bool :=
  state.pc1 = 2 && state.pc2 = 2

def safety (state : State) : Bool :=
  state.x <= 2

/-- Both threads read 0 before either writes: the later write erases the first
    increment. This is the constructive lost-update counterexample. -/
def lostUpdateSchedule : List Op :=
  [.read .t1, .read .t2, .write .t1, .write .t2]

/-- A serial schedule applies one increment at a time. -/
def serialSchedule : List Op :=
  [.read .t1, .write .t1, .read .t2, .write .t2]

/-- The same two increments under an exclusive lock. -/
def mutexSchedule : List Op :=
  [ .lock .t1, .read .t1, .write .t1, .unlock .t1
  , .lock .t2, .read .t2, .write .t2, .unlock .t2 ]

def lostUpdateState : State :=
  { x := 1, a := 0, b := 0, pc1 := 2, pc2 := 2, owner := none }

def serialState : State :=
  { x := 2, a := 0, b := 1, pc1 := 2, pc2 := 2, owner := none }

def mutexState : State :=
  { x := 2, a := 0, b := 1, pc1 := 2, pc2 := 2, owner := none }

theorem lost_update_counterexample :
    run initial lostUpdateSchedule = some lostUpdateState := by
  rfl

theorem lost_update_violates_expected_final :
    lostUpdateState.x ≠ 2 := by
  decide

theorem serial_schedule_preserves_both_increments :
    run initial serialSchedule = some serialState := by
  rfl

theorem mutex_schedule_preserves_both_increments :
    run initial mutexSchedule = some mutexState := by
  rfl

/-- A second exclusive lock cannot be acquired while the first owner holds it. -/
theorem second_lock_blocked :
    step { initial with owner := some .t1 } (.lock .t2) = none := by
  rfl

/-- A read/write conflict is the basic race pattern. -/
def conflicts : Op -> Op -> Bool
  | .read .t1, .write .t2 => true
  | .read .t2, .write .t1 => true
  | .write .t1, .read .t2 => true
  | .write .t2, .read .t1 => true
  | .write .t1, .write .t2 => true
  | .write .t2, .write .t1 => true
  | _, _ => false

theorem read_write_conflict_detected :
    conflicts (.read .t1) (.write .t2) = true := by
  rfl

theorem write_write_conflict_detected :
    conflicts (.write .t1) (.write .t2) = true := by
  rfl

theorem read_read_not_conflicting :
    conflicts (.read .t1) (.read .t2) = false := by
  rfl

/-- One thread can finish while the other is never scheduled. The state remains
    within the safety bound but is not live. This is why safety and liveness are
    reported separately. -/
def starvedState : State :=
  { x := 1, a := 0, b := 0, pc1 := 2, pc2 := 0, owner := none }

def starvedSchedule : List Op :=
  [.read .t1, .write .t1]

theorem starved_schedule_executes :
    run initial starvedSchedule = some starvedState := by
  rfl

theorem safe_but_not_live :
    safety starvedState = true ∧ completed starvedState = false := by
  decide

theorem fair_schedule_is_live :
    (match run initial serialSchedule with
     | some state => completed state
     | none => false) = true := by
  rfl

end Rails.ML50.Concurrency
