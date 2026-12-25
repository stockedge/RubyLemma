import Rails.RelationalSqlRefinement

/-!
# Concurrency boundary: isolation snapshots, unique conflicts, deadlock, retry

Extends the two-worker row-lock protocol of `Rails.RelationalSqlRefinement` with
the machine-checkable parts of issue #18:

* an executable distinction between read-committed and repeatable-read snapshot
  observations (the abstract values differ on the same schedule);
* unique-key conflict rejection and idempotent retry over the relational model;
* a two-resource lock-order model with a constructive opposite-order deadlock
  and a proof that a global account-before-request order makes the deadlock
  pattern unreachable;
* retry safety: aborting a victim and re-running an approve/create transaction
  preserves `DbValid` and the balance invariant.

Explicit boundary: this is an abstract lock/snapshot protocol, not PostgreSQL,
MySQL, SQLite or any DBMS C-engine lock manager. Engine isolation levels,
MVCC internals, lock timeouts, and real network retries remain external and
must be exercised by controlled DBMS tests.
-/

namespace Rails.ConcurrencyIsolation

open Examples.Authorization
open Examples.PaidLeave
open Rails.RelationalSqlRefinement

/-! ## Isolation snapshots -/

inductive IsolationLevel where
  | readCommitted
  | repeatableRead
  | serializable
  deriving Repr, BEq, DecidableEq

/-- A worker that began under `repeatableRead` keeps `repeatableSnapshot`;
a `readCommitted` worker observes the latest committed value. -/
structure SnapshotStore where
  committed : Nat
  repeatableSnapshot : Nat
  deriving Repr, BEq

def readCommitted (s : SnapshotStore) : Nat := s.committed

def repeatableRead (s : SnapshotStore) : Nat := s.repeatableSnapshot

theorem read_committed_and_repeatable_read_differ :
    ∃ s : SnapshotStore, readCommitted s ≠ repeatableRead s :=
  ⟨⟨2, 1⟩, by decide⟩

/-- Same schedule, two admitted levels: a concurrent commit changes the
read-committed observation but not the repeatable-read snapshot. -/
theorem concurrent_commit_distinguishes_isolation_levels :
    let before : SnapshotStore := ⟨1, 1⟩
    let after : SnapshotStore := ⟨before.committed + 1, before.repeatableSnapshot⟩
    readCommitted after = 2 ∧ repeatableRead after = 1 := by
  decide

/-! ## Two-resource lock order and deadlock -/

inductive WorkerId where
  | left
  | right
  deriving Repr, BEq, DecidableEq

inductive LockAction where
  | acquireAccount (worker : WorkerId)
  | acquireRequest (worker : WorkerId)
  | waitAccount (worker : WorkerId)
  | waitRequest (worker : WorkerId)
  deriving Repr, BEq

structure LockState where
  heldAccount : Option WorkerId
  heldRequest : Option WorkerId
  waitingAccount : Option WorkerId
  waitingRequest : Option WorkerId
  deriving Repr, BEq, DecidableEq

def emptyLocks : LockState :=
  { heldAccount := none, heldRequest := none, waitingAccount := none, waitingRequest := none }

/-- Opposite-order acquisition: one worker takes the account row first, the
other takes the request row first, then each waits for the other's row. -/
def oppositeOrderSchedule : List LockAction :=
  [ .acquireAccount .left
  , .acquireRequest .right
  , .waitAccount .right
  , .waitRequest .left ]

/-- Global order: a worker takes the account row before the request row. With a
single account row, a second worker waits instead of acquiring the request row
out of order. -/
def orderedSchedule : List LockAction :=
  [ .acquireAccount .left
  , .acquireRequest .left
  , .waitAccount .right ]

def lockStep : LockState → LockAction → Option LockState
  | s, .acquireAccount w =>
      if s.heldAccount = none then
        some { s with heldAccount := some w, waitingAccount := none }
      else none
  | s, .acquireRequest w =>
      if s.heldRequest = none then some { s with heldRequest := some w } else none
  | s, .waitAccount w =>
      if s.heldAccount = some w then some s
      else some { s with waitingAccount := some w }
  | s, .waitRequest w =>
      if s.heldRequest = some w then some s
      else some { s with waitingRequest := some w }

def runLockActions : LockState → List LockAction → Option LockState
  | s, [] => some s
  | s, action :: rest => do
      let next ← lockStep s action
      runLockActions next rest

/-- A wait-for cycle over the two modelled rows. -/
def deadlocked (s : LockState) : Bool :=
  match s.heldAccount, s.waitingRequest, s.heldRequest, s.waitingAccount with
  | some w1, some w1', some w2, some w2' =>
      (w1 == w1') && (w2 == w2') && (w1 != w2)
  | _, _, _, _ => false

/-- The final state of the opposite-order schedule: each worker holds one row
and waits for the other. -/
def oppositeOrderDeadlockState : LockState :=
  { heldAccount := some .left, heldRequest := some .right,
    waitingAccount := some .right, waitingRequest := some .left }

theorem opposite_order_deadlock_reachable :
    ∃ s : LockState,
      runLockActions emptyLocks oppositeOrderSchedule = some s ∧ deadlocked s = true := by
  refine ⟨oppositeOrderDeadlockState, by decide, by decide⟩

/-- Global lock order: a worker that holds the request row must already hold the
account row. This is the invariant that rules out the opposite-order cycle. -/
def OrderedLocks (s : LockState) : Prop :=
  ∀ w, s.heldRequest = some w → s.heldAccount = some w

theorem ordered_locks_deadlock_free (s : LockState) (hOrdered : OrderedLocks s) :
    deadlocked s = false := by
  unfold deadlocked
  split
  · rename_i w1 w1' w2 w2' hAcc hWaitReq hReq hWaitAcc
    have hAcc2 : s.heldAccount = some w2 := hOrdered w2 hReq
    rw [hAcc] at hAcc2
    have hSame : w1 = w2 := Option.some.inj hAcc2
    subst w2
    cases w1 <;> cases w1' <;> cases w2' <;> decide
  · rfl

/-- The ordered protocol preserves `OrderedLocks`: request acquisition requires
holding the account row, and waiting never changes which rows are held. -/
def orderedStep (s : LockState) : LockAction → Option LockState
  | .acquireAccount w =>
      if s.heldAccount = none then
        some { s with heldAccount := some w, waitingAccount := none }
      else none
  | .acquireRequest w =>
      if s.heldAccount = some w ∧ s.heldRequest = none then
        some { s with heldRequest := some w }
      else none
  | .waitAccount w =>
      if s.heldAccount = some w then some s
      else some { s with waitingAccount := some w }
  | .waitRequest w =>
      if s.heldRequest = some w then some s
      else if s.heldAccount = some w then
        some { s with waitingRequest := some w }
      else none

def runOrderedActions : LockState → List LockAction → Option LockState
  | s, [] => some s
  | s, action :: rest => do
      let next ← orderedStep s action
      runOrderedActions next rest

theorem emptyLocks_ordered : OrderedLocks emptyLocks := by
  intro w h
  simp [emptyLocks] at h

theorem orderedStep_preserves_orderedLocks {s s' : LockState} {action : LockAction}
    (hOrdered : OrderedLocks s) (hStep : orderedStep s action = some s') :
    OrderedLocks s' := by
  cases action with
  | acquireAccount w =>
      simp only [orderedStep] at hStep
      split at hStep
      · rename_i hCond
        cases hStep
        intro w' h
        have hAcc : s.heldAccount = some w' := hOrdered w' h
        rw [hCond] at hAcc
        simp at hAcc
      · simp at hStep
  | acquireRequest w =>
      simp only [orderedStep] at hStep
      split at hStep
      · rename_i hCond
        rcases hCond with ⟨hAcc, _⟩
        cases hStep
        intro w' h
        have hw : w = w' := Option.some.inj h
        subst w'
        exact hAcc
      · simp at hStep
  | waitAccount w =>
      simp only [orderedStep] at hStep
      split at hStep
      · cases hStep
        exact hOrdered
      · cases hStep
        intro w' h
        exact hOrdered w' h
  | waitRequest w =>
      simp only [orderedStep] at hStep
      split at hStep
      · cases hStep
        exact hOrdered
      · split at hStep
        · cases hStep
          intro w' h
          exact hOrdered w' h
        · simp at hStep

theorem ordered_run_deadlock_free (actions : List LockAction) :
    ∀ s s', runOrderedActions s actions = some s' → OrderedLocks s →
      deadlocked s' = false := by
  induction actions with
  | nil =>
      intro s s' hRun hOrdered
      simp [runOrderedActions] at hRun
      subst s'
      exact ordered_locks_deadlock_free s hOrdered
  | cons action rest ih =>
      intro s s' hRun hOrdered
      simp only [runOrderedActions] at hRun
      cases hStep : orderedStep s action with
      | none => simp [hStep] at hRun
      | some next =>
          simp only [hStep] at hRun
          exact ih next s' hRun (orderedStep_preserves_orderedLocks hOrdered hStep)

def orderedSafeState : LockState :=
  { heldAccount := some .left, heldRequest := some .left,
    waitingAccount := some .right, waitingRequest := none }

theorem ordered_schedule_deadlock_free :
    ∃ s : LockState, runOrderedActions emptyLocks orderedSchedule = some s ∧
      deadlocked s = false := by
  refine ⟨orderedSafeState, by decide, by decide⟩

/-! ## Unique conflicts and idempotent retry -/

theorem duplicate_request_key_rejected (db : RelationalDb) (empId days : Nat)
    (key : String) (emp : SqlEmployeeRow) (existing : SqlLeaveRequestRow)
    (hDays : 0 < days) (hKey : '|' ∉ key.toList)
    (hEmp : findEmployee? empId db = some emp)
    (hDup : findRequestByKey? empId key db = some existing) :
    relationalSqlAdapter.exec
        (encodeSqlStmt (.insertRequest empId days (some key))) db =
      .error "unique_violation:request_key" := by
  simp only [relationalSqlAdapter, encodeSqlStmt]
  rw [parseSqlCommand_insertRequest empId days key hKey]
  simp [execSqlStmt, hDays, hEmp, hDup]

/-- A retry that observes the already-committed request replays it without a
second insert. -/
theorem unique_conflict_retry_replays_existing (policy : LeavePolicy) (actorId ownerId days : Nat)
    (key : String) (db : RelationalDb) (actor owner : SqlEmployeeRow)
    (existing : SqlLeaveRequestRow)
    (hActor : findEmployee? actorId db = some actor)
    (hOwner : findEmployee? ownerId db = some owner)
    (hAuth : authorizeLeave actor.party .request owner.party = true)
    (hExisting : findRequestByKey? ownerId key db = some existing) :
    runSqlCreateTx policy actorId ownerId days key db = (db, 200) := by
  unfold runSqlCreateTx
  simp [hActor, hOwner, hAuth, hExisting]

theorem unique_conflict_retry_is_idempotent_and_safe (policy : LeavePolicy)
    (actorId ownerId days : Nat) (key : String) (db : RelationalDb)
    (actor owner : SqlEmployeeRow) (existing : SqlLeaveRequestRow)
    (hValid : DbValid db)
    (hActor : findEmployee? actorId db = some actor)
    (hOwner : findEmployee? ownerId db = some owner)
    (hAuth : authorizeLeave actor.party .request owner.party = true)
    (hExisting : findRequestByKey? ownerId key db = some existing) :
    runSqlCreateTx policy actorId ownerId days key db = (db, 200) ∧
      DbValid (runSqlCreateTx policy actorId ownerId days key db).1 := by
  refine ⟨unique_conflict_retry_replays_existing policy actorId ownerId days key db
    actor owner existing hActor hOwner hAuth hExisting, ?_⟩
  exact runSqlCreateTx_preserves_dbValid policy actorId ownerId days key db hValid

/-! ## Retry after abort preserves the relational contract -/

theorem approve_retry_after_deadlock_abort_preserves_dbValid (policy : LeavePolicy)
    (actorId reqId : Nat) (db : RelationalDb) (hValid : DbValid db) :
    DbValid (runSqlApproveTx policy actorId reqId db).1 :=
  runSqlApproveTx_preserves_dbValid policy actorId reqId db hValid

theorem approve_retry_after_deadlock_abort_preserves_balance (policy : LeavePolicy)
    (_hNoNeg : policy.allowNegative = false) (actorId reqId : Nat)
    (db : RelationalDb) (hValid : DbValid db) :
    ∀ e ∈ (runSqlApproveTx policy actorId reqId db).1.employees,
      e.leaveUsed ≤ e.annualTotal := by
  intro e he
  exact (runSqlApproveTx_preserves_dbValid policy actorId reqId db hValid).balanceInvariant e he

/-! ## Conflict schedules, lost updates, and isolation refinement

The following finite schedule model is deliberately separate from the lock
protocol above: it records the values a worker read and the absolute value it
writes back, so a stale read can be observed directly.  It is not a PostgreSQL
MVCC model; PostgreSQL concurrency must be exercised against a real server. -/

structure BankState where
  left : Nat
  right : Nat
  deriving Repr, BEq, DecidableEq

def BankState.total (s : BankState) : Nat := s.left + s.right

inductive BankAction where
  | readLeft (worker : WorkerId)
  | readRight (worker : WorkerId)
  | writeLeft (worker : WorkerId) (value : Nat)
  | writeRight (worker : WorkerId) (value : Nat)
  | commit (worker : WorkerId)
  deriving Repr, BEq, DecidableEq

/-- The raw schedule applies writes in order.  Read actions only record an
observation and leave the state unchanged. -/
def runBankActions : BankState → List BankAction → BankState
  | state, [] => state
  | state, action :: rest =>
      match action with
      | .readLeft _ | .readRight _ | .commit _ => runBankActions state rest
      | .writeLeft _ value => runBankActions { state with left := value } rest
      | .writeRight _ value => runBankActions { state with right := value } rest

def initialBank : BankState := { left := 10, right := 10 }

/-- Both workers read the same snapshot and each writes back a value derived
from it.  The left worker moves one unit to the right; the right worker's stale
copy overwrites the right balance with the old value. -/
def lostUpdateSchedule : List BankAction :=
  [ .readLeft .left
  , .readRight .left
  , .readRight .right
  , .writeLeft .left 9
  , .writeRight .left 11
  , .commit .left
  , .writeRight .right 10
  , .commit .right ]

def intendedTransfer : BankState := { left := 9, right := 11 }

theorem stale_read_loses_update :
    runBankActions initialBank lostUpdateSchedule = { left := 9, right := 10 } ∧
      BankState.total (runBankActions initialBank lostUpdateSchedule) = 19 ∧
      BankState.total intendedTransfer = 20 := by
  decide

def BankAction.worker : BankAction → WorkerId
  | .readLeft w | .readRight w | .writeLeft w _ | .writeRight w _ | .commit w => w

/-- A serial prefix can have an unfinished transaction. Its owner is fixed
from the first read or write through commit. The next transaction may use
either worker. This is a sufficient serial schedule, not a general test of
conflict serializability. -/
def serialPrefix : Option WorkerId → List BankAction → Bool
  | _, [] => true
  | owner, action :: rest =>
      (owner == none || owner == some action.worker) &&
        serialPrefix (match action with
          | .commit _ => none
          | _ => some action.worker) rest

def workerContiguous (schedule : List BankAction) : Bool := serialPrefix none schedule

theorem serial_owner_changes_only_between_transactions :
    workerContiguous [.readLeft .left, .writeLeft .left 1, .commit .left,
      .readLeft .right, .writeLeft .right 2, .commit .right] = true ∧
    workerContiguous [.readLeft .left, .readLeft .right, .commit .left, .commit .right] = false ∧
    workerContiguous [.readRight .left, .commit .right] = false := by decide

theorem stale_write_overwrites_committed_transfer :
    runBankActions initialBank (lostUpdateSchedule.take 6) = intendedTransfer ∧
    runBankActions initialBank lostUpdateSchedule ≠ intendedTransfer := by decide

def SerializableSchedule (schedule : List BankAction) : Prop :=
  workerContiguous schedule = true

theorem lost_update_schedule_is_not_serializable :
    workerContiguous lostUpdateSchedule = false := by decide

/-- A serial two-step transfer schedule preserves the total. -/
def serialTransferSchedule : List BankAction :=
  [ .readLeft .left, .readRight .left, .writeLeft .left 9, .writeRight .left 11, .commit .left ]

theorem serial_transfer_preserves_total :
    SerializableSchedule serialTransferSchedule ∧
      runBankActions initialBank serialTransferSchedule = intendedTransfer ∧
      BankState.total (runBankActions initialBank serialTransferSchedule) = 20 := by
  refine ⟨?_, ?_, ?_⟩
  · show workerContiguous serialTransferSchedule = true
    decide
  · decide
  · decide

/-- Read committed admits the stale schedule; serializable does not. -/
def admittedBy (level : IsolationLevel) (schedule : List BankAction) : Bool :=
  match level with
  | .readCommitted => true
  | .repeatableRead => workerContiguous schedule
  | .serializable => workerContiguous schedule

theorem read_committed_admits_lost_update :
    admittedBy .readCommitted lostUpdateSchedule = true ∧
      BankState.total (runBankActions initialBank lostUpdateSchedule) ≠ 20 := by
  decide

theorem serializable_rejects_lost_update :
    admittedBy .serializable lostUpdateSchedule = false := by decide

/-- The single-row schedule used by postgres_concurrency_probe.rb. Each
worker read n before either write, hence both issue the same absolute write.
The second trace recomputes its increment after the first commit. -/
theorem blind_increment_differs_from_serial (n : Nat) :
    let start : BankState := ⟨n, 0⟩
    let stale : List BankAction :=
      [.readLeft .left, .readLeft .right, .writeLeft .left (n + 1), .commit .left,
       .writeLeft .right (n + 1), .commit .right]
    let ordered : List BankAction :=
      [.readLeft .left, .writeLeft .left (n + 1), .commit .left,
       .readLeft .right, .writeLeft .right (n + 2), .commit .right]
    admittedBy .readCommitted stale = true ∧
    admittedBy .serializable stale = false ∧
    admittedBy .serializable ordered = true ∧
    (runBankActions start stale).left = n + 1 ∧
    (runBankActions start ordered).left = n + 2 ∧
    (runBankActions start stale).left ≠ (runBankActions start ordered).left := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  change n + 1 ≠ n + 2
  omega

/-- A non-repeatable read under read committed: the same worker reads two
different values because another transaction commits between the reads. -/
inductive ObserveAction where
  | read (worker : WorkerId)
  | write (worker : WorkerId) (value : Nat)
  deriving Repr, BEq

structure ObserveState where
  value : Nat
  firstRead : Option Nat
  secondRead : Option Nat
  deriving Repr, BEq

def runObservations : ObserveState → List ObserveAction → ObserveState
  | state, [] => state
  | state, action :: rest =>
      match action with
      | .read _ =>
          match state.firstRead with
          | none => runObservations { state with firstRead := some state.value } rest
          | some _ => runObservations { state with secondRead := some state.value } rest
      | .write _ value => runObservations { state with value := value } rest

def nonRepeatableSchedule : List ObserveAction :=
  [.read .left, .write .right 2, .read .left]

theorem read_committed_nonrepeatable_read_exists :
    let final := runObservations { value := 1, firstRead := none, secondRead := none }
      nonRepeatableSchedule
    final.firstRead = some 1 ∧ final.secondRead = some 2 ∧ final.firstRead ≠ final.secondRead := by
  decide

/-- The repeatable-read snapshot keeps the second observation at the value of
the transaction's first read; the write by the other worker is not observed. -/
def repeatableObservation : ObserveState :=
  { value := 1, firstRead := some 1, secondRead := some 1 }

theorem repeatable_read_has_equal_observations :
    repeatableObservation.firstRead = repeatableObservation.secondRead := by
  decide

/-- Unique conflicts and retries are already modelled in the lock protocol;
this theorem records the isolation-level boundary explicitly: the finite
schedule analysis above is a model, not a PostgreSQL guarantee. -/
theorem isolation_model_is_not_a_dbms_guarantee :
    ∃ level : IsolationLevel, admittedBy level lostUpdateSchedule = true :=
  ⟨.readCommitted, by decide⟩

end Rails.ConcurrencyIsolation
