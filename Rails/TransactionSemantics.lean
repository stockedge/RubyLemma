import LeanRuby.Effect.IR

/-!
# Transaction stages: savepoints, nested begins, rollback, and after_commit

This module extends the flat begin/write/commit/rollback machine of
`LeanRuby.Effect.Transaction` with the transaction boundaries exercised by Rails:

* `savepoint` / `nested begin` (a nested `transaction(requires_new: true)` is
  modelled as a savepoint) with `rollbackTo` and `release`;
* `afterCommit` callbacks that run exactly once, on the outermost commit, and
  are discarded by rollback or rollback-to-savepoint;
* an explicit four-way outcome classification (committed, rolled back, still
  open, failed) and a partial-commit counterexample for the naive
  per-statement-autocommit plan.

The machine is an abstract store semantics. It does not claim that a real
DBMS, ActiveRecord connection pool, or Rails callback implementation follows
this contract; those remain external and must be checked by integration tests.
-/

namespace Rails.TransactionSemantics

/-- One frame per savepoint (or nested transaction): the working snapshot and
the number of `after_commit` callbacks registered before the savepoint. -/
structure TxMachine (Store : Type) where
  committed : Store
  working : Store
  savepoints : List (Store × Nat)
  callbacks : List String
  active : Bool
  /-- Exception handlers installed by `beginRescue`; each frame holds the
  snapshot to restore and the callback count to keep. -/
  handlers : List (Store × Nat) := []
  /-- The pending exception that unwinds the current rescue scope. -/
  pending : Option String := none
  deriving Repr

def init (value : Store) : TxMachine Store :=
  { committed := value, working := value, savepoints := [], callbacks := [], active := false }

inductive TxOp (Store : Type) where
  | beginTx
  | savepoint
  | write (value : Store)
  | release
  | rollbackTo
  | rollback
  | commit
  | afterCommit (name : String)
  /-- Install a rescue frame at the current working state. -/
  | beginRescue
  /-- Record an application exception; subsequent writes are skipped while the
  exception unwinds. -/
  | raise (message : String)
  /-- Catch a pending exception by restoring the most recent rescue frame.
  With no pending exception this only pops the frame. -/
  | rescue
  deriving Repr

def pushSavepoint (m : TxMachine Store) : TxMachine Store :=
  { m with savepoints := (m.working, m.callbacks.length) :: m.savepoints }

/-- One transaction step. `beginTx` inside an active transaction is a nested
begin and behaves exactly like `savepoint`. Committing with open savepoints is
rejected so the caller has to choose `release` or `rollbackTo` explicitly. -/
def step : TxMachine Store → TxOp Store → Except String (TxMachine Store)
  | m, .beginTx =>
      if m.pending.isSome then .error "begin while an exception is unwinding"
      else if m.active then
        .ok (pushSavepoint m)
      else
        .ok { committed := m.committed, working := m.committed,
              savepoints := [], callbacks := [], active := true,
              handlers := [], pending := none }
  | m, .savepoint =>
      if m.pending.isSome then .error "savepoint while an exception is unwinding"
      else if m.active then .ok (pushSavepoint m)
      else .error "savepoint outside transaction"
  | m, .write value =>
      if !m.active then .error "write outside transaction"
      else if m.pending.isSome then .ok m
      else .ok { m with working := value }
  | m, .release =>
      if m.pending.isSome then .error "release while an exception is unwinding"
      else
        match m.savepoints with
        | [] => .error "release without savepoint"
        | _ :: rest => .ok { m with savepoints := rest }
  | m, .rollbackTo =>
      if m.pending.isSome then .error "rollbackTo while an exception is unwinding"
      else
        match m.savepoints with
        | [] => .error "rollback to savepoint without savepoint"
        | (snapshot, callbackCount) :: rest =>
            .ok { m with working := snapshot
                         callbacks := m.callbacks.take callbackCount
                         savepoints := rest }
  | m, .rollback =>
      if m.active then
        .ok { committed := m.committed, working := m.committed,
              savepoints := [], callbacks := [], active := false,
              handlers := [], pending := none }
      else .error "rollback outside transaction"
  | m, .commit =>
      if m.active then
        if m.pending.isSome then .error "commit with pending exception"
        else if !m.savepoints.isEmpty then .error "commit with open savepoints"
        else if !m.handlers.isEmpty then .error "commit with open rescue frame"
        else
          .ok { committed := m.working, working := m.working,
                savepoints := [], callbacks := [], active := false,
                handlers := [], pending := none }
      else .error "commit outside transaction"
  | m, .afterCommit name =>
      if !m.active then .error "after_commit outside transaction"
      else if m.pending.isSome then .ok m
      else .ok { m with callbacks := m.callbacks ++ [name] }
  | m, .beginRescue =>
      if m.pending.isSome then .error "nested rescue while an exception is unwinding"
      else if m.active then
        .ok { m with handlers := (m.working, m.callbacks.length) :: m.handlers }
      else .error "rescue outside transaction"
  | m, .raise message =>
      if m.active then
        match m.pending with
        | some existing => .ok { m with pending := some existing }
        | none => .ok { m with pending := some message }
      else .error "raise outside transaction"
  | m, .rescue =>
      match m.handlers with
      | [] => .error "rescue without handler frame"
      | (snapshot, callbackCount) :: rest =>
          match m.pending with
          | some _ => .ok { m with working := snapshot,
                                    callbacks := m.callbacks.take callbackCount,
                                    handlers := rest,
                                    pending := none }
          | none => .ok { m with handlers := rest }

/-- Run a finite operation list. `fired` contains only callbacks released by a
successful outermost `commit`, in registration order. -/
def runOps : TxMachine Store → List (TxOp Store) → Except String (TxMachine Store × List String)
  | m, [] => .ok (m, [])
  | m, op :: rest =>
      match op with
      | .commit =>
          match step m op with
          | .error message => .error message
          | .ok m' =>
              match runOps m' rest with
              | .error message => .error message
              | .ok (final, fired) => .ok (final, m.callbacks ++ fired)
      | _ =>
          match step m op with
          | .error message => .error message
          | .ok m' => runOps m' rest

/-- Four-way outcome: a commit is never reported as a partial success. -/
inductive TxOutcome (Store : Type) where
  | committed (final : Store) (fired : List String)
  | rolledBack (final : Store)
  | open (working : Store)
  | failed (message : String)
  deriving Repr

def classify [DecidableEq Store] (initial : Store) :
    Except String (TxMachine Store × List String) → TxOutcome Store
  | .error message => .failed message
  | .ok (m, fired) =>
      if m.active then .open m.working
      else if m.committed = initial then .rolledBack m.committed
      else .committed m.committed fired

/-- Outer writes survive a rollback to a savepoint; the inner write is discarded. -/
theorem savepoint_rollback_keeps_outer_writes (initial outer inner : Store) :
    runOps (init initial)
        [.beginTx, .write outer, .savepoint, .write inner, .rollbackTo] =
      .ok ({ committed := initial, working := outer, savepoints := [],
             callbacks := [], active := true }, []) := by
  simp [runOps, step, init, pushSavepoint]

/-- A nested `beginTx` has savepoint semantics: rolling back to it keeps the
outer write and discards the inner one. -/
theorem nested_begin_rollback_keeps_outer_writes (initial outer inner : Store) :
    runOps (init initial)
        [.beginTx, .write outer, .beginTx, .write inner, .rollbackTo] =
      .ok ({ committed := initial, working := outer, savepoints := [],
             callbacks := [], active := true }, []) := by
  simp [runOps, step, init, pushSavepoint]

/-- Releasing a savepoint keeps the work performed since it was created. -/
theorem release_savepoint_keeps_inner_write (initial outer inner : Store) :
    runOps (init initial)
        [.beginTx, .write outer, .savepoint, .write inner, .release, .commit] =
      .ok ({ committed := inner, working := inner, savepoints := [],
             callbacks := [], active := false }, []) := by
  simp [runOps, step, init, pushSavepoint]

/-- Only callbacks registered before the savepoint survive its rollback, and
they fire exactly once on the outermost commit. -/
theorem after_commit_outer_only_after_savepoint_rollback (initial outer inner : Store) :
    runOps (init initial)
        [.beginTx, .write outer, .afterCommit "outer", .savepoint,
         .write inner, .afterCommit "inner", .rollbackTo, .commit] =
      .ok ({ committed := outer, working := outer, savepoints := [],
             callbacks := [], active := false }, ["outer"]) := by
  simp [runOps, step, init, pushSavepoint]

/-- A whole-transaction rollback discards writes and pending callbacks. -/
theorem rollback_discards_writes_and_callbacks (initial outer : Store) :
    runOps (init initial) [.beginTx, .write outer, .afterCommit "outer", .rollback] =
      .ok (init initial, []) := by
  simp [runOps, step, init]

/-- `after_commit` outside an explicit transaction is rejected fail-closed. -/
theorem after_commit_outside_transaction_rejected (initial : Store) :
    step (init initial) (.afterCommit "cb") =
      .error "after_commit outside transaction" := rfl

/-- Commit publishes exactly the current working value and clears savepoints. -/
theorem commit_publishes_working (m m' : TxMachine Store)
    (hNoSavepoints : m.savepoints = []) (hActive : m.active = true)
    (hNoPending : m.pending = none) (hNoHandlers : m.handlers = [])
    (hStep : step m .commit = .ok m') :
    m'.committed = m.working ∧ m'.savepoints = [] ∧ m'.active = false := by
  simp [step, hNoSavepoints, hActive, hNoPending, hNoHandlers] at hStep
  cases hStep
  exact ⟨rfl, rfl, rfl⟩

/-- Commit with an open savepoint is rejected; a nested commit cannot publish
a partial savepoint stack. -/
theorem commit_with_open_savepoint_rejected (m : TxMachine Store)
    (frame : Store × Nat) (rest : List (Store × Nat))
    (hSavepoints : m.savepoints = frame :: rest) (hActive : m.active = true)
    (hNoPending : m.pending = none) :
    step m .commit = .error "commit with open savepoints" := by
  simp [step, hSavepoints, hActive, hNoPending]

/-- Only `beginTx` on an outside machine may set `active`; rollback restores the
committed value, so a failed transaction cannot leak earlier stage writes. -/
theorem transaction_second_stage_failure_is_atomic (initial stage1 stage2 : Store) :
    runOps (init initial) [.beginTx, .write stage1, .write stage2, .rollback] =
      .ok (init initial, []) := by
  simp [runOps, step, init]

/-- Naive per-stage autocommit: stage one is already visible even when stage two
fails. This is the counterexample the transactional machine excludes. -/
def autocommitStages (_initial stage1 stage2 : Store) (secondFails : Bool) : Store :=
  if secondFails then stage1 else stage2

theorem autocommit_partial_commit_exists :
    ∃ (initial stage1 stage2 : Nat),
      autocommitStages initial stage1 stage2 true = stage1 ∧ stage1 ≠ initial :=
  ⟨0, 1, 2, rfl, by decide⟩

/-- The stage machine reports a committed, rolled-back, open, or failed outcome;
it has no partial-success constructor. -/
theorem classify_commit_is_committed [DecidableEq Store] (initial final : Store)
    (hChanged : final ≠ initial) :
    classify initial (.ok ({ committed := final, working := final, savepoints := [],
                             callbacks := [], active := false }, ["outer"])) =
      .committed final ["outer"] := by
  simp [classify, hChanged]

theorem classify_rollback_is_rolled_back [DecidableEq Store] (initial : Store) :
    classify initial (.ok (init initial, [])) = .rolledBack initial := by
  simp [classify, init]

theorem classify_open_is_open [DecidableEq Store] (initial working : Store) :
    classify initial (.ok ({ committed := initial, working := working, savepoints := [],
                             callbacks := [], active := true }, [])) = .open working := by
  simp [classify]

/-! ## Exception rescue and four-way external classification -/

/-- A rescue frame restores the working value and discards callbacks registered
inside the protected block.  The outer `after_commit` callback still fires
exactly once on the outermost commit. -/
theorem rescue_restores_snapshot_and_discards_inner_callbacks
    (initial outer inner : Store) :
    runOps (init initial)
        [.beginTx, .write outer, .afterCommit "outer", .beginRescue,
         .write inner, .afterCommit "inner", .raise "boom", .rescue, .commit] =
      .ok ({ committed := outer, working := outer, savepoints := [],
             callbacks := [], active := false, handlers := [], pending := none },
           ["outer"]) := by
  simp [runOps, step, init]

/-- An unhandled application exception cannot commit: it must be rescued or the
whole transaction rolled back. -/
theorem unrescued_exception_rejects_commit (initial outer : Store) :
    runOps (init initial) [.beginTx, .write outer, .raise "boom"] =
      .ok ({ committed := initial, working := outer, savepoints := [],
             callbacks := [], active := true, handlers := [], pending := some "boom" }, []) ∧
      step ({ committed := initial, working := outer, savepoints := [],
              callbacks := [], active := true, handlers := [], pending := some "boom" })
          .commit =
        .error "commit with pending exception" := by
  simp [runOps, step, init]

/-- An unhandled exception rolled back by the caller publishes nothing. -/
theorem unrescued_exception_rollback_publishes_nothing (initial outer : Store) :
    runOps (init initial) [.beginTx, .write outer, .raise "boom", .rollback] =
      .ok (init initial, []) := by
  simp [runOps, step, init]

/-- Writes and callback registrations after a raise are skipped while the
exception unwinds; they cannot leak past a later rescue. -/
theorem writes_after_raise_are_skipped (initial outer skipped : Store) :
    runOps (init initial)
        [.beginTx, .write outer, .beginRescue, .raise "boom", .write skipped,
         .afterCommit "late", .rescue, .commit] =
      .ok ({ committed := outer, working := outer, savepoints := [],
             callbacks := [], active := false, handlers := [], pending := none }, []) := by
  simp [runOps, step, init]

/-- Retry after a rolled-back multi-stage attempt has the same published state
as one clean attempt: the failed attempt wrote nothing. -/
theorem retry_after_failed_stage_matches_single_commit (initial stage1 stage2 : Store) :
    runOps (init initial)
        [.beginTx, .write stage1, .write stage2, .raise "stage2 failed", .rollback,
         .beginTx, .write stage1, .write stage2, .commit] =
      runOps (init initial) [.beginTx, .write stage1, .write stage2, .commit] := by
  simp [runOps, step, init]

/-- Four-way outcome used when the commit acknowledgement itself can be lost.
A lost acknowledgement is `unknown`, never `committed`: the caller cannot infer
that the transaction published (or did not publish) its writes. -/
inductive ExternalOutcome (Store : Type) where
  | committed (final : Store) (fired : List String)
  | rolledBack (final : Store)
  | partiallyCommitted (published : Store) (pending : Store)
  | unknown (message : String)
  deriving Repr

/-- `acknowledged = false` models a connection/driver failure after the commit
request has been sent but before the acknowledgement was observed. -/
def classifyExternal [DecidableEq Store] (initial : Store) (acknowledged : Bool) :
    Except String (TxMachine Store × List String) → ExternalOutcome Store
  | .error message => .unknown message
  | .ok (m, fired) =>
      if m.active then .unknown "transaction still open at observation boundary"
      else if m.committed = initial then .rolledBack m.committed
      else if acknowledged then .committed m.committed fired
      else .unknown "commit acknowledgement not observed"

theorem lost_acknowledgement_is_unknown [DecidableEq Store]
    (initial final : Store) (fired : List String) (hChanged : final ≠ initial) :
    (classifyExternal (Store := Store) initial false
        (.ok ({ committed := final, working := final, savepoints := [],
                callbacks := [], active := false }, fired)) : ExternalOutcome Store) =
      .unknown "commit acknowledgement not observed" := by
  simp [classifyExternal, hChanged]

theorem acknowledged_commit_is_committed [DecidableEq Store]
    (initial final : Store) (fired : List String) (hChanged : final ≠ initial) :
    (classifyExternal (Store := Store) initial true
        (.ok ({ committed := final, working := final, savepoints := [],
                callbacks := [], active := false }, fired)) : ExternalOutcome Store) =
      .committed final fired := by
  simp [classifyExternal, hChanged]

/-- A driver error is an unknown external outcome, not a rollback claim: the
statement may have committed before the connection failed. -/
theorem driver_error_is_unknown [DecidableEq Store] (initial : Store) (message : String) :
    (classifyExternal (Store := Store) initial true (.error message) :
      ExternalOutcome Store) = .unknown message := rfl

/-- The four external classifications are distinct: a partial publication
cannot be reported as a committed one, and an unknown acknowledgement is not a
success. -/
theorem partial_is_not_committed (published pending final : Store) (fired : List String) :
    (ExternalOutcome.partiallyCommitted published pending : ExternalOutcome Store) ≠
      .committed final fired := by
  intro h
  cases h

theorem unknown_is_not_committed (message : String) (final : Store) (fired : List String) :
    (ExternalOutcome.unknown message : ExternalOutcome Store) ≠ .committed final fired := by
  intro h
  cases h

end Rails.TransactionSemantics
