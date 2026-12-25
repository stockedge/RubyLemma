import LeanRuby.Effect.IR

/-!
# Transactional store semantics

This is an executable finite semantics for the database transaction boundary
used by the effect IR. Writes update a private working value. Commit publishes
that value; rollback discards it and restores the snapshot. It formalizes the
transactional store contract expected of a Rails/ActiveRecord handler; it does
not claim that arbitrary SQL adapters or callbacks implement this contract.
-/

namespace LeanRuby.Effect

inductive TransactionState (Store : Type) where
  | outside (committed : Store)
  | inside (snapshot working : Store)
  deriving Repr, DecidableEq

inductive TransactionCommand (Store : Type) where
  | begin
  | read
  | write (value : Store)
  | commit
  | rollback
  deriving Repr, DecidableEq

def TransactionCommand.event {Store : Type} : TransactionCommand Store → Event
  | .begin => ⟨.begin, "transaction.begin"⟩
  | .read => ⟨.read, "database.read"⟩
  | .write _ => ⟨.write, "database.write"⟩
  | .commit => ⟨.commit, "transaction.commit"⟩
  | .rollback => ⟨.rollback, "transaction.rollback"⟩

def transactionStep : TransactionState Store → TransactionCommand Store →
    Option (TransactionState Store)
  | .outside committed, .begin => some (.inside committed committed)
  | .outside committed, .read => some (.outside committed)
  | .outside _, .write _ => none
  | .outside _, .commit => none
  | .outside _, .rollback => none
  | .inside _ _, .begin => none
  | .inside snapshot working, .read => some (.inside snapshot working)
  | .inside snapshot _, .write value => some (.inside snapshot value)
  | .inside _ working, .commit => some (.outside working)
  | .inside snapshot _, .rollback => some (.outside snapshot)

def runTransactionCommands (state : TransactionState Store) :
    List (TransactionCommand Store) → Option (TransactionState Store)
  | [] => some state
  | command :: rest => do
      let next ← transactionStep state command
      runTransactionCommands next rest

def transactionStateInside : TransactionState Store → Bool
  | .outside _ => false
  | .inside _ _ => true

theorem runTransactionCommands_trace_safe (state : TransactionState Store)
    (final : Store) (commands : List (TransactionCommand Store))
    (hRun : runTransactionCommands state commands = some (.outside final)) :
    transactionSafe (transactionStateInside state)
      (commands.map TransactionCommand.event) = true := by
  induction commands generalizing state final with
  | nil =>
      cases state <;> simp [runTransactionCommands, transactionStateInside] at hRun ⊢
      cases hRun
      rfl
  | cons command rest ih =>
      simp only [runTransactionCommands] at hRun
      cases hStep : transactionStep state command with
      | none => simp [hStep] at hRun
      | some next =>
          have hRest : runTransactionCommands next rest = some (.outside final) := by
            simpa [hStep] using hRun
          have hTrace := ih next final hRest
          cases state <;> cases command <;>
            cases hStep <;>
              simpa [transactionStateInside, TransactionCommand.event,
                transactionSafe] using hTrace

theorem runTransactionCommands_append (state : TransactionState Store)
    (commands suffix : List (TransactionCommand Store)) (next : TransactionState Store)
    (hCommands : runTransactionCommands state commands = some next) :
    runTransactionCommands state (commands ++ suffix) =
      runTransactionCommands next suffix := by
  induction commands generalizing state next with
  | nil =>
      simp [runTransactionCommands] at hCommands
      cases hCommands
      rfl
  | cons command rest ih =>
      cases hStep : transactionStep state command with
      | none => simp [runTransactionCommands, hStep] at hCommands
      | some afterCommand =>
          have hRest : runTransactionCommands afterCommand rest = some next := by
            simpa [runTransactionCommands, hStep] using hCommands
          have hSuffix := ih afterCommand next hRest
          simpa [runTransactionCommands, hStep, List.cons_append] using hSuffix

theorem runTransactionCommands_writes (snapshot current : Store)
    (writes : List Store) :
    runTransactionCommands (.inside snapshot current) (writes.map .write) =
      some (.inside snapshot (writes.foldl (fun _ value => value) current)) := by
  induction writes generalizing current with
  | nil => rfl
  | cons value rest ih =>
      simp only [List.map_cons, runTransactionCommands, transactionStep]
      exact ih value

theorem transaction_rollback_restores_snapshot (initial : Store) (writes : List Store) :
    runTransactionCommands (.outside initial)
      ([.begin] ++ writes.map .write ++ [.rollback]) =
        some (.outside initial) := by
  have hBegin : runTransactionCommands (.outside initial) [.begin] =
      some (.inside initial initial) := rfl
  calc
    runTransactionCommands (.outside initial)
        ([.begin] ++ writes.map .write ++ [.rollback]) =
      runTransactionCommands (.inside initial initial) (writes.map .write ++ [.rollback]) :=
        runTransactionCommands_append (.outside initial) [.begin]
          (writes.map .write ++ [.rollback]) (.inside initial initial) hBegin
    _ = runTransactionCommands
          (.inside initial (writes.foldl (fun _ value => value) initial)) [.rollback] :=
        runTransactionCommands_append (.inside initial initial) (writes.map .write)
          [.rollback] (.inside initial (writes.foldl (fun _ value => value) initial))
          (runTransactionCommands_writes initial initial writes)
    _ = some (.outside initial) := by
      rfl

theorem transaction_commit_persists_last_write (initial : Store)
    (writes : List Store) :
    runTransactionCommands (.outside initial)
      ([.begin] ++ writes.map .write ++ [.commit]) =
        some (.outside (writes.foldl (fun _ value => value) initial)) := by
  have hBegin : runTransactionCommands (.outside initial) [.begin] =
      some (.inside initial initial) := rfl
  calc
    runTransactionCommands (.outside initial)
        ([.begin] ++ writes.map .write ++ [.commit]) =
      runTransactionCommands (.inside initial initial) (writes.map .write ++ [.commit]) :=
        runTransactionCommands_append (.outside initial) [.begin]
          (writes.map .write ++ [.commit]) (.inside initial initial) hBegin
    _ = runTransactionCommands
          (.inside initial (writes.foldl (fun _ value => value) initial)) [.commit] :=
        runTransactionCommands_append (.inside initial initial) (writes.map .write)
          [.commit] (.inside initial (writes.foldl (fun _ value => value) initial))
          (runTransactionCommands_writes initial initial writes)
    _ = some (.outside (writes.foldl (fun _ value => value) initial)) := by
      rfl

theorem transaction_rejects_write_outside (committed value : Store) :
    transactionStep (.outside committed) (.write value) = none := rfl

theorem transaction_rejects_nested_begin (snapshot working : Store) :
    transactionStep (.inside snapshot working) .begin = none := rfl

end LeanRuby.Effect
