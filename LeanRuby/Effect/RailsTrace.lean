import LeanRuby.Effect.Transaction

/-!
# Finite Rails effect-label encoding

This is the label mapping used by the Rails effect observer for its explicitly
supported finite SQL vocabulary. It models effect classes and transaction
control, not SQL values, isolation, or arbitrary ActiveRecord behavior.
-/

namespace LeanRuby.Effect

def decodeRailsEffectLabel (label : String) : Except String (TransactionCommand Nat) :=
  match label with
  | "transaction_begin" => .ok .begin
  | "employee_read" | "request_read" | "audit_read" => .ok .read
  -- Distinct abstract tokens retain which write stage was reached. The trace
  -- carries no SQL values, so these are event identities, not row contents.
  | "employee_update" => .ok (.write 1)
  | "request_update" => .ok (.write 2)
  | "audit_insert" => .ok (.write 3)
  | "request_insert" => .ok (.write 4)
  | "transaction_commit" => .ok .commit
  | "transaction_rollback" => .ok .rollback
  | _ => .error s!"unsupported Rails effect label: {label}"

def decodeRailsEffectTrace : List String → Except String (List (TransactionCommand Nat))
  | [] => .ok []
  | label :: rest =>
      match decodeRailsEffectLabel label, decodeRailsEffectTrace rest with
      | .ok command, .ok commands => .ok (command :: commands)
      | .error message, _ => .error message
      | _, .error message => .error message

def expectedRailsRollbackLabels : List String :=
  ["request_read", "employee_read", "transaction_begin", "employee_read", "request_read",
    "employee_update", "request_update", "audit_insert", "transaction_rollback"]

def expectedRailsRollbackCommands : List (TransactionCommand Nat) :=
  [.read, .read, .begin, .read, .read, .write 1, .write 2, .write 3, .rollback]

def expectedRailsRollbackPrefix : List (TransactionCommand Nat) :=
  [.read, .read, .begin, .read, .read, .write 1, .write 2, .write 3]

theorem decodeRailsEffectTrace_expected_rollback :
    decodeRailsEffectTrace expectedRailsRollbackLabels = .ok expectedRailsRollbackCommands := by
  rfl

theorem decodeRailsEffectLabel_rejects_unknown (label : String)
    (hUnknown : label ∉ ["transaction_begin", "employee_read", "request_read", "audit_read",
      "employee_update", "request_update", "audit_insert", "request_insert",
      "transaction_commit", "transaction_rollback"]) :
    ∃ message, decodeRailsEffectLabel label = .error message := by
  unfold decodeRailsEffectLabel
  split <;> simp_all

theorem expectedRailsRollbackTrace_is_transaction_safe :
    transactionSafe false (expectedRailsRollbackCommands.map TransactionCommand.event) = true := by
  decide

theorem expectedRailsRollbackTrace_restores_store (initial : Nat) :
    runTransactionCommands (.outside initial) expectedRailsRollbackCommands =
      some (.outside initial) := by
  simp [expectedRailsRollbackCommands, runTransactionCommands, transactionStep]

/-- Before the observed rollback, the three distinct write stages have changed
    the private working store to the audit-write token. This makes the rollback
    check exercise discarding an actual abstract mutation rather than writing
    the same value that was already present. -/
theorem expectedRailsRollbackPrefix_reaches_audit_write (initial : Nat) :
    runTransactionCommands (.outside initial) expectedRailsRollbackPrefix =
      some (.inside initial 3) := by
  simp [expectedRailsRollbackPrefix, runTransactionCommands, transactionStep]

/-- The complete observed trace then discards that changed working value and
    restores the original committed snapshot. -/
theorem expectedRailsRollbackTrace_discards_audit_write (initial : Nat) :
    runTransactionCommands (.outside initial) expectedRailsRollbackCommands =
      some (.outside initial) := by
  have hPrefix := expectedRailsRollbackPrefix_reaches_audit_write initial
  calc
    runTransactionCommands (.outside initial) expectedRailsRollbackCommands =
      runTransactionCommands (.outside initial)
        (expectedRailsRollbackPrefix ++ [.rollback]) := by rfl
    _ = runTransactionCommands (.inside initial 3) [.rollback] :=
      runTransactionCommands_append (.outside initial) expectedRailsRollbackPrefix
        [.rollback] (.inside initial 3) hPrefix
    _ = some (.outside initial) := rfl

end LeanRuby.Effect
