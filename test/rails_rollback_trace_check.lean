import LeanRuby.Effect.RailsTrace

open Lean
open LeanRuby.Effect

def verifyRailsRollbackLabels (labels : List String) : Except String Unit := do
  match hDecoded : decodeRailsEffectTrace labels with
  | .error error => throw error
  | .ok commands =>
      if hObserved : labels = expectedRailsRollbackLabels then
        have hCommands : commands = expectedRailsRollbackCommands := by
          rw [hObserved, decodeRailsEffectTrace_expected_rollback] at hDecoded
          exact (Except.ok.inj hDecoded).symm
        have hSafe : transactionSafe false
            (expectedRailsRollbackCommands.map TransactionCommand.event) = true :=
          expectedRailsRollbackTrace_is_transaction_safe
        have hChanged : runTransactionCommands (.outside (0 : Nat))
            expectedRailsRollbackPrefix = some (.inside 0 3) :=
          expectedRailsRollbackPrefix_reaches_audit_write 0
        have hRestored : runTransactionCommands (.outside (0 : Nat)) commands =
            some (.outside (0 : Nat)) := by
          rw [hCommands]
          exact expectedRailsRollbackTrace_discards_audit_write 0
        let _traceSafety := hSafe
        let _writesOccurred := hChanged
        let _rollbackRestoredSnapshot := hRestored
        pure ()
      else
        throw "Rails rollback event order differs from the admitted command sequence"

def main (args : List String) : IO Unit := do
  let path ← match args with
    | [path] => pure path
    | _ => throw <| IO.userError "usage: rails_rollback_trace_check <observed-trace.json>"
  let input ← IO.FS.readFile path
  let json ← IO.ofExcept (Json.parse input)
  let labels ← IO.ofExcept (fromJson? json : Except String (List String))
  unless labels == expectedRailsRollbackLabels do
    throw <| IO.userError s!"unexpected Rails effect labels: {labels}"
  match verifyRailsRollbackLabels labels with
  | .ok () => IO.println "Lean accepted the observed Rails rollback trace."
  | .error error => throw <| IO.userError error
