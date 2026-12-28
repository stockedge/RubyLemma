import Lean.Data.Json

namespace Rf36NeutralPolicy

def effects (approved : Bool) : List String :=
  let reads := ["request_read", "employee_read"]
  let writes := if approved then ["request_update"] else []
  let finish := if approved then "transaction_commit" else "transaction_rollback"
  reads ++ writes ++ ["audit_insert", finish]

theorem ordered_effects (approved : Bool) :
    effects approved = if approved then
      ["request_read", "employee_read", "request_update", "audit_insert", "transaction_commit"]
    else
      ["request_read", "employee_read", "audit_insert", "transaction_rollback"] := by
  cases approved <;> rfl

end Rf36NeutralPolicy

#print axioms Rf36NeutralPolicy.ordered_effects

def main : IO Unit :=
  IO.println (Lean.toJson ([true, false].map Rf36NeutralPolicy.effects)).compress
