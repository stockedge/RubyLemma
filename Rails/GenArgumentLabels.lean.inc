namespace ArgumentPreservation.Conditional

deriving instance DecidableEq for Insn
deriving instance DecidableEq for RawInsn

inductive LabeledInsn where
  | mark (id : Nat)
  | emit (op : RawInsn)

-- Count instructions, not label markers or CRuby byte offsets.
def collectLabels : List LabeledInsn → Nat → List (Nat × Nat) → Option (List (Nat × Nat))
  | [], _, table => some table
  | .emit _ :: rest, pc, table => collectLabels rest (pc+1) table
  | .mark id :: rest, pc, table =>
    if (table.lookup id).isSome then none
    else collectLabels rest pc ((id,pc)::table)

def resolveLabels (src : List LabeledInsn) : Option (List RawInsn) := do
  let table ← collectLabels src 0 []
  let ops := src.filterMap fun
    | .mark _ => none
    | .emit op => some op
  ops.mapM fun
    | .plain (.brTrue id) => return .plain (.brTrue (← table.lookup id))
    | .plain (.brFalse id) => return .plain (.brFalse (← table.lookup id))
    | .plain (.jump id) => return .plain (.jump (← table.lookup id))
    | op => some op

end ArgumentPreservation.Conditional
