import Lean
import LeanRuby.IR.Cfg
import LeanRuby.IR.Numeric

/-!
Kernel audit for the ML50 IR modules. This is a focused companion to `test/verify_proofs.lean`
for environments where the full project root is being rebuilt. It checks every theorem under
`LeanRuby.IR` for `sorryAx`, user axioms, and disallowed axioms.

```
lake env lean test/ml50_ir_proof_audit.lean
```
-/

open Lean

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut reviewed := 0
  let mut bad : Array (Name × List Name) := #[]
  for (name, info) in env.constants.toList do
    if name.toString.startsWith "LeanRuby.IR" then
      match info with
      | .thmInfo _ =>
          reviewed := reviewed + 1
          let used ← Lean.collectAxioms name
          let disallowed := used.toList.filter (fun ax => !allowed.contains ax)
          if !disallowed.isEmpty then
            bad := bad.push (name, disallowed)
      | .axiomInfo _ =>
          bad := bad.push (name, [Name.mkSimple "user_axiom"])
      | _ => pure ()
  if !bad.isEmpty then
    let lines := bad.toList.map fun (name, axioms) =>
      s!"  - {name}: {axioms}"
    throwError s!"ML50 IR proof audit failed:\n{String.intercalate "\n" lines}"
  logInfo s!"ML50 IR proof audit: {reviewed} theorems, no sorryAx/user/disallowed axioms"
