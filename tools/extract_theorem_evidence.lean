import Lean
import LeanRuby
import Examples
import Rails
import ImportedExamples

/-!
Extract machine-checkable evidence for named Lean theorems.

Run from the repository root:

```
THEOREM_REQUEST=path/to/request.json THEOREM_RESPONSE=path/to/response.json \
  lake env lean tools/extract_theorem_evidence.lean
```

The request is `{"theorems": ["Fully.Qualified.Name", ...]}`. For every name the
tool records the fully qualified name, the pretty-printed theorem type, the
axiom closure reported by the kernel, the defining module, and whether the
constant has a source declaration (so generated equation lemmas cannot stand in
for a named theorem). Missing constants fail closed.
-/

open Lean

structure TheoremRecord where
  name : Name
  type : String
  axioms : List String
  module : String
  userWritten : Bool

def extractTheorem (name : Name) : MetaM TheoremRecord := do
  let env ← getEnv
  match env.find? name with
  | none => throwError s!"theorem not found in the imported environment: {name}"
  | some info =>
    match info with
    | .thmInfo _ =>
      let type ← Meta.ppExpr info.type
      let axioms ← collectAxioms name
      let moduleName := ((env.getModuleIdxFor? name).map fun idx => env.header.moduleNames[idx.toNat]!).getD Name.anonymous
      let userWritten := (← findDeclarationRanges? name).isSome
      return {
        name := name
        type := type.pretty
        axioms := axioms.toList.map (·.toString) |>.eraseDups
        module := moduleName.toString
        userWritten := userWritten
      }
    | _ => throwError s!"constant is not a theorem: {name}"

def recordJson (record : TheoremRecord) : Json :=
  Json.mkObj [
    ("name", Json.str record.name.toString),
    ("type", Json.str record.type),
    ("axioms", Json.arr (record.axioms.toArray.map Json.str)),
    ("module", Json.str record.module),
    ("user_written", Json.bool record.userWritten)
  ]

#eval show MetaM Unit from do
  let some requestPath ← IO.getEnv "THEOREM_REQUEST"
    | throwError "THEOREM_REQUEST is not set"
  let some responsePath ← IO.getEnv "THEOREM_RESPONSE"
    | throwError "THEOREM_RESPONSE is not set"
  let requestText ← IO.FS.readFile requestPath
  let request ← match Json.parse requestText with
    | .ok value => pure value
    | .error message => throwError s!"cannot parse theorem request: {message}"
  let names ← match request.getObjVal? "theorems" with
    | .ok (.arr names) => pure names
    | _ => throwError "theorem request must contain a 'theorems' array"
  let names ← names.mapM fun value =>
    match value with
    | .str name => pure name.toName
    | _ => throwError "every requested theorem must be a string"
  unless !names.isEmpty do
    throwError "theorem request must not be empty"
  let records ← names.mapM extractTheorem
  let response := Json.mkObj [
    ("schema_version", Json.num 1),
    ("kind", Json.str "rails_formal_theorem_evidence"),
    ("toolchain", Json.mkObj [("lean", Json.str Lean.versionString)]),
    ("theorems", Json.arr (records.map recordJson))
  ]
  IO.FS.writeFile responsePath (Json.pretty response ++ "\n")
  IO.println s!"extracted {records.size} theorem records to {responsePath}"
