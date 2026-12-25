import Lean
import Rails.QuintAst

open Lean
open Rails.QuintAst

def readQuintAst (path : String) : IO Json := do
  let contents ← IO.FS.readFile path
  IO.ofExcept (Json.parse contents)

def checkProjection (sourcePath projectionPath : String) : IO Unit := do
  let source ← readQuintAst sourcePath
  let projection ← readQuintAst projectionPath
  if hProjection : proofProjectionMatches source projection = true then
    let _projectionEvidence := proofProjectionMatches_sound source projection hProjection
    pure ()
  else
    if !proofActionExpressionsMatch source projection then
      throw <| IO.userError "proof projection action AST differs from the reconstructed counter updates"
    if !proofInvariantExpressionsMatch source projection then
      let sourceInvariants := (declarationsWithQualifier source "invariant").getD []
      let projectionInvariants := (declarationsWithQualifier projection "invariant").getD []
      let mismatches := sourceInvariants.filterMap fun declaration => do
        let name ← jsonString declaration "name"
        let original ← proofInvariantRawExpression source name
        let actual ← proofInvariantRawExpression projection name
        let expected ← projectProofExpr original
        if expected == actual then none else some name
      let sourceNames := sourceInvariants.filterMap fun declaration => jsonString declaration "name"
      let projectedNames := (declarationsWithQualifier projection "invariant").getD [] |>.filterMap
        fun declaration => jsonString declaration "name"
      throw <| IO.userError s!"proof projection invariant AST differs: bodies={mismatches}, names={sourceNames.mergeSort}/{projectedNames.mergeSort}"
    if !proofStateVariablesMatch source projection then
      throw <| IO.userError "proof projection variable declarations differ from the history-count mapping"
    throw <| IO.userError "proof projection contract failed without a specific mismatch"
  IO.println "Lean proof-projection AST contract passed"

def main (args : List String) : IO Unit := do
  match args with
  | ["--source", sourcePath, "--projection", projectionPath] =>
      checkProjection sourcePath projectionPath
  | _ =>
      throw <| IO.userError
        "usage: quint_projection_check --source <full-model-ast.json> --projection <proof-model-ast.json>"
