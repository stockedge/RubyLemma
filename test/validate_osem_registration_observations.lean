import Lean

open Lean

def expectedObservationCount : Nat := 192

def validateObservations (path : System.FilePath) : IO Unit := do
  let contents ← IO.FS.readFile path
  let json ← match Json.parse contents with
    | .ok value => pure value
    | .error message => throw <| IO.Error.userError s!"invalid OSEM probe JSON: {message}"
  let rows : Array Json ← match json with
    | .arr values => pure values
    | _ => throw <| IO.Error.userError "expected OSEM observations to be a JSON array"
  if rows.size != expectedObservationCount then
    throw <| IO.Error.userError s!"expected {expectedObservationCount} OSEM observations, got {rows.size}"
  let mut seen : List String := []
  let allowedStates := ["new", "withdrawn", "unconfirmed", "confirmed", "canceled", "rejected"]
  for row in rows.toList do
    let actual ← match row.getObjValAs? Bool "actual" with
      | .ok value => pure value
      | .error message => throw <| IO.Error.userError s!"missing boolean actual: {message}"
    let state ← match row.getObjValAs? String "state" with
      | .ok value => pure value
      | .error message => throw <| IO.Error.userError s!"missing state: {message}"
    let required ← match row.getObjValAs? Bool "required" with
      | .ok value => pure value
      | .error message => throw <| IO.Error.userError s!"missing required: {message}"
    let count ← match row.getObjValAs? Nat "count" with
      | .ok value => pure value
      | .error message => throw <| IO.Error.userError s!"missing count: {message}"
    let limitJson ← match row.getObjVal? "limit" with
      | .ok value => pure value
      | .error message => throw <| IO.Error.userError s!"missing limit: {message}"
    let limit ← match limitJson with
      | .null => pure none
      | _ => match row.getObjValAs? Nat "limit" with
        | .ok value => pure (some value)
        | .error message => throw <| IO.Error.userError s!"limit must be null or a natural number: {message}"
    if !allowedStates.contains state || count > 3 ||
        (match limit with | some value => value > 2 | none => false) then
      throw <| IO.Error.userError s!"OSEM observation is outside the checked input matrix: state={state}, limit={limit}, count={count}"
    let key := s!"{required}|{state}|{limit}|{count}"
    if seen.contains key then
      throw <| IO.Error.userError s!"duplicate OSEM observation: {key}"
    seen := key :: seen
    let expected := required && state == "confirmed" &&
      match limit with
      | none => true
      | some upperBound => count < upperBound
    if actual != expected then
      throw <| IO.Error.userError s!"OSEM/Rails observation disagrees with abstraction at {key}: actual={actual}, expected={expected}"
  IO.println s!"Validated {rows.size} live OSEM observations against the abstract rule"

def main (args : List String) : IO Unit := do
  let path := args.headD ""
  if path.isEmpty then
    throw <| IO.Error.userError "usage: validate_osem_registration_observations <actual.json>"
  validateObservations path
