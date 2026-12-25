import Lean
import Rails.ScenarioIR

open Lean
open Rails.ScenarioIR

structure RenderedRun where
  name : String
  expression : String
  deriving ToJson

def loadScenarios (path : System.FilePath) : IO (List CheckedScenario) := do
  let input ← IO.FS.readFile path
  let json ← IO.ofExcept (Json.parse input)
  IO.ofExcept (decodeDocument json)

/-- Instantiate the semantic-run and Quint-lowering correspondence theorems
    on each scenario decoded from the Ruby extractor's JSON output. This turns
    the checked input value into proof evidence for the concrete scenario,
    rather than only testing the executable interpreters independently. -/
def certifyScenario (checked : CheckedScenario) : IO Unit := do
  match hExecution : executeActions checked.value checked.value.actions
      (initialState checked.value) [] with
  | .error error =>
      throw <| IO.userError s!"checked scenario executor rejected input: {error}"
  | .ok (world, observations) =>
      let _semanticRun := checkedScenario_full_execution_semanticRun_correspondence
        checked world observations hExecution
      match hLowered : lowerScenarioState checked with
      | .error error =>
          throw <| IO.userError s!"checked scenario Quint lowering failed: {error}"
      | .ok lowered =>
          let _loweringCorrespondence := lowerScenarioState_world_matches_executeActions
            checked world observations lowered hExecution hLowered
          let _actionIndex := lowerScenarioState_actionIndex checked lowered hLowered
          let _runCalls := lowerScenarioState_run_matches_typed_operations
            checked lowered hLowered
          let _effectHistory := lowerScenarioState_history_matches_effects
            checked lowered hLowered
          let _expectations := lowerScenarioState_checks_match_expectations
            checked lowered hLowered
          pure ()

def runScenarioIRCheck (path : System.FilePath) : IO Unit := do
  let scenarios ← loadScenarios path
  for checked in scenarios do
    certifyScenario checked
  let results ← IO.ofExcept (executeDocument scenarios)
  let mut certifiedResults := #[]
  for (checked, result) in scenarios.zip results do
    let lowered ← IO.ofExcept (lowerScenarioState checked)
    let world ← match executeActions checked.value checked.value.actions
        (initialState checked.value) [] with
      | .ok (world, _) => pure world
      | .error error => throw <| IO.userError error
    let requestRows := world.requests.map fun row => Json.mkObj [
      ("id", toJson row.id),
      ("requested_days", toJson row.requestedDays),
      ("request_key", toJson row.idempotencyKey)
    ]
    certifiedResults := certifiedResults.push <| Json.mkObj [
      ("name", toJson result.name),
      ("observations", toJson result.observations),
      ("effect_trace", toJson lowered.history.effectTrace),
      ("world", Json.mkObj [
        ("used_days", toJson world.usedDays),
        ("approved_request_ids", toJson world.approvedRequestIds),
        ("requests", toJson requestRows)
      ])
    ]
  IO.println (Json.arr certifiedResults).compress

def runScenarioRender (path : System.FilePath) : IO Unit := do
  let scenarios ← loadScenarios path
  let rendered ← scenarios.mapM fun checked => do
    let expression ← IO.ofExcept (lowerScenarioRun checked)
    return { name := checked.value.name, expression := expression : RenderedRun }
  IO.println (toJson rendered).compress

def main (args : List String) : IO Unit := do
  match args with
  | ["--input", path] => runScenarioIRCheck path
  | ["--render-runs", "--input", path] => runScenarioRender path
  | _ => throw <| IO.userError "usage: scenario_ir_check [--render-runs] --input <rspec-scenarios.json>"
