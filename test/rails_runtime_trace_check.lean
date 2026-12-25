import Lean
import Rails.ScenarioIR

open Lean
open Rails.ScenarioIR

structure RuntimeObservation where
  status : Nat
  used : Nat
  deriving FromJson, BEq, DecidableEq

structure RuntimeRequestRow where
  id : Nat
  employee_id : Nat
  requested_days : Nat
  request_key : String
  approved_by_id : Option Nat
  deriving FromJson, BEq, DecidableEq

structure RuntimeTrace where
  effects : List String
  observations : List RuntimeObservation
  request_rows : List RuntimeRequestRow
  approved_request_ids : List Nat
  audit_event_count : Nat
  used_days : Nat
  transactions_closed : Bool
  deriving FromJson

def readJsonFile (path : System.FilePath) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile path))

def readScenarios (path : System.FilePath) : IO (List CheckedScenario) := do
  IO.ofExcept (decodeDocument (← readJsonFile path))

def verifyRuntimeTrace (scenarioPath runtimePath : System.FilePath) (scenarioName : String) : IO Unit := do
  let scenarios ← readScenarios scenarioPath
  let some checked := scenarios.find? (fun item => item.value.name == scenarioName)
    | throw <| IO.userError s!"scenario not found: {scenarioName}"
  let runtime : RuntimeTrace ← IO.ofExcept (fromJson? (← readJsonFile runtimePath))
  match hScenario : executeScenarioUnchecked checked with
  | .error error => throw <| IO.userError s!"Lean scenario execution failed: {error}"
  | .ok result =>
      match hLowered : lowerScenarioState checked with
      | .error error => throw <| IO.userError s!"Lean/Quint lowering failed: {error}"
      | .ok lowered => do
          let bridge := lowerScenarioState_refinement_observation_effects
            checked lowered result hLowered hScenario
          let expectedEffects := lowered.effects.map Rails.LeaveApproval.effectLabel
          let expectedObservations := result.observations.map fun observation =>
            { status := observation.status, used := observation.used : RuntimeObservation }
          let expectedRequestRows := lowered.world.requests.map fun row =>
            { id := row.id, employee_id := 1, requested_days := row.requestedDays,
              request_key := row.idempotencyKey,
              approved_by_id := if row.id ∈ lowered.world.approvedRequestIds then some 10 else none : RuntimeRequestRow }
          let expectedApprovedIds := lowered.world.approvedRequestIds
          let expectedAuditCount := expectedEffects.count "audit_insert"
          if hEffects : expectedEffects = runtime.effects then
            if hObservations : expectedObservations = runtime.observations then
              if hRows : expectedRequestRows = runtime.request_rows then
                if hApproved : expectedApprovedIds = runtime.approved_request_ids then
                  if hAudit : expectedAuditCount = runtime.audit_event_count then
                    if hUsed : lowered.world.usedDays = runtime.used_days then
                      if hTransactions : runtime.transactions_closed = true then
                        let _loweringObservationCertificate : lowered.observations = result.observations := bridge.1
                        let _quintHistoryEffectCertificate : lowered.history.effectTrace = expectedEffects := bridge.2
                        let _effectEqualityCertificate : expectedEffects = runtime.effects := hEffects
                        let _observationEqualityCertificate : expectedObservations = runtime.observations := hObservations
                        let _rowEqualityCertificate : expectedRequestRows = runtime.request_rows := hRows
                        let _approvedIdEqualityCertificate : expectedApprovedIds = runtime.approved_request_ids := hApproved
                        let _auditCountCertificate : expectedAuditCount = runtime.audit_event_count := hAudit
                        let _usedDaysCertificate : lowered.world.usedDays = runtime.used_days := hUsed
                        let _transactionBoundaryCertificate : runtime.transactions_closed = true := hTransactions
                        IO.println <| (Json.mkObj [
                          ("status", toJson "kernel_checked_runtime_trace"),
                          ("scenario", toJson scenarioName),
                          ("effect_count", toJson expectedEffects.length),
                          ("observation_count", toJson expectedObservations.length),
                          ("request_row_count", toJson expectedRequestRows.length),
                          ("approved_request_count", toJson expectedApprovedIds.length),
                          ("audit_event_count", toJson expectedAuditCount),
                          ("transaction_boundary", toJson "closed")
                        ]).compress
                      else
                        throw <| IO.userError s!"Rails left an open transaction boundary for {scenarioName}"
                    else
                      throw <| IO.userError s!"Rails final usage differs from the Lean world for {scenarioName}"
                  else
                    throw <| IO.userError s!"Rails audit event count differs from modeled effects for {scenarioName}"
                else
                  throw <| IO.userError s!"Rails approved request IDs differ from the Lean world for {scenarioName}"
              else
                throw <| IO.userError s!"Rails request rows differ from the Lean world for {scenarioName}"
            else
              throw <| IO.userError s!"Rails observations differ from the Lean scenario for {scenarioName}"
          else
            throw <| IO.userError s!"Rails effects differ from the Lean scenario for {scenarioName}"

def main (args : List String) : IO Unit := do
  match args with
  | ["--scenarios", scenarioPath, "--runtime", runtimePath, "--scenario", scenarioName] =>
      verifyRuntimeTrace scenarioPath runtimePath scenarioName
  | _ =>
      throw <| IO.userError
        "usage: rails_runtime_trace_check --scenarios FILE --runtime FILE --scenario NAME"
