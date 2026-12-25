import Lean
import Rails.ApplicationWorld

open Lean
open Examples.Authorization
open Examples.PaidLeave
open Rails.ApprovalWorld
open Rails.RequestCreation
open Rails.ApplicationWorld

structure OracleOperation where
  type : String
  actorId : Nat
  requestId : Nat
  key : String
  deriving Repr, ToJson

structure OracleStep where
  status : Nat
  used : Nat
  deriving Repr, ToJson

structure OracleScenario where
  name : String
  total : Nat
  requestDays : Nat
  operations : List OracleOperation
  expected : List OracleStep
  deriving Repr, ToJson

def oracleDepartment : DepartmentId := ⟨"eng"⟩
def oracleOwner : LeaveParty := ⟨1, .member oracleDepartment⟩
def oracleManager : LeaveParty := ⟨10, .manager oracleDepartment⟩
def oraclePeer : LeaveParty := ⟨11, .member oracleDepartment⟩
def oraclePolicy : LeavePolicy := ⟨5, 6, false⟩

def partyForId : Nat → LeaveParty
  | 1 => oracleOwner
  | 10 => oracleManager
  | _ => oraclePeer

def approvalConfigFor (total requestDays actorId : Nat) : Rails.ApprovalWorld.Config := {
  owner := oracleOwner
  actor := partyForId actorId
  totalDays := total
  requestDays := requestDays
  tenureMonths := 12
  policy := oraclePolicy
}

def creationConfigFor (total requestDays actorId : Nat) : Rails.RequestCreation.Config := {
  owner := oracleOwner
  actor := partyForId actorId
  totalDays := total
  usedDays := 0
  requestDays := requestDays
  tenureMonths := 12
  policy := oraclePolicy
}

def statusNumber : Rails.ApplicationWorld.StatusCode → Nat
  | .ok => 200
  | .created => 201
  | .unprocessable => 422
  | .forbidden => 403
  | .conflict => 409
  | .notFound => 404

def initialWorld (requestDays : Nat) (fixtureIds : List Nat) : Rails.ApplicationWorld.State := {
  usedDays := 0
  approvedRequestIds := []
  requests := fixtureIds.map fun id =>
    { id, requestedDays := requestDays, idempotencyKey := s!"fixture-{id}" }
}

def runOperations (total requestDays : Nat) : List OracleOperation → Rails.ApplicationWorld.State → List OracleStep
  | [], _ => []
  | operation :: rest, state =>
      let (next, status) := if operation.type == "approve" then
        Rails.ApplicationWorld.approve (approvalConfigFor total requestDays operation.actorId)
          operation.requestId state
      else
        Rails.ApplicationWorld.create (creationConfigFor total requestDays operation.actorId)
          operation.requestId operation.key state
      { status := statusNumber status, used := next.usedDays } :: runOperations total requestDays rest next

def operation (type : String) (actorId requestId : Nat) (key := "") : OracleOperation :=
  { type, actorId, requestId, key }

def mkScenario (name : String) (total requestDays : Nat) (operations : List OracleOperation) : OracleScenario :=
  let fixtureIds := if operations.any (fun op => op.type == "create_request") then []
                    else operations.filterMap fun op => if op.type == "approve" then some op.requestId else none
  { name, total, requestDays, operations,
    expected := runOperations total requestDays operations (initialWorld requestDays fixtureIds) }

def scenarios : List OracleScenario := [
  mkScenario "two requests compete for the remaining balance" 2 2
    [operation "approve" 10 1, operation "approve" 10 2],
  mkScenario "approval retry is idempotent" 5 2
    [operation "approve" 10 1, operation "approve" 10 1],
  mkScenario "creates an idempotent request without duplicating its database row" 4 1
    [operation "create_request" 1 1 "same-request", operation "create_request" 1 1 "same-request"],
  mkScenario "forbids a same-department member from approving a leave request" 4 2
    [operation "approve" 11 1],
  mkScenario "rejects an over-balance request without creating a row" 1 2
    [operation "create_request" 1 1 "too-many-days", operation "create_request" 1 1 "too-many-days"],
  mkScenario "creates once, approves once, and replays without consuming again" 4 2
    [operation "create_request" 1 1 "retry-1", operation "approve" 10 1, operation "approve" 10 1]
]

#eval IO.println (toJson scenarios).compress
