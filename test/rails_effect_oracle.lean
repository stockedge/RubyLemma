import Lean
import Rails.LeaveApproval

open Lean
open Examples.Authorization
open Examples.PaidLeave
open Rails.LeaveApproval

def effectAlphabet : List Effect := [
  .beginTransaction, .commit, .employeeRead, .requestRead, .auditRead,
  .requestInsert, .employeeUpdate, .requestUpdate, .auditInsert
]

def labels (effects : List Effect) : List String := effects.map effectLabel

def department : DepartmentId := ⟨"eng"⟩
def owner : LeaveParty := ⟨1, .member department⟩
def manager : LeaveParty := ⟨10, .manager department⟩
def policy : LeavePolicy := ⟨5, 6, false⟩

def approvalConfig (actor : LeaveParty) : Config := {
  owner := owner
  actor := actor
  requestDays := 2
  totalDays := 4
  tenureMonths := 12
  policy := policy
}

def pendingState (used : Nat) : State := {
  used := used
  status := .pending
  approvedEventCount := 0
}

def approvedState : State := {
  used := 2
  status := .approved 10 2 2
  approvedEventCount := 1
}

def traces : List (String × List Effect) := [
  ("create_unauthorized", creationEffects false true false true),
  ("create_insert_with_key", creationEffects true true false true),
  ("create_retry_with_key", creationEffects true true true true),
  ("create_reject_with_key", creationEffects true true false false),
  ("create_insert_without_key", creationEffects true false false true),
  ("create_reject_without_key", creationEffects true false false false),
  ("approve_unauthorized", approvalEffects (approvalConfig ⟨11, .member department⟩) (pendingState 0)),
  ("approve_insert", approvalEffects (approvalConfig manager) (pendingState 0)),
  ("approve_retry", approvalEffects (approvalConfig manager) approvedState),
  ("approve_reject", approvalEffects (approvalConfig manager) (pendingState 4))
]

def contractJson : Json := Json.mkObj [
  ("alphabet", toJson (effectAlphabet.map effectLabel)),
  ("traces", Json.mkObj (traces.map fun (name, effects) => (name, toJson (labels effects))))
]

#eval IO.println contractJson.compress
