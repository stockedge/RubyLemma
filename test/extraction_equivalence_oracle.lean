import Lean
import Rails.ExtractionEquivalence

open Lean
open Rails.ExtractionEquivalence

def authRows : List (String × String × String × Bool) :=
  authDomain.map fun (role, actorDepartment, ownerDepartment) =>
    (role, actorDepartment, ownerDepartment,
      extractedAuthorize role actorDepartment ownerDepartment)

def feeRows : List (Int × Bool) :=
  feeDomain.map fun amount => (amount, extractedFeeWithinLimit amount)

def balanceRows : List (Int × Int × Int × Bool) :=
  balanceDomain.map fun (used, requestedDays, total) =>
    (used, requestedDays, total,
      extractedBalanceSufficient used requestedDays total)

def approvalRows : List (Int × Bool) :=
  approvalDomain.map fun approvedById =>
    (approvedById, extractedApprovalOpen approvedById)

def authJson : Json :=
  Json.arr <| (authRows.map fun (role, actorDepartment, ownerDepartment, result) =>
    Json.mkObj [
      ("input", Json.mkObj [
        ("actor_role", toJson role),
        ("actor_department", toJson actorDepartment),
        ("owner_department", toJson ownerDepartment)
      ]),
      ("result", toJson result)
    ]).toArray

def feeJson : Json :=
  Json.arr <| (feeRows.map fun (amount, result) =>
    Json.mkObj [
      ("input", Json.mkObj [("amount", toJson amount)]),
      ("result", toJson result)
    ]).toArray

def balanceJson : Json :=
  Json.arr <| (balanceRows.map fun (used, requestedDays, total, result) =>
    Json.mkObj [
      ("input", Json.mkObj [
        ("used", toJson used),
        ("requested_days", toJson requestedDays),
        ("total", toJson total)
      ]),
      ("result", toJson result)
    ]).toArray

def approvalJson : Json :=
  Json.arr <| (approvalRows.map fun (approvedById, result) =>
    Json.mkObj [
      ("input", Json.mkObj [("approved_by_id", toJson approvedById)]),
      ("result", toJson result)
    ]).toArray

def oracleJson : Json :=
  Json.mkObj [
    ("module", "Rails.ExtractionEquivalence"),
    ("leave_authorized", authJson),
    ("fee_within_limit", feeJson),
    ("balance_sufficient", balanceJson),
    ("approval_open", approvalJson)
  ]

#eval IO.println oracleJson.compress
