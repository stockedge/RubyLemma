import Rails.EffectTargetTypes
import Rails.ExtractedEffectTarget

/-!
# Prism extraction ↁEEffect target AST bridge

The generated `Rails.ExtractedEffectTarget` literals come from
`tools/generate_effect_target_lean.rb`, which runs the Prism extractor on the
real `rails_example/app/controllers/rails_leave_requests_controller.rb`.  The
theorems here prove that those extracted literals produce exactly the existing
`Rails.EffectBridge.targetCreateProgram` and `targetApproveProgram` terms.

Scope: the extracted shape is the bounded create/approve fragment (ordered
reads, transaction, writes, guards, status returns).  Arbitrary controllers,
model callbacks, association extensions, jobs, and rescue handlers are outside
this bridge and remain explicit boundaries in
`rails_example/formal/effect_boundaries.json`.
-/

namespace Rails.EffectTargetBridge

open Rails.EffectBridge
open Rails.EffectTargetTypes

/-- The extracted create target is the existing target program, for every
total/used/request-day input and replay flag. -/
theorem extractedCreateTarget_eq_targetCreateProgram
    (totalDays usedDays requestDays : Nat) (replay : Bool) :
    CreateTarget.toTargetStmt Rails.ExtractedEffectTarget.create totalDays usedDays requestDays replay =
      targetCreateProgram totalDays usedDays requestDays replay := by
  rfl

/-- The extracted approve target is the existing target program, including the
authorization, replay, approved, and rejected branches. -/
theorem extractedApproveTarget_eq_targetApproveProgram
    (authorized alreadyApproved : Bool) (totalDays usedDays requestDays : Nat) :
    ApproveTarget.toTargetStmt Rails.ExtractedEffectTarget.approve authorized alreadyApproved
        totalDays usedDays requestDays =
      targetApproveProgram authorized alreadyApproved totalDays usedDays requestDays := by
  rfl

/-- Running the extracted create target and the existing target program yields
the identical outcome for every fuel value and adapter. -/
theorem extractedCreateTarget_runs_as_target
    (adapter : LeanRuby.Effect.TransactionalAdapter Rails.ApplicationWorld.State)
    (fuel : Nat) (totalDays usedDays requestDays : Nat) (replay : Bool)
    (env : List (String × LeanRuby.CoreToRuby.Val))
    (state : LeanRuby.Effect.State (LeanRuby.Effect.TransactionState Rails.ApplicationWorld.State)) :
    evalTargetStmt adapter fuel
        (CreateTarget.toTargetStmt Rails.ExtractedEffectTarget.create totalDays usedDays requestDays replay)
        env state =
      evalTargetStmt adapter fuel (targetCreateProgram totalDays usedDays requestDays replay)
        env state := by
  rw [extractedCreateTarget_eq_targetCreateProgram]

/-- Running the extracted approve target and the existing target program yields
the identical outcome for every fuel value and adapter. -/
theorem extractedApproveTarget_runs_as_target
    (adapter : LeanRuby.Effect.TransactionalAdapter Rails.ApplicationWorld.State)
    (fuel : Nat) (authorized alreadyApproved : Bool) (totalDays usedDays requestDays : Nat)
    (env : List (String × LeanRuby.CoreToRuby.Val))
    (state : LeanRuby.Effect.State (LeanRuby.Effect.TransactionState Rails.ApplicationWorld.State)) :
    evalTargetStmt adapter fuel
        (ApproveTarget.toTargetStmt Rails.ExtractedEffectTarget.approve authorized alreadyApproved
          totalDays usedDays requestDays)
        env state =
      evalTargetStmt adapter fuel
        (targetApproveProgram authorized alreadyApproved totalDays usedDays requestDays)
        env state := by
  rw [extractedApproveTarget_eq_targetApproveProgram]

end Rails.EffectTargetBridge
