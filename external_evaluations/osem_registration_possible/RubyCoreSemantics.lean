import Lean
import RubyCore.Booted
import RubyCore.Interp

open RubyCore

namespace OsemRubyCore

open Lean Elab Tactic Meta

elab "kernel_rfl" : tactic => do
  let goal ← getMainGoal
  let type ← instantiateMVars (← goal.getType)
  let some (_, lhs, _) := type.eq? | throwError "kernel_rfl expects an equality"
  goal.assign (← mkEqRefl lhs)

inductive OsemState where
  | new | withdrawn | unconfirmed | confirmed | canceled | rejected
  deriving DecidableEq, Repr

def abstractRule (required : Bool) (state : OsemState)
    (limit : Option Nat) (count : Nat) : Bool :=
  required && decide (state = .confirmed) &&
    match limit with
    | none => true
    | some maximum => decide (count < maximum)

def registrationMethod : RubyCore.Expr :=
  .def' "registration_possible?"
    [.req "require_registration", .req "state", .req "max_attendees", .req "registration_count"]
    (.seq [
      .if'
        (.send (some (.seq [
          .vasgn .lvar "__dt_t1" (.var .lvar "require_registration"),
          .if' (.var .lvar "__dt_t1")
            (.send (some (.var .lvar "state")) "==" [.str "confirmed"] none)
            (some (.var .lvar "__dt_t1"))
        ])) "!" [] none)
        (.ret (some .fls)) none,
      .if' (.send (some (.var .lvar "max_attendees")) "nil?" [] none)
        (.ret (some .tru)) none,
      .send (some (.var .lvar "registration_count")) "<"
        [.var .lvar "max_attendees"] none
    ])

/-- RubyLean's `--lean-term` output for the Prism-extracted method body after
    replacing only `registrations.count` with `registration_count`. The live
    OSEM runner regenerates this term from the pinned Rails source and requires
    byte-for-byte equality with the checked-in projection artifact. -/
def extractedRegistrationMethod : RubyCore.Expr :=
  RubyCore.Expr.def'
    "registration_possible?"
    [RubyCore.Param.req "require_registration",
     RubyCore.Param.req "state",
     RubyCore.Param.req "max_attendees",
     RubyCore.Param.req "registration_count"]
    (RubyCore.Expr.seq
      [RubyCore.Expr.if'
         (RubyCore.Expr.send
           (some (RubyCore.Expr.seq
              [RubyCore.Expr.vasgn
                 (RubyCore.VarKind.lvar)
                 "__dt_t1"
                 (RubyCore.Expr.var (RubyCore.VarKind.lvar) "require_registration"),
               RubyCore.Expr.if'
                 (RubyCore.Expr.var (RubyCore.VarKind.lvar) "__dt_t1")
                 (RubyCore.Expr.send
                   (some (RubyCore.Expr.var (RubyCore.VarKind.lvar) "state"))
                   "=="
                   [RubyCore.Expr.str "confirmed"]
                   none)
                 (some (RubyCore.Expr.var (RubyCore.VarKind.lvar) "__dt_t1"))]))
           "!"
           []
           none)
         (RubyCore.Expr.ret (some RubyCore.Expr.fls))
         none,
       RubyCore.Expr.if'
         (RubyCore.Expr.send
           (some (RubyCore.Expr.var (RubyCore.VarKind.lvar) "max_attendees"))
           "nil?"
           []
           none)
         (RubyCore.Expr.ret (some RubyCore.Expr.tru))
         none,
       RubyCore.Expr.send
         (some (RubyCore.Expr.var (RubyCore.VarKind.lvar) "registration_count"))
         "<"
         [RubyCore.Expr.var (RubyCore.VarKind.lvar) "max_attendees"]
         none])

/-- The hand-written semantic model is definitionally identical to the
    RubyLean AST produced from the pinned Rails method projection. -/
theorem extracted_registration_method_matches_model :
    extractedRegistrationMethod = registrationMethod := rfl

def stateString : OsemState → String
  | .new => "new"
  | .withdrawn => "withdrawn"
  | .unconfirmed => "unconfirmed"
  | .confirmed => "confirmed"
  | .canceled => "canceled"
  | .rejected => "rejected"

def rubyInt (n : Nat) : RubyCore.Expr := .int n

def callProgram (required : Bool) (state : OsemState)
    (limit : Option Nat) (count : Nat) : RubyCore.Expr :=
  .seq [registrationMethod,
    .send none "registration_possible?"
      [if required then .tru else .fls, .str (stateString state),
       limit.elim .nil rubyInt, rubyInt count] none]

def boot (program : RubyCore.Expr) : Machine :=
  match Prelude.initOnBooted program with
  | .ok machine => machine
  | .error _ => default

def resultBool : Interp.RunResult → Option Bool
  | .value (.bool value) _ => some value
  | _ => none

def rubyCoreResult (required : Bool) (state : OsemState)
    (limit : Option Nat) (count : Nat) : Option Bool :=
  resultBool (Interp.run 500 (boot (callProgram required state limit count)))

theorem rubyCore_rejects_nonconfirmed (required : Bool) (state : OsemState)
    (hState : state ≠ .confirmed) (limit : Option Nat) (count : Nat) :
    rubyCoreResult required state limit count = some false := by
  cases state with
  | confirmed => contradiction
  | new => cases required <;> cases limit <;> kernel_rfl
  | withdrawn => cases required <;> cases limit <;> kernel_rfl
  | unconfirmed => cases required <;> cases limit <;> kernel_rfl
  | canceled => cases required <;> cases limit <;> kernel_rfl
  | rejected => cases required <;> cases limit <;> kernel_rfl

theorem rubyCore_unlimited_returns_requirement (required : Bool) (count : Nat) :
    rubyCoreResult required .confirmed none count = some required := by
  cases required <;> kernel_rfl

theorem rubyCore_finite_limit_matches_integer_order (count maximum : Nat) :
    rubyCoreResult true .confirmed (some maximum) count =
      some (compare (Int.ofNat count) (Int.ofNat maximum) == .lt) := by
  kernel_rfl

theorem rubyCore_finite_limit_matches_comparison (count maximum : Nat) :
    rubyCoreResult true .confirmed (some maximum) count =
      some (decide (count < maximum)) := by
  rw [rubyCore_finite_limit_matches_integer_order]
  cases hcmp : compare (Int.ofNat count) (Int.ofNat maximum) with
  | lt =>
      have hlt : count < maximum :=
        Int.ofNat_lt.mp (Int.compare_eq_lt.mp hcmp)
      simp [hlt]
  | eq | gt =>
      have hnotInt : ¬ (Int.ofNat count < Int.ofNat maximum) := by
        intro hlt
        have hltCmp := Int.compare_eq_lt.mpr hlt
        rw [hcmp] at hltCmp
        cases hltCmp
      have hnot : ¬ count < maximum := fun hlt =>
        hnotInt (Int.ofNat_lt.mpr hlt)
      simp [hnot]

theorem rubyCore_disabled_rejects_all (state : OsemState) (limit : Option Nat)
    (count : Nat) : rubyCoreResult false state limit count = some false := by
  cases state <;> cases limit <;> kernel_rfl

theorem rubyCore_refines_abstraction_nonconfirmed (required : Bool) (state : OsemState)
    (hState : state ≠ .confirmed) (limit : Option Nat) (count : Nat) :
    rubyCoreResult required state limit count = some (abstractRule required state limit count) := by
  rw [rubyCore_rejects_nonconfirmed required state hState limit count]
  simp [abstractRule, hState]

theorem rubyCore_refines_abstraction_unlimited (required : Bool) (count : Nat) :
    rubyCoreResult required .confirmed none count =
      some (abstractRule required .confirmed none count) := by
  rw [rubyCore_unlimited_returns_requirement]
  simp [abstractRule]

theorem rubyCore_refines_abstraction_finite_limit (count maximum : Nat) :
    rubyCoreResult true .confirmed (some maximum) count =
      some (abstractRule true .confirmed (some maximum) count) := by
  rw [rubyCore_finite_limit_matches_comparison]
  simp [abstractRule]

theorem rubyCore_refines_abstraction_disabled (state : OsemState) (limit : Option Nat)
    (count : Nat) :
    rubyCoreResult false state limit count = some (abstractRule false state limit count) := by
  rw [rubyCore_disabled_rejects_all]
  simp [abstractRule]

/-- The complete projected OSEM method refines its abstraction for every
    input in this method's abstract domain: every event state, registration
    flag, optional natural-number limit, and natural-number registration
    count. The theorem closes the finite-limit branch for all Nat values.
    It assumes `registrationMethod` is the correct projection of the Rails
    source; Prism extraction and ActiveRecord association substitution are
    checked separately and are not proved here. -/
theorem rubyCore_refines_abstraction_all (required : Bool) (state : OsemState)
    (limit : Option Nat) (count : Nat) :
    rubyCoreResult required state limit count =
      some (abstractRule required state limit count) := by
  cases required with
  | false => exact rubyCore_refines_abstraction_disabled state limit count
  | true =>
      cases state with
      | new => exact rubyCore_refines_abstraction_nonconfirmed true .new (by decide) limit count
      | withdrawn => exact rubyCore_refines_abstraction_nonconfirmed true .withdrawn (by decide) limit count
      | unconfirmed => exact rubyCore_refines_abstraction_nonconfirmed true .unconfirmed (by decide) limit count
      | canceled => exact rubyCore_refines_abstraction_nonconfirmed true .canceled (by decide) limit count
      | rejected => exact rubyCore_refines_abstraction_nonconfirmed true .rejected (by decide) limit count
      | confirmed =>
          cases limit with
          | none => exact rubyCore_refines_abstraction_unlimited true count
          | some maximum => exact rubyCore_refines_abstraction_finite_limit count maximum

end OsemRubyCore

#print axioms OsemRubyCore.rubyCore_rejects_nonconfirmed
#print axioms OsemRubyCore.rubyCore_unlimited_returns_requirement
#print axioms OsemRubyCore.rubyCore_finite_limit_matches_integer_order
#print axioms OsemRubyCore.rubyCore_finite_limit_matches_comparison
#print axioms OsemRubyCore.rubyCore_refines_abstraction_nonconfirmed
#print axioms OsemRubyCore.rubyCore_refines_abstraction_unlimited
#print axioms OsemRubyCore.rubyCore_refines_abstraction_finite_limit
#print axioms OsemRubyCore.rubyCore_refines_abstraction_disabled
#print axioms OsemRubyCore.rubyCore_refines_abstraction_all
#print axioms OsemRubyCore.extracted_registration_method_matches_model
