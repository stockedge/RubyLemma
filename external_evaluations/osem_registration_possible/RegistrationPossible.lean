import Lean

inductive OsemEventState where
  | new | withdrawn | unconfirmed | confirmed | canceled | rejected
  deriving DecidableEq, BEq, Repr

/-- Abstraction of the real OSEM Event#registration_possible? method. -/
def registrationPossible (required : Bool) (state : OsemEventState)
    (maxAttendees : Option Nat) (registrationCount : Nat) : Bool :=
  if required && decide (state = .confirmed) then
    match maxAttendees with
    | none => true
    | some limit => decide (registrationCount < limit)
  else false

def registrationPossibleSpec (required : Bool) (state : OsemEventState)
    (maxAttendees : Option Nat) (registrationCount : Nat) : Prop :=
  required = true ∧ state = .confirmed ∧
    match maxAttendees with
    | none => True
    | some limit => registrationCount < limit

theorem registrationPossible_iff_spec (required : Bool) (state : OsemEventState)
    (maxAttendees : Option Nat) (registrationCount : Nat) :
    registrationPossible required state maxAttendees registrationCount = true ↔
      registrationPossibleSpec required state maxAttendees registrationCount := by
  cases required <;> cases state <;> cases maxAttendees <;>
    simp [registrationPossible, registrationPossibleSpec]

#print axioms registrationPossible_iff_spec
