import Lean

namespace Rails.ApprovalAuthorization

structure Actor where
  role : String
  tenant : String
  id : Nat
  deriving DecidableEq

structure Request where
  tenant : String
  requesterId : Nat
  deriving DecidableEq

def canApprove (actor : Option Actor) (request : Request) : Bool :=
  match actor with
  | none => false
  | some user => user.role == "manager" && user.tenant == request.tenant && user.id != request.requesterId

def authorized (actor : Option Actor) (request : Request) : Bool :=
  match actor with
  | none => false
  | some user =>
      user.role == "manager" && user.tenant == request.tenant &&
        user.id != request.requesterId

theorem canApprove_iff_authorized (actor : Option Actor) (request : Request) :
    canApprove actor request = authorized actor request := by
  cases actor with
  | none => rfl
  | some user => rfl

#print axioms canApprove_iff_authorized

end Rails.ApprovalAuthorization
