namespace Examples.Authorization

/-- Identity of a department. `==` is byte-exact on purpose: the caller must canonicalize
("  HR " and "hr" are one department) exactly once at the input boundary, before building a
`DepartmentId`. Doing it here would hide the difference from the proofs and from the Ruby
callers, and canonicalizing in two places lets the two copies drift apart. -/
structure DepartmentId where
  value : String
  deriving Repr, BEq

inductive Role where
  | admin
  | manager (department : DepartmentId)
  | member (department : DepartmentId)
  deriving Repr, BEq

inductive Action where
  | read
  | approve (amount : Nat)
  | delete
  deriving Repr, BEq

structure Resource where
  department : DepartmentId
  archived : Bool
  approvalLimit : Nat
  deriving Repr, BEq

/-- Document / ledger authorization.

Current-spec quirks kept on purpose (pinned by theorems below, not endorsed as ideal):
- An admin's `approve` ignores `approvalLimit`: admins are the top of the approval chain.
- A manager can `read` archived resources of their department, a member cannot: managers
  audit past records, members only work with live ones.
- Departments are compared by exact `DepartmentId` equality; no normalization happens here. -/
def authorize (role : Role) (action : Action) (res : Resource) : Bool :=
  match role, action with
  | .admin, .read => true
  | .admin, .approve _ => !res.archived
  | .admin, .delete => !res.archived
  | .manager dept, .read => dept == res.department
  | .manager dept, .approve amt =>
    dept == res.department && !res.archived && amt <= res.approvalLimit
  | .manager _, .delete => false
  | .member dept, .read => dept == res.department && !res.archived
  | .member _, .approve _ => false
  | .member _, .delete => false

theorem member_cannot_delete (dept : DepartmentId) (res : Resource) :
    authorize (.member dept) .delete res = false := by
  rfl

theorem manager_cannot_delete (dept : DepartmentId) (res : Resource) :
    authorize (.manager dept) .delete res = false := by
  rfl

theorem admin_can_always_read (res : Resource) :
    authorize .admin .read res = true := by
  rfl

theorem archived_cannot_be_approved (role : Role) (amt : Nat) (res : Resource)
    (hArch : res.archived = true) :
    authorize role (.approve amt) res = false := by
  cases role <;> simp [authorize, hArch]

theorem member_cannot_approve (dept : DepartmentId) (amt : Nat) (res : Resource) :
    authorize (.member dept) (.approve amt) res = false := by
  rfl

/-- A manager of another department can neither read nor approve. -/
theorem manager_of_other_department_is_denied (dept : DepartmentId) (res : Resource) (amt : Nat)
    (hOther : (dept == res.department) = false) :
    authorize (.manager dept) .read res = false ∧
    authorize (.manager dept) (.approve amt) res = false := by
  simp [authorize, hOther]

theorem member_of_other_department_cannot_read (dept : DepartmentId) (res : Resource)
    (hOther : (dept == res.department) = false) :
    authorize (.member dept) .read res = false := by
  simp [authorize, hOther]

/-- Boundary of the approval limit: `amount = limit` is allowed. -/
theorem manager_can_approve_up_to_limit (dept : DepartmentId) (res : Resource)
    (hDept : (dept == res.department) = true) (hLive : res.archived = false) :
    authorize (.manager dept) (.approve res.approvalLimit) res = true := by
  simp [authorize, hDept, hLive]

/-- Boundary of the approval limit: `amount = limit + 1` is denied. -/
theorem manager_cannot_approve_above_limit (dept : DepartmentId) (res : Resource) :
    authorize (.manager dept) (.approve (res.approvalLimit + 1)) res = false := by
  simp [authorize]

/-! ## Paid-leave authorization

Leave is a different question from document approval: it concerns two people (the one who
owns the leave balance and the one acting), so it takes both parties instead of a `Resource`.
Requesting (spending one's own balance) and approving (confirming someone else's request) are
separate actions so that nobody can both ask for and grant the same leave. -/

structure LeaveParty where
  employeeId : Nat
  role : Role
  deriving Repr, BEq

inductive LeaveAction where
  | view
  | request
  | approve
  deriving Repr, BEq

/-- Approval hierarchy. An admin supervises everyone; a manager supervises members of their own
department only. Managers and admins are therefore approved by admins (the top of the chain has
no one above it, so admins approve each other, which `authorizeLeave` allows because the
requester and approver must be different people). -/
def supervises (supervisor subordinate : Role) : Bool :=
  match supervisor, subordinate with
  | .admin, _ => true
  | .manager dept, .member subordinateDept => dept == subordinateDept
  | _, _ => false

def authorizeLeave (actor : LeaveParty) (action : LeaveAction) (owner : LeaveParty) : Bool :=
  match action with
  | .view => actor.employeeId == owner.employeeId || supervises actor.role owner.role
  | .request => actor.employeeId == owner.employeeId
  | .approve => !(actor.employeeId == owner.employeeId) && supervises actor.role owner.role

/-- Nobody approves their own leave request. -/
theorem leave_requester_cannot_approve_own_request (actor owner : LeaveParty)
    (hSame : actor.employeeId = owner.employeeId) :
    authorizeLeave actor .approve owner = false := by
  simp [authorizeLeave, hSame]

/-- Only the owner of the balance can request leave against it. -/
theorem leave_request_only_by_owner (actor owner : LeaveParty)
    (hAllowed : authorizeLeave actor .request owner = true) :
    actor.employeeId = owner.employeeId := by
  simpa [authorizeLeave] using hAllowed

theorem leave_member_cannot_approve (actorId : Nat) (dept : DepartmentId) (owner : LeaveParty) :
    authorizeLeave ⟨actorId, .member dept⟩ .approve owner = false := by
  simp [authorizeLeave, supervises]

theorem leave_manager_cannot_approve_manager_or_admin (actorId : Nat) (dept : DepartmentId)
    (owner : LeaveParty) (hOwner : owner.role = .admin ∨ ∃ d, owner.role = .manager d) :
    authorizeLeave ⟨actorId, .manager dept⟩ .approve owner = false := by
  rcases hOwner with h | ⟨d, h⟩ <;> simp [authorizeLeave, supervises, h]

theorem leave_manager_of_other_department_cannot_approve (actorId : Nat) (dept : DepartmentId)
    (owner : LeaveParty) (ownerDept : DepartmentId) (hRole : owner.role = .member ownerDept)
    (hOther : (dept == ownerDept) = false) :
    authorizeLeave ⟨actorId, .manager dept⟩ .approve owner = false := by
  simp [authorizeLeave, supervises, hRole, hOther]

theorem leave_manager_of_other_department_cannot_view (actorId : Nat) (dept : DepartmentId)
    (owner : LeaveParty) (ownerDept : DepartmentId) (hRole : owner.role = .member ownerDept)
    (hOther : (dept == ownerDept) = false) (hDifferentPerson : (actorId == owner.employeeId) = false) :
    authorizeLeave ⟨actorId, .manager dept⟩ .view owner = false := by
  simp [authorizeLeave, supervises, hRole, hOther, hDifferentPerson]

end Examples.Authorization
