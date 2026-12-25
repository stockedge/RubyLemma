import Init

/-!
Neutral evaluation theorems for the six pure fixtures in
`test/fixtures/evaluation/neutral/`. These are reduced models of the Ruby
functions, not an equivalence proof between Ruby and Lean. The evaluation
records exactly this scope: a theorem checked over non-negative Nat inputs.
-/

namespace NeutralEval

inductive Role where
  | admin
  | manager (department : String)
  | member (department : String)
  | guest
  deriving DecidableEq, Repr

inductive Action where
  | read
  | approve (amount : Nat)
  | delete
  deriving DecidableEq, Repr

structure Resource where
  department : String
  archived : Bool
  approvalLimit : Nat
  deriving DecidableEq, Repr

/-- Mirrors `NeutralAuthorization.decide`. -/
def authorize (role : Role) (action : Action) (resource : Resource) : Bool :=
  if resource.archived && action != .read then
    false
  else
    match role with
    | .admin => true
    | .manager department => decide (department = resource.department)
    | .member department => decide (department = resource.department) && action == .read
    | .guest => false

theorem admin_can_read (resource : Resource) : authorize .admin .read resource = true := by
  cases resource.archived <;> simp [authorize]

theorem archived_non_read_is_denied (role : Role) (amount : Nat) (resource : Resource) :
    authorize role (.approve amount) { resource with archived := true } = false := by
  simp [authorize]

theorem member_cannot_approve (department : String) (amount : Nat) (resource : Resource) :
    authorize (.member department) (.approve amount) resource = false := by
  cases resource.archived <;> simp [authorize]

/-- Mirrors `NeutralApproval.approve?` over non-negative Nat inputs. -/
def approve (requester approver amount limit : Nat) (blocked : Bool) : Bool :=
  if blocked then
    false
  else if requester = approver then
    false
  else
    decide (amount ≤ limit)

theorem blocked_is_denied (requester approver amount limit : Nat) :
    approve requester approver amount limit true = false := by
  simp [approve]

theorem self_approval_is_denied (person amount limit : Nat) :
    approve person person amount limit false = false := by
  simp [approve]

theorem approved_within_limit {requester approver amount limit : Nat} (blocked : Bool)
    (h : approve requester approver amount limit blocked = true) : amount ≤ limit := by
  unfold approve at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · simpa using of_decide_eq_true h

/-- Mirrors `NeutralCalculation.prorate` over non-negative Nat inputs. -/
def prorate (total used period : Nat) : Nat :=
  total * used / period

theorem prorate_le_total {total used period : Nat} (h : used ≤ period) :
    prorate total used period ≤ total := by
  unfold prorate
  by_cases hp : period = 0
  · simp [hp]
  · apply Nat.div_le_of_le_mul
    calc
      total * used ≤ total * period := Nat.mul_le_mul_left total h
      _ = period * total := Nat.mul_comm total period

/-- Mirrors `NeutralBilling.line_total_cents` over non-negative Nat inputs. -/
def lineTotal (unit quantity basisPoints : Nat) : Nat :=
  let gross := unit * quantity
  gross - gross * basisPoints / 10000

theorem discount_leaves_nonnegative_total (unit quantity basisPoints : Nat) :
    lineTotal unit quantity basisPoints ≤ unit * quantity := by
  unfold lineTotal
  exact Nat.sub_le _ _

theorem total_plus_discount {unit quantity basisPoints : Nat} (h : basisPoints ≤ 10000) :
    lineTotal unit quantity basisPoints + unit * quantity * basisPoints / 10000 = unit * quantity := by
  unfold lineTotal
  apply Nat.sub_add_cancel
  apply Nat.div_le_of_le_mul
  calc
    unit * quantity * basisPoints ≤ unit * quantity * 10000 := Nat.mul_le_mul_left _ h
    _ = 10000 * (unit * quantity) := Nat.mul_comm (unit * quantity) 10000

/-- Mirrors `NeutralSync.resolve` over non-negative Nat inputs. -/
structure Resolution where
  status : String
  value : Option Nat
  version : Nat
  deriving DecidableEq, Repr

def resolve (localVersion localValue remoteVersion remoteValue baseVersion : Nat) : Resolution :=
  if localVersion = remoteVersion then
    { status := "in_sync", value := some localValue, version := localVersion }
  else if localVersion < remoteVersion then
    { status := "remote_wins", value := some remoteValue, version := remoteVersion }
  else if remoteVersion < baseVersion then
    { status := "local_wins", value := some localValue, version := localVersion }
  else
    { status := "conflict", value := none, version := localVersion }

theorem same_version_is_in_sync (version localValue remoteValue baseVersion : Nat) :
    (resolve version localValue version remoteValue baseVersion).status = "in_sync" := by
  simp [resolve]

theorem newer_remote_wins {localVersion remoteVersion : Nat} (h : localVersion < remoteVersion)
    (localValue remoteValue baseVersion : Nat) :
    (resolve localVersion localValue remoteVersion remoteValue baseVersion).status = "remote_wins" := by
  simp [resolve, Nat.ne_of_lt h, h]

theorem conflict_has_no_value (localVersion remoteVersion localValue remoteValue baseVersion : Nat)
    (hNewer : remoteVersion < localVersion) (hBase : baseVersion ≤ remoteVersion) :
    (resolve localVersion localValue remoteVersion remoteValue baseVersion).value = none := by
  simp [resolve, Nat.ne_of_gt hNewer, Nat.not_lt_of_le (Nat.le_of_lt hNewer), Nat.not_lt_of_le hBase]

/-- Mirrors `NeutralConcurrency.commit?` over non-negative Nat inputs. -/
def commit (current expected seats requested : Nat) : Bool :=
  if current = expected then
    decide (requested ≤ seats)
  else
    false

theorem version_mismatch_is_rejected {current expected seats requested : Nat}
    (h : current ≠ expected) : commit current expected seats requested = false := by
  simp [commit, h]

theorem accepted_request_fits {current expected seats requested : Nat}
    (h : commit current expected seats requested = true) : requested ≤ seats := by
  unfold commit at h
  split at h
  · simpa using of_decide_eq_true h
  · contradiction

end NeutralEval
