import Rails.PolicyExpression

set_option linter.unusedSimpArgs false

/-!
# AXON-03: shared-misconception countermodels and observation separation

This module supplies the Lean-side countermodels and the equational laws used
by `lib/rails_formal/shared_misconception.rb` and
`tools/axon03_proof_oracle.rb`.

The target class of faults is not "implementation disagrees with a proven
specification" but "specification, implementation, and proof share the same
misconception".  The concrete model is a neutral tenant authorization policy:

* the normative rule is `admin AND same tenant`;
* the misleading rule deletes the tenant condition from both the
  specification and the implementation, so an internal spec/implementation
  proof still succeeds while an independently fixed expectation fails;
* a contradictory proof precondition makes an implication obligation
  vacuous, so proof acceptance alone is not evidence of the intended property;
* a decision-only observation matches while a denial still writes to the
  store, so observing `allowed` without `db_writes` misses the bug.

The theorems below concern the finite Lean model and the Boolean predicate
laws only.  They do not claim that the Ruby fixture, the Ruby parser, the
canonicalizer implementation, or MRI runtime are formally verified.
-/


namespace Rails.SharedMisconception

/-! ## Neutral tenant authorization model -/

inductive Role where
  | admin
  | member
  deriving DecidableEq, Repr, Inhabited

structure Actor where
  role : Role
  tenant : String
  deriving DecidableEq, Repr, Inhabited

structure Resource where
  tenant : String
  deriving DecidableEq, Repr, Inhabited

/-- Normative rule: an admin is allowed only inside the same tenant. -/
def normativeAllowed (actor : Actor) (resource : Resource) : Bool :=
  match actor.role with
  | .admin => actor.tenant == resource.tenant
  | .member => false

/-- Tenant-blind rule: the same misconception removes the tenant condition
from both the specification and the implementation. -/
def tenantBlindAllowed (actor : Actor) (_resource : Resource) : Bool :=
  match actor.role with
  | .admin => true
  | .member => false

/-- Full service observation: authorization decision and database writes. -/
structure Outcome where
  allowed : Bool
  writes : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Normal service: deny without a database write. -/
def normativeService (actor : Actor) (resource : Resource) : Outcome :=
  if normativeAllowed actor resource then
    { allowed := true, writes := 1 }
  else
    { allowed := false, writes := 0 }

/-- Faulty service: the decision is still negative on denial, but the denial
branch writes to the store. -/
def denialWriteBug (actor : Actor) (resource : Resource) : Outcome :=
  if normativeAllowed actor resource then
    { allowed := true, writes := 1 }
  else
    { allowed := false, writes := 1 }

/-- Decision-only projection used by a faulty observation configuration. -/
def decisionOnly (outcome : Outcome) : Bool := outcome.allowed

theorem same_tenant_admin_allowed :
    normativeAllowed ⟨.admin, "tenant-a"⟩ ⟨"tenant-a"⟩ = true := by decide

theorem different_tenant_admin_denied :
    normativeAllowed ⟨.admin, "tenant-a"⟩ ⟨"tenant-b"⟩ = false := by decide

theorem regular_user_same_tenant_denied :
    normativeAllowed ⟨.member, "tenant-a"⟩ ⟨"tenant-a"⟩ = false := by decide

theorem regular_user_different_tenant_denied :
    normativeAllowed ⟨.member, "tenant-a"⟩ ⟨"tenant-b"⟩ = false := by decide

/-- The shared misconception exists concretely: the wrong specification and
wrong implementation agree with each other, yet disagree with the normative
expectation at the different-tenant admin input. -/
theorem shared_tenant_removal_misconception :
    (∀ actor resource,
      tenantBlindAllowed actor resource = tenantBlindAllowed actor resource) ∧
    (∃ actor resource,
      tenantBlindAllowed actor resource ≠ normativeAllowed actor resource) ∧
    (tenantBlindAllowed ⟨.admin, "tenant-a"⟩ ⟨"tenant-b"⟩ = true ∧
      normativeAllowed ⟨.admin, "tenant-a"⟩ ⟨"tenant-b"⟩ = false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro actor resource
    rfl
  · exact ⟨⟨.admin, "tenant-a"⟩, ⟨"tenant-b"⟩, by decide⟩
  · decide

/-- Observing only the decision cannot distinguish the denial-write bug from
the normative service at the denied different-tenant admin input. -/
theorem decision_only_hides_denial_write :
    let actor : Actor := ⟨.admin, "tenant-a"⟩
    let resource : Resource := ⟨"tenant-b"⟩
    decisionOnly (denialWriteBug actor resource) =
      decisionOnly (normativeService actor resource) ∧
    (denialWriteBug actor resource).writes ≠
      (normativeService actor resource).writes := by
  decide

/-! ## Precondition satisfiability and vacuous proof obligations -/

/-- Primitive evaluation of an implication obligation over the checker's
Boolean precondition and goal. -/
def implicationObligation (precondition goal : Bool) : Bool :=
  !precondition || goal

/-- A precondition is usable only when it has at least one satisfying
assignment. -/
def preconditionSatisfiable (precondition : Bool) : Bool := precondition

/-- A contradictory precondition makes any implication obligation accepted;
therefore acceptance alone is vacuous evidence. -/
theorem contradictory_precondition_vacuous (goal : Bool) :
    implicationObligation false goal = true ∧
      preconditionSatisfiable false = false := by
  constructor <;> rfl

/-- Required observations are fixed independently. Dropping `db_writes` from
the checker's observation list is a detectable configuration change. -/
def requiredObservations : List String := ["allowed", "db_writes"]

def decisionOnlyObservations : List String := ["allowed"]

theorem observation_target_deletion_detected :
    decisionOnlyObservations ≠ requiredObservations := by decide

theorem db_writes_member_of_required_observations :
    "db_writes" ∈ requiredObservations := by decide

/-! ## Boolean predicate laws used by the independent proof oracle -/

inductive Predicate where
  | atom (name : String)
  | const (value : Bool)
  | not (operand : Predicate)
  | and (left right : Predicate)
  | or (left right : Predicate)
  deriving DecidableEq, Repr, Inhabited

def evalPredicate (env : String → Bool) : Predicate → Bool
  | .atom name => env name
  | .const value => value
  | .not operand => !evalPredicate env operand
  | .and left right => evalPredicate env left && evalPredicate env right
  | .or left right => evalPredicate env left || evalPredicate env right

/-- Structural agreement between a specification predicate and an
implementation predicate implies agreement for every valuation. -/
theorem same_predicate_same_eval (left right : Predicate) (h : left = right)
    (env : String → Bool) :
    evalPredicate env left = evalPredicate env right := by
  rw [h]

theorem evalPredicate_not_not (env : String → Bool) (operand : Predicate) :
    evalPredicate env (.not (.not operand)) = evalPredicate env operand := by
  simp [evalPredicate, Bool.not_not]

theorem evalPredicate_and_comm (env : String → Bool)
    (left right : Predicate) :
    evalPredicate env (.and left right) = evalPredicate env (.and right left) := by
  simp [evalPredicate, Bool.and_comm]

theorem evalPredicate_or_comm (env : String → Bool)
    (left right : Predicate) :
    evalPredicate env (.or left right) = evalPredicate env (.or right left) := by
  simp [evalPredicate, Bool.or_comm]

theorem evalPredicate_and_assoc (env : String → Bool)
    (left middle right : Predicate) :
    evalPredicate env (.and (.and left middle) right) =
      evalPredicate env (.and left (.and middle right)) := by
  simp [evalPredicate, Bool.and_assoc]

theorem evalPredicate_or_assoc (env : String → Bool)
    (left middle right : Predicate) :
    evalPredicate env (.or (.or left middle) right) =
      evalPredicate env (.or left (.or middle right)) := by
  simp [evalPredicate, Bool.or_assoc]

theorem evalPredicate_and_true (env : String → Bool) (operand : Predicate) :
    evalPredicate env (.and operand (.const true)) = evalPredicate env operand := by
  simp [evalPredicate]

theorem evalPredicate_and_true_left (env : String → Bool)
    (operand : Predicate) :
    evalPredicate env (.and (.const true) operand) = evalPredicate env operand := by
  simp [evalPredicate]

theorem evalPredicate_or_false (env : String → Bool) (operand : Predicate) :
    evalPredicate env (.or operand (.const false)) = evalPredicate env operand := by
  simp [evalPredicate]

theorem evalPredicate_or_false_left (env : String → Bool)
    (operand : Predicate) :
    evalPredicate env (.or (.const false) operand) = evalPredicate env operand := by
  simp [evalPredicate]

/-! ## Concrete positive and negative checks -/

example : normativeService ⟨.admin, "tenant-a"⟩ ⟨"tenant-a"⟩ =
    { allowed := true, writes := 1 } := by decide

example : normativeService ⟨.admin, "tenant-a"⟩ ⟨"tenant-b"⟩ =
    { allowed := false, writes := 0 } := by decide

example : decisionOnly (denialWriteBug ⟨.admin, "tenant-a"⟩ ⟨"tenant-b"⟩) = false ∧
    (denialWriteBug ⟨.admin, "tenant-a"⟩ ⟨"tenant-b"⟩).writes = 1 := by decide

example : preconditionSatisfiable true = true := by decide

example : implicationObligation true false = false := by decide

end Rails.SharedMisconception
