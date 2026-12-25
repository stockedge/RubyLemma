import Rails.TraceRefinement

/-!
Assume-guarantee abstraction soundness, CEGAR monotonicity, and S0..S5
weakest-link assurance levels for opaque external dependencies (such as native
C/Rust/Ruby Gems whose internals are not translated into Quint).

Key theorems:
- `coarse_overapproximates_concrete`: replacing a side-effect-free opaque
  dependency with a nondeterministic return value (`nondet`) yields a sound
  over-approximation (`ForwardSimulation`).
- `refined_overapproximates_concrete_of_contract`: restricting the `nondet`
  return value with a contract `C` preserves `ForwardSimulation` whenever the
  concrete dependency satisfies `C` (`ContractHolds`).
- `cegar_refinement_preserves_soundness` and `cegar_refinement_eliminates_spurious`:
  strengthening a contract monotonically shrinks abstract traces while
  eliminating spurious counterexamples and keeping concrete behaviors included.
- `nativeAuth_coarse_admits_self_approval_counterexample`,
  `unsound_contract_misses_bug`, and `nativeAuth_concrete_safe_under_contract`:
  concrete instantiation of the `NativeAuth.allowed?` approval workflow.
- `weakestLink_le_mem`, `unproved_contract_caps_at_S3`, and
  `unknown_effects_caps_at_S2`: algebraic guarantees for S0..S5 semantic
  preservation reporting.
-/

namespace Rails.AbstractionContract

open Rails.TraceRefinement

/-- Side-effect frame of an opaque external dependency. Only `pureReturnOnly`
    justifies return-value-only nondeterministic over-approximation. -/
inductive EffectFrame where
  | pureReturnOnly
  | mayRaise
  | mayMutateState
  | unknownEffects
  deriving DecidableEq, Repr

/-- Semantic model of an opaque external dependency (e.g. a C/Rust/Ruby Gem). -/
structure ExternalDependency (Arg Res : Type) where
  eval : Arg → Res → Prop
  frame : EffectFrame

/-- Assume-guarantee contract restricting the return value of a dependency. -/
structure DependencyContract (Arg Res : Type) where
  allows : Arg → Res → Prop

/-- A dependency satisfies a contract when every concrete return value is
    permitted by the contract. -/
def ContractHolds {Arg Res : Type}
    (dep : ExternalDependency Arg Res) (contract : DependencyContract Arg Res) : Prop :=
  ∀ a r, dep.eval a r → contract.allows a r

/-- Trivial conservative contract permitting every return value (`nondet`). -/
def coarseContract (Arg Res : Type) : DependencyContract Arg Res where
  allows := fun _ _ => True

/-- Contract `refined` is at least as tight as `base`. -/
def RefinesContract {Arg Res : Type}
    (refined base : DependencyContract Arg Res) : Prop :=
  ∀ a r, refined.allows a r → base.allows a r

/-- A transition template parameterized by the result of a single opaque
    dependency call. -/
structure ExternalStepSpec (State Arg Res Label : Type) where
  query : State → Label → Arg
  transition : State → Label → Res → State → Prop

/-- Concrete transition system querying the actual external dependency.
    Requires `dep.frame = .pureReturnOnly` so the external call has no
    unmodeled side effects outside its return value. -/
def concreteSystem {State Arg Res Label : Type}
    (spec : ExternalStepSpec State Arg Res Label)
    (dep : ExternalDependency Arg Res) : System State Label where
  step := fun s lbl s' =>
    dep.frame = .pureReturnOnly ∧
    ∃ r, dep.eval (spec.query s lbl) r ∧ spec.transition s lbl r s'

/-- Abstract transition system replacing the dependency with an arbitrary
    return value permitted by `contract` (`nondet r` guarded by `contract`). -/
def abstractSystem {State Arg Res Label : Type}
    (spec : ExternalStepSpec State Arg Res Label)
    (contract : DependencyContract Arg Res) : System State Label where
  step := fun s lbl s' =>
    ∃ r, contract.allows (spec.query s lbl) r ∧ spec.transition s lbl r s'

/-- Conservative over-approximation system using `coarseContract` (`nondet`). -/
def coarseSystem {State Arg Res Label : Type}
    (spec : ExternalStepSpec State Arg Res Label) : System State Label :=
  abstractSystem spec (coarseContract Arg Res)

/-- Any pure-return-only dependency is soundly over-approximated by `nondet`. -/
theorem coarse_overapproximates_concrete {State Arg Res Label : Type}
    (spec : ExternalStepSpec State Arg Res Label)
    (dep : ExternalDependency Arg Res) :
    ForwardSimulation (concreteSystem spec dep) (coarseSystem spec) Eq where
  step_simulates := by
    intro c a lbl c' hEq hStep
    subst hEq
    rcases hStep with ⟨_hPure, r, _hEval, hTrans⟩
    exact ⟨c', ⟨r, trivial, hTrans⟩, rfl⟩

/-- If `dep` satisfies `contract`, then `abstractSystem spec contract` soundly
    over-approximates `concreteSystem spec dep`. -/
theorem refined_overapproximates_concrete_of_contract {State Arg Res Label : Type}
    (spec : ExternalStepSpec State Arg Res Label)
    (dep : ExternalDependency Arg Res)
    (contract : DependencyContract Arg Res)
    (hContract : ContractHolds dep contract) :
    ForwardSimulation (concreteSystem spec dep) (abstractSystem spec contract) Eq where
  step_simulates := by
    intro c a lbl c' hEq hStep
    subst hEq
    rcases hStep with ⟨_hPure, r, hEval, hTrans⟩
    exact ⟨c', ⟨r, hContract _ _ hEval, hTrans⟩, rfl⟩

/-- Forward simulation lifts trace execution directly for identity relation. -/
theorem forwardSimulation_id_executes {State Label : Type}
    {concrete abstract : System State Label}
    (hSim : ForwardSimulation concrete abstract Eq)
    {labels : List Label} {s s' : State}
    (hExec : Executes concrete labels s s') :
    Executes abstract labels s s' := by
  induction hExec with
  | nil state => exact .nil state
  | cons hStep hTail ih =>
      obtain ⟨mid', hAbs, hEq⟩ := hSim.step_simulates rfl hStep
      subst hEq
      exact .cons hAbs ih

/-- Every concrete finite trace is contained in the contract-refined abstract
    model's traces (`α(Traces_Rails) ⊆ Traces_Quint`). -/
theorem concrete_traces_included_in_refined {State Arg Res Label : Type}
    (spec : ExternalStepSpec State Arg Res Label)
    (dep : ExternalDependency Arg Res)
    (contract : DependencyContract Arg Res)
    (hContract : ContractHolds dep contract)
    {labels : List Label} {s s' : State}
    (hExec : Executes (concreteSystem spec dep) labels s s') :
    Executes (abstractSystem spec contract) labels s s' :=
  forwardSimulation_id_executes
    (refined_overapproximates_concrete_of_contract spec dep contract hContract)
    hExec

/-- Any safety property proved for all traces of `abstractSystem spec contract`
    transfers to `concreteSystem spec dep` under `ContractHolds dep contract`. -/
theorem refined_safety_transfers_to_concrete {State Arg Res Label : Type}
    (spec : ExternalStepSpec State Arg Res Label)
    (dep : ExternalDependency Arg Res)
    (contract : DependencyContract Arg Res)
    (hContract : ContractHolds dep contract)
    (safe : List Label → State → State → Prop)
    (hAbsSafe : ∀ labels s s', Executes (abstractSystem spec contract) labels s s' → safe labels s s')
    {labels : List Label} {s s' : State}
    (hExec : Executes (concreteSystem spec dep) labels s s') :
    safe labels s s' :=
  hAbsSafe labels s s' (concrete_traces_included_in_refined spec dep contract hContract hExec)

/-- CEGAR monotonicity: strengthening a contract strictly or monotonically
    narrows the abstract transition relation. -/
theorem cegar_refinement_monotonic {State Arg Res Label : Type}
    (spec : ExternalStepSpec State Arg Res Label)
    (base refined : DependencyContract Arg Res)
    (hRefines : RefinesContract refined base) :
    ForwardSimulation (abstractSystem spec refined) (abstractSystem spec base) Eq where
  step_simulates := by
    intro c a lbl c' hEq hStep
    subst hEq
    rcases hStep with ⟨r, hAllowed, hTrans⟩
    exact ⟨c', ⟨r, hRefines _ _ hAllowed, hTrans⟩, rfl⟩

/-- CEGAR soundness: if a refined contract holds for the concrete dependency,
    refinement both narrows the abstract model and continues to over-approximate
    every concrete execution. -/
theorem cegar_refinement_preserves_soundness {State Arg Res Label : Type}
    (spec : ExternalStepSpec State Arg Res Label)
    (dep : ExternalDependency Arg Res)
    (base refined : DependencyContract Arg Res)
    (hRefines : RefinesContract refined base)
    (hHolds : ContractHolds dep refined)
    {labels : List Label} {s s' : State}
    (hExec : Executes (concreteSystem spec dep) labels s s') :
    Executes (abstractSystem spec refined) labels s s' ∧
    Executes (abstractSystem spec base) labels s s' := by
  have hRef := concrete_traces_included_in_refined spec dep refined hHolds hExec
  have hBase := forwardSimulation_id_executes (cegar_refinement_monotonic spec base refined hRefines) hRef
  exact ⟨hRef, hBase⟩

/-- CEGAR spurious-counterexample elimination: if a single-step counterexample
    requires a return value `r` forbidden by `refined`, and no other permitted
    return value can produce that successor state, then that step is eliminated
    in `abstractSystem spec refined`. -/
theorem cegar_refinement_eliminates_spurious_step {State Arg Res Label : Type}
    (spec : ExternalStepSpec State Arg Res Label)
    (refined : DependencyContract Arg Res)
    {s s' : State} {lbl : Label}
    (hNoAllowed : ∀ r, refined.allows (spec.query s lbl) r → ¬ spec.transition s lbl r s') :
    ¬ (abstractSystem spec refined).step s lbl s' := by
  intro hStep
  rcases hStep with ⟨r, hAllow, hTrans⟩
  exact hNoAllowed r hAllow hTrans

/-! ### Concrete Instantiation: NativeAuth Approval Workflow -/

/-- State of an approval request guarded by an opaque `NativeAuth.allowed?` Gem. -/
structure AuthApprovalState where
  applicant : Nat
  approvedBy : Option Nat
  deriving DecidableEq, Repr

/-- Action label: `actor` attempts to approve the request. -/
structure ApproveAction where
  actor : Nat
  deriving DecidableEq, Repr

/-- Query arguments `(actor, applicant)` passed to `NativeAuth.allowed?`. -/
abbrev AuthQuery := Nat × Nat

/-- Step specification corresponding to:
    ```ruby
    def approve(user, request)
      if NativeAuth.allowed?(user, request)
        request.update!(status: :approved)
      end
    end
    ``` -/
def nativeAuthSpec : ExternalStepSpec AuthApprovalState AuthQuery Bool ApproveAction where
  query := fun s act => (act.actor, s.applicant)
  transition := fun s act allowed s' =>
    s' = if allowed then { s with approvedBy := some act.actor } else s

/-- Safety invariant: no request is ever approved by its own applicant. -/
def NoSelfApproval (s : AuthApprovalState) : Prop :=
  s.approvedBy ≠ some s.applicant

/-- Assume-guarantee contract for `NativeAuth.allowed?`:
    `allowed == true → actor ≠ applicant`. -/
def noSelfApprovalContract : DependencyContract AuthQuery Bool where
  allows := fun q allowed => allowed = true → q.1 ≠ q.2

/-- 1. Under the conservative `nondet` coarse abstraction, a self-approval
    counterexample IS reachable in one step. -/
theorem nativeAuth_coarse_admits_self_approval_counterexample (applicant : Nat) :
    let init : AuthApprovalState := { applicant := applicant, approvedBy := none }
    let bad : AuthApprovalState := { applicant := applicant, approvedBy := some applicant }
    Executes (coarseSystem nativeAuthSpec) [{ actor := applicant }] init bad ∧
    ¬ NoSelfApproval bad := by
  dsimp only
  constructor
  · exact Executes.cons ⟨true, trivial, rfl⟩ (.nil _)
  · intro hSafe
    exact hSafe rfl

/-- 2. If the actual `NativeAuth` Gem has a bug allowing self-approval, an
    unverified guessed contract (`noSelfApprovalContract`) is FALSE and the
    concrete system violates `NoSelfApproval` despite the contract model being safe. -/
theorem unsound_contract_misses_bug (applicant : Nat) :
    let buggyGem : ExternalDependency AuthQuery Bool :=
      { eval := fun _ r => r = true, frame := .pureReturnOnly }
    let init : AuthApprovalState := { applicant := applicant, approvedBy := none }
    let bad : AuthApprovalState := { applicant := applicant, approvedBy := some applicant }
    ¬ ContractHolds buggyGem noSelfApprovalContract ∧
    Executes (concreteSystem nativeAuthSpec buggyGem) [{ actor := applicant }] init bad ∧
    ¬ NoSelfApproval bad := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro hHolds
    have hNeq : applicant ≠ applicant := hHolds (applicant, applicant) true rfl rfl
    exact hNeq rfl
  · exact Executes.cons ⟨rfl, true, rfl, rfl⟩ (.nil _)
  · intro hSafe
    exact hSafe rfl

/-- 3. Under the refined contract `noSelfApprovalContract`, every finite
    execution starting from a `NoSelfApproval` state preserves `NoSelfApproval`. -/
theorem nativeAuth_refined_preserves_no_self_approval
    {labels : List ApproveAction} {s s' : AuthApprovalState}
    (hInit : NoSelfApproval s)
    (hExec : Executes (abstractSystem nativeAuthSpec noSelfApprovalContract) labels s s') :
    NoSelfApproval s' := by
  induction hExec with
  | nil _ => exact hInit
  | @cons lbl rest st mid fin hStep _ ih =>
      apply ih
      rcases hStep with ⟨allowed, hContract, hTrans⟩
      cases allowed with
      | false =>
          simpa [nativeAuthSpec] using hTrans.symm ▸ hInit
      | true =>
          have hNeq : lbl.actor ≠ st.applicant := hContract rfl
          have hMid : mid = { st with approvedBy := some lbl.actor } := by
            simpa [nativeAuthSpec] using hTrans
          subst hMid
          intro hEq
          have : lbl.actor = st.applicant := Option.some.inj hEq
          exact hNeq this

/-- 4. Assume-guarantee transfer: if any concrete `NativeAuth` Gem satisfies
    `noSelfApprovalContract` and is `pureReturnOnly`, then every concrete
    execution preserves `NoSelfApproval`. -/
theorem nativeAuth_concrete_safe_under_contract
    (gem : ExternalDependency AuthQuery Bool)
    (hContract : ContractHolds gem noSelfApprovalContract)
    {labels : List ApproveAction} {s s' : AuthApprovalState}
    (hInit : NoSelfApproval s)
    (hExec : Executes (concreteSystem nativeAuthSpec gem) labels s s') :
    NoSelfApproval s' :=
  refined_safety_transfers_to_concrete
    nativeAuthSpec gem noSelfApprovalContract hContract
    (fun _ a b => NoSelfApproval a → NoSelfApproval b)
    (fun _ _ _ hAbs hA => nativeAuth_refined_preserves_no_self_approval hA hAbs)
    hExec hInit

/-! ### Semantic Preservation Levels (S0..S5) & Weakest-Link Algebra -/

/-- Six-level semantic preservation hierarchy:
    - `S0`: LLM-only translation / unverified heuristic
    - `S1`: Deterministic syntactic translation
    - `S2`: Observed runtime trace agreement (e.g. RSpec replay)
    - `S3`: Semantic preservation proved conditional on unproved/tested dependency contracts
    - `S4`: Sound abstraction proved including dependency contracts
    - `S5`: Semantic equivalence proved within the defined observation scope -/
inductive AssuranceLevel where
  | S0
  | S1
  | S2
  | S3
  | S4
  | S5
  deriving DecidableEq, Repr

def AssuranceLevel.rank : AssuranceLevel → Nat
  | .S0 => 0
  | .S1 => 1
  | .S2 => 2
  | .S3 => 3
  | .S4 => 4
  | .S5 => 5

def AssuranceLevel.le (a b : AssuranceLevel) : Prop :=
  a.rank ≤ b.rank

def AssuranceLevel.min (a b : AssuranceLevel) : AssuranceLevel :=
  if a.rank ≤ b.rank then a else b

/-- Status of an external dependency contract. -/
inductive ContractStatus where
  | none
  | assumed
  | tested
  | proved
  deriving DecidableEq, Repr

/-- Maximum assurance level permitted for a dependency given its side-effect
    frame and contract verification status. -/
def dependencyAssuranceCap (frame : EffectFrame) (status : ContractStatus) : AssuranceLevel :=
  match frame with
  | .pureReturnOnly =>
      match status with
      | .proved => .S4
      | .tested | .assumed => .S3
      | .none => .S2
  | .mayRaise | .mayMutateState | .unknownEffects => .S2

/-- Compute the overall assurance level by taking the weakest link across all
    component levels, starting from `base`. -/
def weakestLink (base : AssuranceLevel) : List AssuranceLevel → AssuranceLevel
  | [] => base
  | x :: xs => weakestLink (AssuranceLevel.min base x) xs

theorem AssuranceLevel.min_le_left (a b : AssuranceLevel) :
    AssuranceLevel.le (AssuranceLevel.min a b) a := by
  unfold AssuranceLevel.le AssuranceLevel.min
  split
  · exact Nat.le_refl _
  · rename_i h
    exact Nat.le_of_not_ge h

theorem AssuranceLevel.min_le_right (a b : AssuranceLevel) :
    AssuranceLevel.le (AssuranceLevel.min a b) b := by
  unfold AssuranceLevel.le AssuranceLevel.min
  split
  · assumption
  · exact Nat.le_refl _

theorem weakestLink_le_base (base : AssuranceLevel) (xs : List AssuranceLevel) :
    AssuranceLevel.le (weakestLink base xs) base := by
  induction xs generalizing base with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
      exact Nat.le_trans (ih (AssuranceLevel.min base x)) (AssuranceLevel.min_le_left base x)

/-- The overall assurance level never exceeds any individual component level. -/
theorem weakestLink_le_mem (base : AssuranceLevel) (xs : List AssuranceLevel)
    {lvl : AssuranceLevel} (hMem : lvl ∈ xs) :
    AssuranceLevel.le (weakestLink base xs) lvl := by
  induction xs generalizing base with
  | nil => cases hMem
  | cons x xs ih =>
      cases hMem with
      | head =>
          exact Nat.le_trans (weakestLink_le_base (AssuranceLevel.min base lvl) xs)
            (AssuranceLevel.min_le_right base lvl)
      | tail _ hTail =>
          exact ih (AssuranceLevel.min base x) hTail

/-- Any dependency whose contract is only `assumed` or `tested` (not `proved`)
    caps the overall assurance at `S3`. -/
theorem unproved_contract_caps_at_S3
    (base : AssuranceLevel) (xs : List AssuranceLevel)
    (frame : EffectFrame) (status : ContractStatus)
    (hNotProved : status ≠ .proved)
    (hIn : dependencyAssuranceCap frame status ∈ xs) :
    AssuranceLevel.le (weakestLink base xs) .S3 := by
  have hLe := weakestLink_le_mem base xs hIn
  have hCap : AssuranceLevel.le (dependencyAssuranceCap frame status) .S3 := by
    cases frame <;> cases status <;> simp [dependencyAssuranceCap, AssuranceLevel.le, AssuranceLevel.rank] at hNotProved ⊢
  exact Nat.le_trans hLe hCap

/-- Any dependency with unmodeled side effects (`mayRaise`, `mayMutateState`,
    or `unknownEffects`) caps return-only abstraction assurance at `S2`. -/
theorem unmodeled_effects_caps_at_S2
    (base : AssuranceLevel) (xs : List AssuranceLevel)
    (frame : EffectFrame) (status : ContractStatus)
    (hNotPure : frame ≠ .pureReturnOnly)
    (hIn : dependencyAssuranceCap frame status ∈ xs) :
    AssuranceLevel.le (weakestLink base xs) .S2 := by
  have hLe := weakestLink_le_mem base xs hIn
  have hCap : AssuranceLevel.le (dependencyAssuranceCap frame status) .S2 := by
    cases frame <;> simp [dependencyAssuranceCap, AssuranceLevel.le, AssuranceLevel.rank] at hNotPure ⊢
  exact Nat.le_trans hLe hCap

end Rails.AbstractionContract
