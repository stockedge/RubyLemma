import Rails.TraceRefinement

/-!
Phase 3: Verification of generalized candidate specifications (including
LLM-proposed hypotheses) against extracted concrete RSpec test examples and
inductive safety invariants.

Formalization boundary:
- Proved in Lean:
  1. `SpecEntailsSuite`: a candidate generalized transition specification
     non-vacuously satisfies every concrete test example (`guard = true` and
     `next = expectedAfter`).
  2. `checkSuite_iff_entails` and `firstViolation?_refutes`: verified boolean
     checker and sound refutation of inconsistent candidate specifications.
  3. `VerifiedGeneralization` and `verifiedGeneralization_preserves_invariant_all_reachable`:
     combines finite test entailment with inductive safety over arbitrary finite
     reachable traces (`Rails.TraceRefinement.Executes`).
  4. Concrete verified instances for the account withdrawal specification and
     the Rails leave-usage specification, plus a negative refutation of an
     erroneous candidate hypothesis.
- Not claimed:
  1. That a verified candidate specification equals an arbitrary unmodeled Ruby
     or Rails implementation; implementation conformance is bridged separately
     by refinement proofs (Phase 4/5) and runtime replay/contract testing.
  2. Semantic equivalence between natural-language LLM prose and formal Lean
     predicates.
-/

namespace Rails.SpecEntailment

open Rails.TraceRefinement

/-- Candidate generalized functional transition specification with an executable
    admissibility guard and deterministic next-state function. -/
structure FunctionalSpec (State Input : Type) where
  guard : State → Input → Bool
  next : State → Input → State

/-- Induce a labeled transition system whose transitions satisfy `guard` and
    update state via `next`. -/
def FunctionalSpec.toSystem {State Input : Type} (spec : FunctionalSpec State Input) :
    System State Input where
  step s inp s' := spec.guard s inp = true ∧ s' = spec.next s inp

/-- A concrete input/output example extracted from an existing RSpec suite. -/
structure ConcreteExample (State Input : Type) where
  label : String
  before : State
  input : Input
  expectedAfter : State
  deriving Repr, BEq, DecidableEq

/-- A generalized specification non-vacuously entails a concrete test example
    when the guard admits `(before, input)` and `next` reproduces `expectedAfter`. -/
def SpecEntailsExample {State Input : Type}
    (spec : FunctionalSpec State Input) (ex : ConcreteExample State Input) : Prop :=
  spec.guard ex.before ex.input = true ∧ spec.next ex.before ex.input = ex.expectedAfter

/-- A generalized specification entails every example in a concrete test suite. -/
def SpecEntailsSuite {State Input : Type}
    (spec : FunctionalSpec State Input) (suite : List (ConcreteExample State Input)) : Prop :=
  ∀ ex ∈ suite, SpecEntailsExample spec ex

def checkExample {State Input : Type} [DecidableEq State]
    (spec : FunctionalSpec State Input) (ex : ConcreteExample State Input) : Bool :=
  spec.guard ex.before ex.input && decide (spec.next ex.before ex.input = ex.expectedAfter)

def checkSuite {State Input : Type} [DecidableEq State]
    (spec : FunctionalSpec State Input) (suite : List (ConcreteExample State Input)) : Bool :=
  suite.all (checkExample spec)

def firstViolation? {State Input : Type} [DecidableEq State]
    (spec : FunctionalSpec State Input) (suite : List (ConcreteExample State Input)) :
    Option (ConcreteExample State Input) :=
  suite.find? (fun ex => !checkExample spec ex)

theorem checkExample_iff {State Input : Type} [DecidableEq State]
    (spec : FunctionalSpec State Input) (ex : ConcreteExample State Input) :
    checkExample spec ex = true ↔ SpecEntailsExample spec ex := by
  simp [checkExample, SpecEntailsExample]

/-- Verified decision procedure: `checkSuite` returns `true` iff the generalized
    specification non-vacuously entails every concrete test example. -/
theorem checkSuite_iff_entails {State Input : Type} [DecidableEq State]
    (spec : FunctionalSpec State Input) (suite : List (ConcreteExample State Input)) :
    checkSuite spec suite = true ↔ SpecEntailsSuite spec suite := by
  simp only [checkSuite, List.all_eq_true, SpecEntailsSuite]
  exact ⟨fun h ex hMem => (checkExample_iff spec ex).mp (h ex hMem),
         fun h ex hMem => (checkExample_iff spec ex).mpr (h ex hMem)⟩

/-- Sound refutation: if `firstViolation?` returns `some ex`, then `ex` is a
    witness in `suite` proving that `spec` fails to entail the test suite. -/
theorem firstViolation?_refutes {State Input : Type} [DecidableEq State]
    (spec : FunctionalSpec State Input) (suite : List (ConcreteExample State Input))
    (ex : ConcreteExample State Input)
    (hFind : firstViolation? spec suite = some ex) :
    ex ∈ suite ∧ ¬ SpecEntailsExample spec ex ∧ ¬ SpecEntailsSuite spec suite := by
  have hMem : ex ∈ suite := List.mem_of_find?_eq_some hFind
  have hPred : (!checkExample spec ex) = true :=
    List.find?_some (p := fun ex => !checkExample spec ex) hFind
  have hNotCheck : checkExample spec ex = false := by
    cases h : checkExample spec ex <;> simp [h] at hPred ⊢
  have hNotEx : ¬ SpecEntailsExample spec ex := by
    intro hEnt
    have := (checkExample_iff spec ex).mpr hEnt
    simp [hNotCheck] at this
  have hNotSuite : ¬ SpecEntailsSuite spec suite := fun hAll => hNotEx (hAll ex hMem)
  exact ⟨hMem, hNotEx, hNotSuite⟩

/-- Bundle certifying that a generalized specification both explains every
    extracted concrete test example and inductively preserves a safety invariant. -/
structure VerifiedGeneralization (State Input : Type) where
  spec : FunctionalSpec State Input
  examples : List (ConcreteExample State Input)
  invariant : State → Prop
  entails_examples : SpecEntailsSuite spec examples
  preserves_invariant :
    ∀ s inp, invariant s → spec.guard s inp = true → invariant (spec.next s inp)

/-- Inductive invariant preservation lifts to arbitrary finite reachable traces
    of the generalized specification. -/
theorem verifiedGeneralization_preserves_invariant_all_reachable
    {State Input : Type} (vg : VerifiedGeneralization State Input)
    {inputs : List Input} {s₀ sₙ : State}
    (hInit : vg.invariant s₀)
    (hExec : Executes vg.spec.toSystem inputs s₀ sₙ) :
    vg.invariant sₙ := by
  induction hExec with
  | nil _ => exact hInit
  | @cons inp rest initial middle final hStep _ ih =>
      rcases hStep with ⟨hGuard, hNext⟩
      apply ih
      rw [hNext]
      exact vg.preserves_invariant initial inp hInit hGuard

/-- Every concrete example in a verified generalization corresponds to a valid
    one-step transition in `vg.spec.toSystem`. -/
theorem verifiedGeneralization_examples_are_valid_steps
    {State Input : Type} (vg : VerifiedGeneralization State Input)
    {ex : ConcreteExample State Input} (hMem : ex ∈ vg.examples) :
    vg.spec.toSystem.step ex.before ex.input ex.expectedAfter := by
  have h := vg.entails_examples ex hMem
  exact ⟨h.1, h.2.symm⟩

-- ---------------------------------------------------------------------------
-- Concrete instance 1: Account withdrawal specification
-- ---------------------------------------------------------------------------

def withdraw (balance amount : Int) : Int :=
  balance - amount

def withdrawSpec : FunctionalSpec Int Int where
  guard balance amount := decide (0 ≤ amount ∧ amount ≤ balance)
  next := withdraw

def withdrawExamples : List (ConcreteExample Int Int) := [
  { label := "withdraw_1000_300", before := 1000, input := 300, expectedAfter := 700 },
  { label := "withdraw_500_200",  before := 500,  input := 200, expectedAfter := 300 },
  { label := "withdraw_800_800",  before := 800,  input := 800, expectedAfter := 0 }
]

theorem withdraw_existing_test_1000_300 : withdraw 1000 300 = 700 := by decide

theorem withdraw_entails_examples : SpecEntailsSuite withdrawSpec withdrawExamples :=
  (checkSuite_iff_entails withdrawSpec withdrawExamples).mp rfl

theorem withdraw_non_negative (balance amount : Int)
    (_hBal : balance ≥ 0) (hGuard : withdrawSpec.guard balance amount = true) :
    withdrawSpec.next balance amount ≥ 0 := by
  simp only [withdrawSpec, withdraw, decide_eq_true_eq] at hGuard ⊢
  omega

def withdrawVerifiedGeneralization : VerifiedGeneralization Int Int where
  spec := withdrawSpec
  examples := withdrawExamples
  invariant balance := balance ≥ 0
  entails_examples := withdraw_entails_examples
  preserves_invariant := withdraw_non_negative

/-- Any finite sequence of admissible withdrawals from a non-negative balance
    keeps the account balance non-negative. -/
theorem withdraw_non_negative_all_reachable
    {amounts : List Int} {b₀ bₙ : Int}
    (hInit : b₀ ≥ 0)
    (hExec : Executes withdrawSpec.toSystem amounts b₀ bₙ) :
    bₙ ≥ 0 :=
  verifiedGeneralization_preserves_invariant_all_reachable
    withdrawVerifiedGeneralization hInit hExec

-- Negative check: a plausible but off-by-one LLM hypothesis is soundly refuted.
def buggyWithdrawSpec : FunctionalSpec Int Int where
  guard balance amount := decide (0 ≤ amount ∧ amount ≤ balance)
  next balance amount := balance - amount - 1

theorem buggyWithdraw_refuted :
    ¬ SpecEntailsSuite buggyWithdrawSpec withdrawExamples := by
  have hFind : firstViolation? buggyWithdrawSpec withdrawExamples =
      some { label := "withdraw_1000_300", before := 1000, input := 300, expectedAfter := 700 } :=
    rfl
  exact (firstViolation?_refutes buggyWithdrawSpec withdrawExamples _ hFind).2.2

-- ---------------------------------------------------------------------------
-- Concrete instance 2: Rails leave-usage generalized specification
-- ---------------------------------------------------------------------------

def leaveUsageSpec (totalDays : Nat) : FunctionalSpec Nat Nat where
  guard used days := decide (0 < days ∧ used + days ≤ totalDays)
  next used days := used + days

def leaveUsageExamples : List (ConcreteExample Nat Nat) := [
  { label := "approve_first_2_days",  before := 0, input := 2, expectedAfter := 2 },
  { label := "approve_second_2_days", before := 2, input := 2, expectedAfter := 4 }
]

theorem leaveUsage_entails_examples : SpecEntailsSuite (leaveUsageSpec 4) leaveUsageExamples :=
  (checkSuite_iff_entails (leaveUsageSpec 4) leaveUsageExamples).mp rfl

theorem leaveUsage_preserves_within_balance (totalDays : Nat) (used days : Nat)
    (_hWithin : used ≤ totalDays)
    (hGuard : (leaveUsageSpec totalDays).guard used days = true) :
    (leaveUsageSpec totalDays).next used days ≤ totalDays := by
  simp only [leaveUsageSpec, decide_eq_true_eq] at hGuard ⊢
  omega

def leaveUsageVerifiedGeneralization : VerifiedGeneralization Nat Nat where
  spec := leaveUsageSpec 4
  examples := leaveUsageExamples
  invariant used := used ≤ 4
  entails_examples := leaveUsage_entails_examples
  preserves_invariant := leaveUsage_preserves_within_balance 4

theorem leaveUsage_within_balance_all_reachable
    {requests : List Nat} {u₀ uₙ : Nat}
    (hInit : u₀ ≤ 4)
    (hExec : Executes (leaveUsageSpec 4).toSystem requests u₀ uₙ) :
    uₙ ≤ 4 :=
  verifiedGeneralization_preserves_invariant_all_reachable
    leaveUsageVerifiedGeneralization hInit hExec

end Rails.SpecEntailment
