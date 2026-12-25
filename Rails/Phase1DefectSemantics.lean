/-
  Phase 5 Formal Semantics & Anti-Circularity Theorems for Ruby/Rails Defects.
  Zero `sorry`, zero unapproved axioms.
-/

namespace Rails.Phase1DefectSemantics

/-! ## 1. Counter Increment Semantics (Keystore upsert model) -/

def counterSpec (initial amount : Int) : Int :=
  initial + amount

def counterBuggyConstOne (initial _amount : Int) : Int :=
  initial + 1

def counterFixed (initial amount : Int) : Int :=
  initial + amount

theorem counter_fixed_satisfies_spec (initial amount : Int) :
    counterFixed initial amount = counterSpec initial amount := by
  rfl

theorem counter_buggy_violates_spec_iff (initial amount : Int) :
    counterBuggyConstOne initial amount ≠ counterSpec initial amount ↔ amount ≠ 1 := by
  unfold counterBuggyConstOne counterSpec
  omega

theorem counter_minimal_counterexample :
    counterBuggyConstOne 0 0 ≠ counterSpec 0 0 ∧
    counterFixed 0 0 = counterSpec 0 0 := by
  decide

/-! ## 2. Relational JOIN Deduplication (Multiset -> Set) -/

def joinRowsDistinct : List Nat → List Nat
  | [] => []
  | x :: xs =>
      let rest := joinRowsDistinct xs
      if x ∈ rest then rest else x :: rest

theorem join_rows_distinct_nodup (xs : List Nat) :
    (joinRowsDistinct xs).Nodup := by
  induction xs with
  | nil => simp [joinRowsDistinct]
  | cons x xs ih =>
      simp only [joinRowsDistinct]
      split
      · exact ih
      · rename_i hnot
        exact List.nodup_cons.mpr ⟨hnot, ih⟩

theorem join_rows_distinct_mem_iff (xs : List Nat) (u : Nat) :
    u ∈ joinRowsDistinct xs ↔ u ∈ xs := by
  induction xs with
  | nil => simp [joinRowsDistinct]
  | cons x xs ih =>
      simp only [joinRowsDistinct]
      split
      · rename_i hmem
        constructor
        · intro hu
          exact List.mem_cons_of_mem x (ih.mp hu)
        · intro hu
          rcases List.mem_cons.mp hu with rfl | htail
          · exact hmem
          · exact ih.mpr htail
      · simp [ih]

theorem join_without_distinct_duplicate_witness (u : Nat) :
    [u, u].length = 2 ∧ (joinRowsDistinct [u, u]).length = 1 := by
  simp [joinRowsDistinct]

/-! ## 3. Time Point vs Duration Window Anchor Semantics -/

def withinWindowAnchored (createdAt now window : Int) : Prop :=
  createdAt > now - window

def elapsedLessThanWindow (createdAt now window : Int) : Prop :=
  now - createdAt < window

theorem time_window_anchor_equiv (createdAt now window : Int) :
    withinWindowAnchored createdAt now window ↔
    elapsedLessThanWindow createdAt now window := by
  unfold withinWindowAnchored elapsedLessThanWindow
  omega

/-! ## 4. Anti-Circularity Verification Gate Soundness -/

inductive SpecSource where
  | explicitBusinessSpec
  | existingRspecMinitest
  | dbConstraint
  | implementationInferred
  | aiHypothesis
  deriving DecidableEq, Repr

inductive ApprovalStatus where
  | independentlyApproved
  | draft
  | unapproved
  deriving DecidableEq, Repr

structure SpecMeta where
  source : SpecSource
  approval : ApprovalStatus
  deriving DecidableEq, Repr

def normativeEligible (s : SpecMeta) : Bool :=
  match s.source with
  | .explicitBusinessSpec | .existingRspecMinitest | .dbConstraint => true
  | .implementationInferred | .aiHypothesis =>
      s.approval == .independentlyApproved

inductive FinalOutcome where
  | ConfirmedDefect
  | ReproducedBehavior
  | ModelCounterexample
  | SuspectedDefect
  | RefutedHypothesis
  | Unsupported
  | Unknown
  deriving DecidableEq, Repr

def classifyOutcome
    (spec : SpecMeta)
    (realRuntimeReproduced : Bool)
    (modelCounterexampleFound : Bool)
    (staticOrAiSuspected : Bool)
    (refuted : Bool)
    (unsupported : Bool)
    (executionError : Bool) : FinalOutcome :=
  if unsupported then .Unsupported
  else if executionError then .Unknown
  else if refuted then .RefutedHypothesis
  else if realRuntimeReproduced then
    if normativeEligible spec then .ConfirmedDefect else .ReproducedBehavior
  else if modelCounterexampleFound then .ModelCounterexample
  else if staticOrAiSuspected then .SuspectedDefect
  else .Unknown

theorem confirmed_defect_requires_normative_and_reproduced
    (spec : SpecMeta)
    (realRuntimeReproduced modelCounterexampleFound staticOrAiSuspected refuted unsupported executionError : Bool)
    (h : classifyOutcome spec realRuntimeReproduced modelCounterexampleFound staticOrAiSuspected refuted unsupported executionError = .ConfirmedDefect) :
    normativeEligible spec = true ∧ realRuntimeReproduced = true := by
  unfold classifyOutcome at h
  cases unsupported <;> cases executionError <;> cases refuted <;>
    cases realRuntimeReproduced <;> cases hnorm : normativeEligible spec <;>
    cases modelCounterexampleFound <;> cases staticOrAiSuspected <;>
    simp_all

theorem unapproved_ai_hypothesis_never_confirmed_defect
    (realRuntimeReproduced modelCounterexampleFound staticOrAiSuspected refuted unsupported executionError : Bool) :
    classifyOutcome ⟨.aiHypothesis, .unapproved⟩
      realRuntimeReproduced modelCounterexampleFound staticOrAiSuspected refuted unsupported executionError
      ≠ .ConfirmedDefect := by
  intro h
  have hreq := confirmed_defect_requires_normative_and_reproduced
    ⟨.aiHypothesis, .unapproved⟩
    realRuntimeReproduced modelCounterexampleFound staticOrAiSuspected refuted unsupported executionError h
  simp [normativeEligible] at hreq

theorem unapproved_impl_inferred_never_confirmed_defect
    (realRuntimeReproduced modelCounterexampleFound staticOrAiSuspected refuted unsupported executionError : Bool) :
    classifyOutcome ⟨.implementationInferred, .draft⟩
      realRuntimeReproduced modelCounterexampleFound staticOrAiSuspected refuted unsupported executionError
      ≠ .ConfirmedDefect := by
  intro h
  have hreq := confirmed_defect_requires_normative_and_reproduced
    ⟨.implementationInferred, .draft⟩
    realRuntimeReproduced modelCounterexampleFound staticOrAiSuspected refuted unsupported executionError h
  simp [normativeEligible] at hreq

end Rails.Phase1DefectSemantics
