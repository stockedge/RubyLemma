/-
  Work 4 (#198 W-RF01.3 / #211): Underspecified Semantics & Candidate Non-Equivalence.
  Zero `sorry`, zero unapproved axioms.
-/

namespace Rails.UnderspecifiedSemantics

/-! ## Domain 1 (Mandatory Neutral Example): Discounted Price (JPY) -/

/-- Candidate A: floor(price * (100 - rate) / 100) -/
def discountA (price rate : Nat) : Nat :=
  (price * (100 - rate)) / 100

/-- Candidate B: price - floor(price * rate / 100) -/
def discountB (price rate : Nat) : Nat :=
  price - (price * rate) / 100

def discountTrainingExamples (f : Nat → Nat → Nat) : Prop :=
  f 1000 10 = 900 ∧ f 2000 20 = 1600 ∧ f 5000 50 = 2500 ∧ f 1000 0 = 1000

theorem discountA_subsumes_training : discountTrainingExamples discountA := by
  unfold discountTrainingExamples; decide

theorem discountB_subsumes_training : discountTrainingExamples discountB := by
  unfold discountTrainingExamples; decide

theorem discount_candidates_differ_at_101_10 :
    discountA 101 10 = 90 ∧ discountB 101 10 = 91 ∧ discountA 101 10 ≠ discountB 101 10 := by
  decide

/-- G1 mandatory training example: both candidate A and candidate B include (100, 10) -> 90. -/
theorem discountA_includes_g1_training_example : discountA 100 10 = 90 := by
  decide

theorem discountB_includes_g1_training_example : discountB 100 10 = 90 := by
  decide

theorem discount_candidates_both_include_g1_training_example :
    discountA 100 10 = 90 ∧ discountB 100 10 = 90 := by
  decide

theorem discount_candidates_not_equivalent : discountA ≠ discountB := by
  intro h
  have h101 : discountA 101 10 = discountB 101 10 := congrFun (congrFun h 101) 10
  have hne : discountA 101 10 ≠ discountB 101 10 := by decide
  exact hne h101

/-! ## Domain 2: Stateful Counter Trace (initial = 5, deltas = [1, -1, 3] -> [6, 5, 8]) -/

def counterUnclamped (init : Int) : List Int → List Int
  | [] => []
  | d :: ds =>
      let nxt := init + d
      nxt :: counterUnclamped nxt ds

def counterClampedZero (init : Int) : List Int → List Int
  | [] => []
  | d :: ds =>
      let nxt := if init + d < 0 then 0 else init + d
      nxt :: counterClampedZero nxt ds

theorem counter_both_match_training_trace :
    counterUnclamped 5 [1, -1, 3] = [6, 5, 8] ∧
    counterClampedZero 5 [1, -1, 3] = [6, 5, 8] := by
  decide

theorem counter_candidates_differ_on_underflow :
    counterUnclamped 5 [-6] = [-1] ∧
    counterClampedZero 5 [-6] = [0] ∧
    counterUnclamped 5 [-6] ≠ counterClampedZero 5 [-6] := by
  decide

/-! ## Domain 3: Rails Duplicate-Owner Invitations (Count & Target Set) -/

def dedupIds : List Nat → List Nat
  | [] => []
  | x :: xs =>
      let r := dedupIds xs
      if x ∈ r then r else x :: r

def inviteWithDedup (ownerIds : List Nat) : Nat × List Nat :=
  let targets := dedupIds ownerIds
  (targets.length, targets)

def inviteWithoutDedup (ownerIds : List Nat) : Nat × List Nat :=
  (ownerIds.length, ownerIds)

theorem invite_both_match_distinct_owners :
    inviteWithDedup [1, 2] = (2, [1, 2]) ∧
    inviteWithoutDedup [1, 2] = (2, [1, 2]) := by
  decide

theorem invite_candidates_differ_on_duplicate_owner :
    inviteWithDedup [1, 1] = (1, [1]) ∧
    inviteWithoutDedup [1, 1] = (2, [1, 1]) ∧
    inviteWithDedup [1, 1] ≠ inviteWithoutDedup [1, 1] := by
  decide

/-! ## Candidate Generalization & Holdout Soundness (W165) -/

theorem consistent_elimination_preserves_truth
    {α β : Type} [DecidableEq β]
    (candidates : List (α → β)) (truth : α → β) (x : α) (y : β)
    (hmem : truth ∈ candidates) (hxy : truth x = y) :
    truth ∈ candidates.filter (fun c => decide (c x = y)) := by
  rw [List.mem_filter]
  exact ⟨hmem, by simp [hxy]⟩

theorem distinguishing_witness_separates
    {α β : Type} (c1 c2 truth : α → β) (w : α)
    (h : c1 w ≠ c2 w) : ¬ (c1 = truth ∧ c2 = truth) := by
  intro hboth
  exact h (by rw [hboth.1, hboth.2])

theorem disjoint_holdout_no_leakage
    {α : Type} [DecidableEq α] (trainIds evalIds : List α)
    (h : ∀ id ∈ evalIds, !trainIds.contains id) :
    ∀ id ∈ evalIds, id ∉ trainIds := by
  intro id hmem htrain
  have hfalse : trainIds.contains id = false := by
    simpa using h id hmem
  have htrue : trainIds.contains id = true := List.contains_iff_mem.mpr htrain
  rw [htrue] at hfalse
  contradiction

theorem joint_int_string_witness_separates :
    (fun p : Int × String => decide (100 ≤ p.1 ∧ p.2.startsWith "VIP-")) (100, "ABCD") ≠
    (fun p : Int × String => decide (100 ≤ p.1 ∧ 4 ≤ p.2.length)) (100, "ABCD") := by
  have hstart : "ABCD".startsWith "VIP-" = false := by
    rw [String.startsWith_string_eq_false_iff]
    decide
  have hlen : "ABCD".length = 4 := by decide
  simp [hstart, hlen]

/-! ## Sequential Candidate Elimination, Witness Narrowing & Contradictory-Gate Soundness (W168c)

  These results verify elimination monotonicity, counterexample rejection,
  sequential preservation, distinguishing-witness narrowing, and contradictory
  gate rejection over explicit candidate lists and abstract gate inputs. They do
  not establish completeness of candidate generation for arbitrary business rules.
-/

/-- Eliminate candidates that disagree with any observation in order. -/
def eliminateByObservations {α β : Type} [DecidableEq β]
    (candidates : List (α → β)) (obs : List (α × β)) : List (α → β) :=
  obs.foldl (fun cs xy => cs.filter (fun c => decide (c xy.1 = xy.2))) candidates

theorem consistent_elimination_monotone_length
    {α β : Type} [DecidableEq β]
    (candidates : List (α → β)) (x : α) (y : β) :
    (candidates.filter (fun c => decide (c x = y))).length ≤ candidates.length := by
  exact List.length_filter_le _ candidates

theorem counterexample_eliminates_wrong_candidate
    {α β : Type} [DecidableEq β]
    (candidates : List (α → β)) (c : α → β) (w : α) (y : β)
    (h : c w ≠ y) :
    c ∉ candidates.filter (fun cand => decide (cand w = y)) := by
  intro hmem
  rw [List.mem_filter] at hmem
  exact h (of_decide_eq_true hmem.2)

theorem sequential_elimination_preserves_truth
    {α β : Type} [DecidableEq β]
    (candidates : List (α → β)) (obs : List (α × β)) (truth : α → β)
    (hmem : truth ∈ candidates)
    (hobs : ∀ xy ∈ obs, truth xy.1 = xy.2) :
    truth ∈ eliminateByObservations candidates obs := by
  unfold eliminateByObservations
  induction obs generalizing candidates with
  | nil => exact hmem
  | cons xy rest ih =>
      have hxy : truth xy.1 = xy.2 := hobs xy (by simp)
      have hrest : ∀ z ∈ rest, truth z.1 = z.2 := by
        intro z hz
        exact hobs z (by simp [hz])
      have hmem' : truth ∈ candidates.filter (fun c => decide (c xy.1 = xy.2)) :=
        consistent_elimination_preserves_truth candidates truth xy.1 xy.2 hmem hxy
      exact ih (candidates.filter (fun c => decide (c xy.1 = xy.2))) hmem' hrest

theorem narrowing_by_distinguishing_witness_eliminates_one
    {α β : Type} [DecidableEq β]
    (candidates : List (α → β)) (c1 c2 : α → β) (w : α) (y : β)
    (_h1 : c1 ∈ candidates) (_h2 : c2 ∈ candidates)
    (hne : c1 w ≠ c2 w) :
    ¬ (c1 ∈ candidates.filter (fun c => decide (c w = y)) ∧
       c2 ∈ candidates.filter (fun c => decide (c w = y))) := by
  intro hboth
  have hc1 : c1 w = y := of_decide_eq_true (List.mem_filter.mp hboth.1).2
  have hc2 : c2 w = y := of_decide_eq_true (List.mem_filter.mp hboth.2).2
  exact hne (hc1.trans hc2.symm)

/-! ## SpecAnswerabilityGate Zero-Hallucination Soundness (W165) -/

inductive GateProofStatus
  | proved
  | unknown
  | failed
  deriving Repr, BEq, DecidableEq

structure GateInput where
  fresh : Bool
  contradictory : Bool
  proofStatus : GateProofStatus
  normativeQuery : Bool
  approved : Bool
  ambiguous : Bool
  supported : Bool
  deriving Repr, BEq, DecidableEq

inductive GateDecision
  | answerableFromSpec
  | evidenceStale
  | contradictory
  | proofSearchUnknown
  | underspecified
  | unsupported
  deriving Repr, BEq, DecidableEq

def evalAnswerabilityGate (g : GateInput) : GateDecision :=
  if !g.supported then
    .unsupported
  else if !g.fresh then
    .evidenceStale
  else if g.contradictory then
    .contradictory
  else if g.proofStatus != .proved then
    .proofSearchUnknown
  else if g.ambiguous then
    .underspecified
  else if g.normativeQuery && !g.approved then
    .underspecified
  else
    .answerableFromSpec

theorem gateProofStatus_proved_bne_proved :
    (GateProofStatus.proved != GateProofStatus.proved) = false := by decide

theorem gateProofStatus_unknown_bne_proved :
    (GateProofStatus.unknown != GateProofStatus.proved) = true := by decide

theorem gateProofStatus_failed_bne_proved :
    (GateProofStatus.failed != GateProofStatus.proved) = true := by decide

theorem gate_answerable_implies_all_invariants (g : GateInput)
    (h : evalAnswerabilityGate g = .answerableFromSpec) :
    g.supported = true ∧ g.fresh = true ∧ g.contradictory = false ∧
    g.proofStatus = GateProofStatus.proved ∧ g.ambiguous = false ∧
    (g.normativeQuery = false ∨ g.approved = true) := by
  cases g with
  | mk fresh contradictory proofStatus normativeQuery approved ambiguous supported =>
    cases fresh <;> cases contradictory <;> cases proofStatus <;>
      cases normativeQuery <;> cases approved <;> cases ambiguous <;> cases supported <;>
      simp [evalAnswerabilityGate, gateProofStatus_proved_bne_proved,
        gateProofStatus_unknown_bne_proved, gateProofStatus_failed_bne_proved] at h ⊢

theorem gate_stale_never_answerable (g : GateInput) (hfresh : g.fresh = false) :
    evalAnswerabilityGate g ≠ .answerableFromSpec := by
  intro hanswer
  have h := (gate_answerable_implies_all_invariants g hanswer).2.1
  rw [hfresh] at h
  contradiction

theorem gate_unapproved_normative_never_answerable (g : GateInput)
    (hnorm : g.normativeQuery = true) (happroved : g.approved = false) :
    evalAnswerabilityGate g ≠ .answerableFromSpec := by
  intro hanswer
  have h := (gate_answerable_implies_all_invariants g hanswer).2.2.2.2.2
  cases h with
  | inl hnotNorm => rw [hnorm] at hnotNorm; contradiction
  | inr hap => rw [happroved] at hap; contradiction

theorem gate_unknown_proof_never_answerable (g : GateInput)
    (hproof : g.proofStatus ≠ GateProofStatus.proved) :
    evalAnswerabilityGate g ≠ .answerableFromSpec := by
  intro hanswer
  exact hproof (gate_answerable_implies_all_invariants g hanswer).2.2.2.1

theorem gate_ambiguous_never_answerable (g : GateInput) (hamb : g.ambiguous = true) :
    evalAnswerabilityGate g ≠ .answerableFromSpec := by
  intro hanswer
  have h := (gate_answerable_implies_all_invariants g hanswer).2.2.2.2.1
  rw [hamb] at h
  contradiction

theorem gate_unsupported_never_answerable (g : GateInput) (hsup : g.supported = false) :
    evalAnswerabilityGate g ≠ .answerableFromSpec := by
  intro hanswer
  have h := (gate_answerable_implies_all_invariants g hanswer).1
  rw [hsup] at h
  contradiction

theorem gate_contradictory_never_answerable (g : GateInput) (hcontra : g.contradictory = true) :
    evalAnswerabilityGate g ≠ .answerableFromSpec := by
  intro hanswer
  have h := (gate_answerable_implies_all_invariants g hanswer).2.2.1
  rw [hcontra] at h
  contradiction

#print axioms consistent_elimination_preserves_truth
#print axioms distinguishing_witness_separates
#print axioms disjoint_holdout_no_leakage
#print axioms joint_int_string_witness_separates
#print axioms gate_answerable_implies_all_invariants
#print axioms gate_stale_never_answerable
#print axioms gate_unapproved_normative_never_answerable
#print axioms gate_unknown_proof_never_answerable
#print axioms gate_ambiguous_never_answerable
#print axioms gate_unsupported_never_answerable
#print axioms consistent_elimination_monotone_length
#print axioms counterexample_eliminates_wrong_candidate
#print axioms sequential_elimination_preserves_truth
#print axioms narrowing_by_distinguishing_witness_eliminates_one
#print axioms gate_contradictory_never_answerable

end Rails.UnderspecifiedSemantics
