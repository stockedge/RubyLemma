import Rails.PolicyCertificate
import Rails.PolicyComposition
import Rails.ExternalVerification
import Rails.SharedMisconception

set_option linter.unusedSimpArgs false

/-!
# GAP.178: soundness-gap negative classes and non-trivial checker qualification

This module is the kernel-checked reference model for the issue #178 checks in
`lib/rails_formal/gap_178_verifier.rb` and `test/gap_178_test.rb`.

It serves two purposes:

1. The seven negative classes required by GAP.178.2 (same-name/different
   proposition, unsatisfiable premise, both sides `none`, unchecked external
   proof, upstream dependency swap with identical output, empty domain/evidence,
   and `unknown`/timeout/unverified) are concrete claims that fail
   `checkClaim`; therefore they cannot produce the upper-level guarantee
   `GuaranteeWitness`.
2. A reference checker that accepts the concrete positive claim and only
   accepts claims satisfying all soundness premises qualifies, while an
   always-rejecting/trivial checker cannot qualify because it rejects the
   positive control.

The model is deliberately small and pure.  It does not claim that Ruby,
Z3, the Lean parser, or the real filesystem implementation is formally
verified; those remain the explicit TCB recorded by the evidence file.
-/

namespace Rails.SoundnessGap178

/-- The seven GAP.178.2 negative classes. -/
inductive NegativeClass where
  | sameNameDifferentProposition
  | unsatisfiablePremise
  | bothSidesNone
  | uncheckedExternalProof
  | upstreamDependencySwap
  | emptyDomainOrEvidence
  | unknownTimeoutUnverified
  deriving DecidableEq, Repr, Inhabited

def NegativeClass.tag : NegativeClass → String
  | .sameNameDifferentProposition => "same_name_different_proposition"
  | .unsatisfiablePremise => "unsatisfiable_premise"
  | .bothSidesNone => "both_sides_none"
  | .uncheckedExternalProof => "unchecked_external_proof"
  | .upstreamDependencySwap => "upstream_dependency_swap"
  | .emptyDomainOrEvidence => "empty_domain_or_evidence"
  | .unknownTimeoutUnverified => "unknown_timeout_unverified"

/-- Complete enumeration used by the kernel theorem `all_negative_classes_rejected`. -/
def NegativeClass.all : List NegativeClass :=
  [ .sameNameDifferentProposition
  , .unsatisfiablePremise
  , .bothSidesNone
  , .uncheckedExternalProof
  , .upstreamDependencySwap
  , .emptyDomainOrEvidence
  , .unknownTimeoutUnverified ]

def negativeClassTags : List String :=
  NegativeClass.all.map NegativeClass.tag

/-- Premise identifiers shared with `rails_formal/gap_178/rejection_mapping.json`. -/
def soundnessPremises : List String :=
  [ "proposition_name_matches"
  , "proposition_digest_matches"
  , "premise_satisfiable"
  , "normal_bool_observation_witness"
  , "observation_map_complete"
  , "external_certificate_present_and_checked"
  , "assumptions_closed"
  , "derivation_rule_binding_matches"
  , "kernel_proof_basis"
  , "dependency_digest_matches"
  , "equivalence_claim_justified"
  , "nonempty_domain_and_evidence"
  , "verification_status_verified"
  ]

inductive VerificationStatus where
  | verified
  | unknown
  | timeout
  | unverified
  deriving DecidableEq, Repr, Inhabited

/-- A small claim record carrying every premise required before an upper-level
guarantee may be reported.  There is no self-declared success field. -/
structure Claim where
  claimId : String
  propositionName : String
  expectedPropositionName : String
  propositionDigest : String
  expectedPropositionDigest : String
  premiseSatisfiable : Bool
  leftObservation : Option Bool
  rightObservation : Option Bool
  observationMapComplete : Bool
  certificatePresent : Bool
  certificateChecked : Bool
  certificatePropositionDigest : String
  certificateExpectedDigest : String
  dependencyDigest : String
  expectedDependencyDigest : String
  assumptionsClosed : Bool
  derivationRuleMatches : Bool
  kernelProofBasis : Bool
  equivalenceClaimJustified : Bool
  domainSize : Nat
  evidenceCount : Nat
  status : VerificationStatus
  deriving DecidableEq, Repr, Inhabited

/-- A normal Bool observation requires a witness `some b` on both sides; the
vacuous `none = none` equality is rejected. -/
def normalObservationWitness (left right : Option Bool) : Bool :=
  match left, right with
  | some l, some r => l == r
  | _, _ => false

/-- Every premise checked by `checkClaim`. -/
@[reducible] def ClaimConditions (c : Claim) : Prop :=
  c.propositionName = c.expectedPropositionName ∧
  c.propositionDigest = c.expectedPropositionDigest ∧
  c.premiseSatisfiable = true ∧
  normalObservationWitness c.leftObservation c.rightObservation = true ∧
  c.observationMapComplete = true ∧
  c.certificatePresent = true ∧
  c.certificateChecked = true ∧
  c.certificatePropositionDigest = c.certificateExpectedDigest ∧
  c.dependencyDigest = c.expectedDependencyDigest ∧
  c.assumptionsClosed = true ∧
  c.derivationRuleMatches = true ∧
  c.kernelProofBasis = true ∧
  c.equivalenceClaimJustified = true ∧
  0 < c.domainSize ∧
  0 < c.evidenceCount ∧
  c.status = .verified

/-- The soundness statement of the reference checker: accepted claims carry the
upper-level guarantee witness. -/
def GuaranteeWitness (c : Claim) : Prop :=
  c.propositionName = c.expectedPropositionName ∧
  c.propositionDigest = c.expectedPropositionDigest ∧
  c.premiseSatisfiable = true ∧
  (∃ b : Bool, c.leftObservation = some b ∧ c.rightObservation = some b) ∧
  c.observationMapComplete = true ∧
  c.certificatePresent = true ∧
  c.certificateChecked = true ∧
  c.certificatePropositionDigest = c.certificateExpectedDigest ∧
  c.dependencyDigest = c.expectedDependencyDigest ∧
  c.assumptionsClosed = true ∧
  c.derivationRuleMatches = true ∧
  c.kernelProofBasis = true ∧
  c.equivalenceClaimJustified = true ∧
  0 < c.domainSize ∧
  0 < c.evidenceCount ∧
  c.status = .verified

/-- The reference checker.  Acceptance is computed from the bound claim, not
from any self-declared status flag. -/
def checkClaim (c : Claim) : Bool :=
  decide (ClaimConditions c)

theorem normalObservationWitness_sound {left right : Option Bool}
    (h : normalObservationWitness left right = true) :
    ∃ b : Bool, left = some b ∧ right = some b := by
  cases left with
  | none => simp [normalObservationWitness] at h
  | some l =>
    cases right with
    | none => simp [normalObservationWitness] at h
    | some r =>
      simp only [normalObservationWitness, beq_iff_eq] at h
      exact ⟨l, rfl, by rw [← h]⟩

/-- Soundness of the reference checker: every accepted claim acquires the full
guarantee witness, including a real `some b` observation witness. -/
theorem checkClaim_sound (c : Claim) (h : checkClaim c = true) :
    GuaranteeWitness c := by
  have hc : ClaimConditions c := by simpa [checkClaim, decide_eq_true_eq] using h
  rcases hc with
    ⟨hname, hprop, hprem, hobs, hobsMap, hcertPresent, hcertChecked,
     hcertProp, hdep, hassum, hderiv, hkernel, hequiv, hdom, hev, hstatus⟩
  exact
    ⟨hname, hprop, hprem, normalObservationWitness_sound hobs, hobsMap,
     hcertPresent, hcertChecked, hcertProp, hdep, hassum, hderiv, hkernel,
     hequiv, hdom, hev, hstatus⟩

/-- Concrete positive control accepted by the reference checker. -/
def positiveClaim : Claim :=
  { claimId := "POS-178-REFERENCE"
    propositionName := "gap178_neutral_proposition"
    expectedPropositionName := "gap178_neutral_proposition"
    propositionDigest := "gap178-prop-ok"
    expectedPropositionDigest := "gap178-prop-ok"
    premiseSatisfiable := true
    leftObservation := some true
    rightObservation := some true
    observationMapComplete := true
    certificatePresent := true
    certificateChecked := true
    certificatePropositionDigest := "gap178-prop-ok"
    certificateExpectedDigest := "gap178-prop-ok"
    dependencyDigest := "gap178-dep-ok"
    expectedDependencyDigest := "gap178-dep-ok"
    assumptionsClosed := true
    derivationRuleMatches := true
    kernelProofBasis := true
    equivalenceClaimJustified := true
    domainSize := 1
    evidenceCount := 1
    status := .verified }

/-- One negative claim per required GAP.178.2 class. -/
def negativeClaim : NegativeClass → Claim
  | .sameNameDifferentProposition =>
    { positiveClaim with
        claimId := "NEG178-SAME-NAME-DIFF-PROP",
        propositionDigest := "gap178-prop-different" }
  | .unsatisfiablePremise =>
    { positiveClaim with
        claimId := "NEG178-UNSATISFIABLE-PREMISE",
        premiseSatisfiable := false }
  | .bothSidesNone =>
    { positiveClaim with
        claimId := "NEG178-BOTH-SIDES-NONE",
        leftObservation := none,
        rightObservation := none }
  | .uncheckedExternalProof =>
    { positiveClaim with
        claimId := "NEG178-UNCHECKED-EXTERNAL",
        certificatePresent := false,
        certificateChecked := false }
  | .upstreamDependencySwap =>
    { positiveClaim with
        claimId := "NEG178-DEPENDENCY-SWAP",
        dependencyDigest := "gap178-dep-swapped" }
  | .emptyDomainOrEvidence =>
    { positiveClaim with
        claimId := "NEG178-EMPTY-DOMAIN",
        domainSize := 0 }
  | .unknownTimeoutUnverified =>
    { positiveClaim with
        claimId := "NEG178-UNKNOWN-TIMEOUT",
        status := .unknown }

theorem positive_reference_accepted : checkClaim positiveClaim = true := by
  decide

theorem same_name_different_proposition_rejected :
    checkClaim (negativeClaim .sameNameDifferentProposition) = false := by
  decide

theorem unsatisfiable_premise_rejected :
    checkClaim (negativeClaim .unsatisfiablePremise) = false := by
  decide

theorem both_sides_none_rejected :
    checkClaim (negativeClaim .bothSidesNone) = false := by
  decide

theorem unchecked_external_proof_rejected :
    checkClaim (negativeClaim .uncheckedExternalProof) = false := by
  decide

theorem upstream_dependency_swap_rejected :
    checkClaim (negativeClaim .upstreamDependencySwap) = false := by
  decide

theorem empty_domain_or_evidence_rejected :
    checkClaim (negativeClaim .emptyDomainOrEvidence) = false := by
  decide

theorem unknown_timeout_unverified_rejected :
    checkClaim (negativeClaim .unknownTimeoutUnverified) = false := by
  decide

theorem empty_evidence_set_rejected :
    checkClaim { positiveClaim with evidenceCount := 0 } = false := by
  decide

theorem timeout_status_rejected :
    checkClaim { positiveClaim with status := .timeout } = false := by
  decide

theorem unverified_status_rejected :
    checkClaim { positiveClaim with status := .unverified } = false := by
  decide

theorem all_negative_classes_rejected :
    NegativeClass.all.all (fun cls => checkClaim (negativeClaim cls) = false) = true := by
  decide

theorem seven_negative_class_tags_present :
    negativeClassTags.length = 7 := by
  decide

theorem both_none_observation_is_not_a_witness :
    normalObservationWitness none none = false := by
  decide

/-- Extra negative controls for issue-specific rejection conditions mapped by
GAP.178.1: self-promoted assumptions, dropped observations, rule mismatch,
finite-evidence-only proof bases, and unjustified equivalence promotion. -/
def extraRejectedClaims : List Claim :=
  [ { positiveClaim with claimId := "NEG178-SELF-PROMOTED-ASSUMPTION",
                         assumptionsClosed := false }
  , { positiveClaim with claimId := "NEG178-OBSERVATION-DROPPED",
                         observationMapComplete := false }
  , { positiveClaim with claimId := "NEG178-RULE-MISMATCH",
                         derivationRuleMatches := false }
  , { positiveClaim with claimId := "NEG178-FINITE-EVIDENCE-ONLY",
                         kernelProofBasis := false }
  , { positiveClaim with claimId := "NEG178-REVERSE-AS-EQUIV",
                         equivalenceClaimJustified := false } ]

theorem extra_rejected_claims_rejected :
    extraRejectedClaims.all (fun c => checkClaim c = false) = true := by
  decide

/-! ## Reuse of the independent existing soundness facts -/

/-- Missing external certificate is never accepted by the existing external
verification model. -/
theorem existing_missing_certificate_rejected
    (expectedProposition expectedArtifact expectedProof : String) :
    Rails.ExternalVerification.verifyCertificate
      expectedProposition expectedArtifact expectedProof none = false :=
  Rails.ExternalVerification.missing_certificate_rejected
    expectedProposition expectedArtifact expectedProof

/-- An upstream metadata swap invalidates dependent evidence even with an
identical downstream output. -/
theorem existing_upstream_swap_rejected_with_same_output
    (recorded current : Rails.ExternalVerification.UpstreamMetadata)
    (output : String) (hchange : current ≠ recorded) :
    Rails.ExternalVerification.evidenceReusable recorded current output output = false :=
  Rails.ExternalVerification.upstream_change_invalidates_with_same_output
    recorded current output hchange

/-- A contradictory premise makes the implication obligation vacuous, which is
explicitly not a satisfiable premise guarantee. -/
theorem existing_unsatisfiable_premise_is_vacuous (goal : Bool) :
    Rails.SharedMisconception.implicationObligation false goal = true ∧
      Rails.SharedMisconception.preconditionSatisfiable false = false :=
  Rails.SharedMisconception.contradictory_precondition_vacuous goal

/-! ## Trivial / always-rejecting checker disqualification -/

/-- A qualifying checker must be sound on accepted claims and accept the
concrete positive control. -/
def SoundAndCompleteChecker (f : Claim → Bool) : Prop :=
  (∀ c, f c = true → GuaranteeWitness c) ∧ f positiveClaim = true

theorem reference_checker_qualifies : SoundAndCompleteChecker checkClaim :=
  ⟨checkClaim_sound, positive_reference_accepted⟩

/-- An always-rejecting (trivial) checker cannot qualify because it rejects the
positive control.  This is the kernel statement corresponding to the Ruby
negative test for a trivial checker. -/
theorem always_rejecting_checker_disqualified (f : Claim → Bool)
    (halways : ∀ c, f c = false) : ¬ SoundAndCompleteChecker f := by
  intro hqualifies
  have hpositive : f positiveClaim = true := hqualifies.2
  have hfalse : f positiveClaim = false := halways positiveClaim
  rw [hfalse] at hpositive
  cases hpositive

/-- A concrete always-rejecting checker for the model. -/
def alwaysRejectingChecker : Claim → Bool := fun _ => false

theorem concrete_always_rejecting_checker_disqualified :
    ¬ SoundAndCompleteChecker alwaysRejectingChecker :=
  always_rejecting_checker_disqualified alwaysRejectingChecker (fun _ => rfl)

/-! ## Universal Lean ↔ Ruby AST Equivalence (`E18.178.1`)

We model the target Ruby claim predicate as an independent Ruby expression AST
(`RubyClaimExpr`) with its own operational evaluator (`evalRubyClaimExpr`) over
Ruby runtime values (`RubyVal`: string, bool, int, nil) and a claim environment
(`RubyClaimEnv := String → RubyVal`).

`rubyClaimCheckAst` is the exact AST emitted into
`lib/rails_formal/generated/gap_178_claim_checker.rb` by
`emitRubyClaimCheckerFile` and invoked by
`RailsFormal::Gap178Verifier.check_guarantee_claim`.

We prove universally for ALL `c : Claim` (over unbounded strings, booleans,
`Option Bool`, `Nat`, and `VerificationStatus`):
- `ruby_claim_checker_equiv_all_inputs`:
    `evalRubyClaimExpr (encodeClaimToRubyEnv c) rubyClaimCheckAst = some (.bool (checkClaim c))`
- `ruby_claim_checker_iff_guarantee`:
    `evalRubyClaimExpr (encodeClaimToRubyEnv c) rubyClaimCheckAst = some (.bool true) ↔ GuaranteeWitness c`
- `ruby_claim_checker_sound_all_inputs` and `ruby_claim_checker_complete_all_inputs`
- `ruby_claim_checker_qualifies`

Explicit TCB boundary: universal all-input equivalence is proved at the Ruby
AST + operational semantics level (`RubyClaimExpr` / `evalRubyClaimExpr`).
The Lean→Ruby pretty-printer (`emitRubyClaimExpr`), Ripper readback parser, and
CRuby/MRI runtime remain the explicit TCB, independently checked by byte/AST
readback and differential tests.
-/

inductive RubyVal where
  | str (s : String)
  | bool (b : Bool)
  | int (n : Int)
  | nilVal
  deriving DecidableEq, Repr, Inhabited

abbrev RubyClaimEnv := String → RubyVal

def encodeOptBool : Option Bool → RubyVal
  | some b => .bool b
  | none => .nilVal

def encodeStatus : VerificationStatus → RubyVal
  | .verified => .str "verified"
  | .unknown => .str "unknown"
  | .timeout => .str "timeout"
  | .unverified => .str "unverified"

def encodeClaimToRubyEnv (c : Claim) : RubyClaimEnv
  | "claim_id" => .str c.claimId
  | "proposition_name" => .str c.propositionName
  | "expected_proposition_name" => .str c.expectedPropositionName
  | "proposition_digest" => .str c.propositionDigest
  | "expected_proposition_digest" => .str c.expectedPropositionDigest
  | "premise_satisfiable" => .bool c.premiseSatisfiable
  | "left_observation" => encodeOptBool c.leftObservation
  | "right_observation" => encodeOptBool c.rightObservation
  | "observation_map_complete" => .bool c.observationMapComplete
  | "certificate_present" => .bool c.certificatePresent
  | "certificate_checked" => .bool c.certificateChecked
  | "certificate_proposition_digest" => .str c.certificatePropositionDigest
  | "certificate_expected_digest" => .str c.certificateExpectedDigest
  | "dependency_digest" => .str c.dependencyDigest
  | "expected_dependency_digest" => .str c.expectedDependencyDigest
  | "assumptions_closed" => .bool c.assumptionsClosed
  | "derivation_rule_matches" => .bool c.derivationRuleMatches
  | "kernel_proof_basis" => .bool c.kernelProofBasis
  | "equivalence_claim_justified" => .bool c.equivalenceClaimJustified
  | "domain_size" => .int (Int.ofNat c.domainSize)
  | "evidence_count" => .int (Int.ofNat c.evidenceCount)
  | "status" => encodeStatus c.status
  | _ => .nilVal

/-- Independent Ruby expression AST for the claim acceptance predicate. -/
inductive RubyClaimExpr where
  | field (key : String)
  | litBool (b : Bool)
  | litStr (s : String)
  | eq (lhs rhs : RubyClaimExpr)
  | isBool (e : RubyClaimExpr)
  | isPositiveInt (e : RubyClaimExpr)
  | andShort (lhs rhs : RubyClaimExpr)
  deriving DecidableEq, Repr, Inhabited

/-- Independent Ruby operational evaluator for `RubyClaimExpr`, including
short-circuit `&&` semantics and Ruby value equality (`==`). -/
def evalRubyClaimExpr (env : RubyClaimEnv) : RubyClaimExpr → Option RubyVal
  | .field key => some (env key)
  | .litBool b => some (.bool b)
  | .litStr s => some (.str s)
  | .eq lhs rhs =>
    match evalRubyClaimExpr env lhs, evalRubyClaimExpr env rhs with
    | some lv, some rv => some (.bool (lv == rv))
    | _, _ => none
  | .isBool e =>
    match evalRubyClaimExpr env e with
    | some (.bool _) => some (.bool true)
    | some _ => some (.bool false)
    | none => none
  | .isPositiveInt e =>
    match evalRubyClaimExpr env e with
    | some (.int n) => some (.bool (decide (0 < n)))
    | some _ => some (.bool false)
    | none => none
  | .andShort lhs rhs =>
    match evalRubyClaimExpr env lhs with
    | some (.bool false) => some (.bool false)
    | some (.bool true) => evalRubyClaimExpr env rhs
    | _ => none

/-- Fold a non-empty list of boolean Ruby expressions with short-circuit `&&`. -/
def andAllRuby : List RubyClaimExpr → RubyClaimExpr
  | [] => .litBool true
  | [e] => e
  | e :: es => .andShort e (andAllRuby es)

/-- The 16 Ruby AST conjuncts emitted into
`lib/rails_formal/generated/gap_178_claim_checker.rb`. -/
def rubyClaimCheckConjuncts : List RubyClaimExpr :=
  [ .eq (.field "proposition_name") (.field "expected_proposition_name")
  , .eq (.field "proposition_digest") (.field "expected_proposition_digest")
  , .eq (.field "premise_satisfiable") (.litBool true)
  , .andShort (.isBool (.field "left_observation"))
      (.eq (.field "left_observation") (.field "right_observation"))
  , .eq (.field "observation_map_complete") (.litBool true)
  , .eq (.field "certificate_present") (.litBool true)
  , .eq (.field "certificate_checked") (.litBool true)
  , .eq (.field "certificate_proposition_digest") (.field "certificate_expected_digest")
  , .eq (.field "dependency_digest") (.field "expected_dependency_digest")
  , .eq (.field "assumptions_closed") (.litBool true)
  , .eq (.field "derivation_rule_matches") (.litBool true)
  , .eq (.field "kernel_proof_basis") (.litBool true)
  , .eq (.field "equivalence_claim_justified") (.litBool true)
  , .isPositiveInt (.field "domain_size")
  , .isPositiveInt (.field "evidence_count")
  , .eq (.field "status") (.litStr "verified")
  ]

/-- The full Ruby claim-checker AST. -/
def rubyClaimCheckAst : RubyClaimExpr :=
  andAllRuby rubyClaimCheckConjuncts

/-- Helper: short-circuit `&&` on two boolean-producing expressions equals `&&`. -/
theorem evalRubyClaimExpr_andShort_bool (env : RubyClaimEnv) (lhs rhs : RubyClaimExpr)
    (b1 b2 : Bool)
    (h1 : evalRubyClaimExpr env lhs = some (.bool b1))
    (h2 : evalRubyClaimExpr env rhs = some (.bool b2)) :
    evalRubyClaimExpr env (.andShort lhs rhs) = some (.bool (b1 && b2)) := by
  cases b1 <;> simp [evalRubyClaimExpr, h1, h2]

theorem evalRubyClaimExpr_normalObs (c : Claim) :
    evalRubyClaimExpr (encodeClaimToRubyEnv c)
      (.andShort (.isBool (.field "left_observation"))
        (.eq (.field "left_observation") (.field "right_observation"))) =
      some (.bool (normalObservationWitness c.leftObservation c.rightObservation)) := by
  cases hL : c.leftObservation with
  | none =>
    simp [evalRubyClaimExpr, encodeClaimToRubyEnv, encodeOptBool, normalObservationWitness, hL]
  | some l =>
    cases hR : c.rightObservation with
    | none =>
      simp [evalRubyClaimExpr, encodeClaimToRubyEnv, encodeOptBool, normalObservationWitness, hL, hR]
    | some r =>
      cases l <;> cases r <;>
        simp [evalRubyClaimExpr, encodeClaimToRubyEnv, encodeOptBool, normalObservationWitness, hL, hR]

theorem encodeStatus_eq_verified (s : VerificationStatus) :
    (encodeStatus s == .str "verified") = (s == .verified) := by
  cases s <;> rfl

theorem decide_pos_ofNat (n : Nat) :
    decide (0 < Int.ofNat n) = decide (0 < n) := by
  cases n with
  | zero => decide
  | succ k =>
    have h1 : (0 : Int) < Int.ofNat (k + 1) := Int.ofNat_lt.mpr (Nat.succ_pos k)
    have h2 : 0 < k + 1 := Nat.succ_pos k
    simp [h1, h2]

theorem rubyVal_str_beq (a b : String) :
    ((RubyVal.str a) == (RubyVal.str b)) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp [beq_iff_eq]

theorem rubyVal_bool_beq_true (b : Bool) :
    ((RubyVal.bool b) == (RubyVal.bool true)) = b := by
  cases b <;> rfl

/-- Right-associated boolean expression for `checkClaim c`, matching `andAllRuby`. -/
def checkClaimBoolExpr (c : Claim) : Bool :=
  (c.propositionName == c.expectedPropositionName) &&
  ((c.propositionDigest == c.expectedPropositionDigest) &&
  (c.premiseSatisfiable &&
  (normalObservationWitness c.leftObservation c.rightObservation &&
  (c.observationMapComplete &&
  (c.certificatePresent &&
  (c.certificateChecked &&
  ((c.certificatePropositionDigest == c.certificateExpectedDigest) &&
  ((c.dependencyDigest == c.expectedDependencyDigest) &&
  (c.assumptionsClosed &&
  (c.derivationRuleMatches &&
  (c.kernelProofBasis &&
  (c.equivalenceClaimJustified &&
  (decide (0 < c.domainSize) &&
  (decide (0 < c.evidenceCount) &&
  (c.status == .verified)))))))))))))))

theorem checkClaim_eq_checkClaimBoolExpr (c : Claim) :
    checkClaim c = checkClaimBoolExpr c := by
  unfold checkClaim checkClaimBoolExpr ClaimConditions
  apply Bool.eq_iff_iff.mpr
  simp [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]

/-- Universal all-input equivalence theorem (`∀ c : Claim`):
evaluating the Ruby AST `rubyClaimCheckAst` under the independent Ruby
operational semantics produces `some (.bool (checkClaim c))` for EVERY `c : Claim`. -/
theorem ruby_claim_checker_equiv_all_inputs (c : Claim) :
    evalRubyClaimExpr (encodeClaimToRubyEnv c) rubyClaimCheckAst =
      some (.bool (checkClaim c)) := by
  rw [checkClaim_eq_checkClaimBoolExpr]
  unfold rubyClaimCheckAst rubyClaimCheckConjuncts andAllRuby checkClaimBoolExpr
  have hobs := evalRubyClaimExpr_normalObs c
  have hst := encodeStatus_eq_verified c.status
  have hdom := decide_pos_ofNat c.domainSize
  have hev := decide_pos_ofNat c.evidenceCount
  repeat (
    first
    | apply evalRubyClaimExpr_andShort_bool
    | exact hobs
    | (simp only [andAllRuby, evalRubyClaimExpr, encodeClaimToRubyEnv, rubyVal_str_beq,
                  rubyVal_bool_beq_true, hst, hdom, hev])
  )

/-- Universal soundness of the Ruby AST claim checker over all `c : Claim`. -/
theorem ruby_claim_checker_sound_all_inputs (c : Claim)
    (h : evalRubyClaimExpr (encodeClaimToRubyEnv c) rubyClaimCheckAst = some (.bool true)) :
    GuaranteeWitness c := by
  rw [ruby_claim_checker_equiv_all_inputs] at h
  have hcheck : checkClaim c = true := by
    injection h with h1
    injection h1
  exact checkClaim_sound c hcheck

/-- Universal completeness of the Ruby AST claim checker over all `c : Claim`. -/
theorem ruby_claim_checker_complete_all_inputs (c : Claim)
    (hw : GuaranteeWitness c) :
    evalRubyClaimExpr (encodeClaimToRubyEnv c) rubyClaimCheckAst = some (.bool true) := by
  rw [ruby_claim_checker_equiv_all_inputs]
  rcases hw with
    ⟨hname, hprop, hprem, ⟨b, hL, hR⟩, hobsMap, hcertPresent, hcertChecked,
     hcertProp, hdep, hassum, hderiv, hkernel, hequiv, hdom, hev, hstatus⟩
  have hobs : normalObservationWitness c.leftObservation c.rightObservation = true := by
    simp [normalObservationWitness, hL, hR]
  have hc : ClaimConditions c :=
    ⟨hname, hprop, hprem, hobs, hobsMap, hcertPresent, hcertChecked,
     hcertProp, hdep, hassum, hderiv, hkernel, hequiv, hdom, hev, hstatus⟩
  have hcheck : checkClaim c = true := by
    simpa [checkClaim, decide_eq_true_eq] using hc
  rw [hcheck]

/-- Universal biconditional equivalence (`∀ c : Claim`):
the Ruby AST checker accepts `c` if and only if `GuaranteeWitness c` holds. -/
theorem ruby_claim_checker_iff_guarantee (c : Claim) :
    evalRubyClaimExpr (encodeClaimToRubyEnv c) rubyClaimCheckAst = some (.bool true) ↔
      GuaranteeWitness c :=
  ⟨ruby_claim_checker_sound_all_inputs c, ruby_claim_checker_complete_all_inputs c⟩

/-- Boolean wrapper for the Ruby AST claim checker, proved to qualify under
`SoundAndCompleteChecker` (non-trivial + sound). -/
def rubyClaimCheckerBool (c : Claim) : Bool :=
  match evalRubyClaimExpr (encodeClaimToRubyEnv c) rubyClaimCheckAst with
  | some (.bool b) => b
  | _ => false

theorem rubyClaimCheckerBool_eq_checkClaim (c : Claim) :
    rubyClaimCheckerBool c = checkClaim c := by
  simp [rubyClaimCheckerBool, ruby_claim_checker_equiv_all_inputs]

theorem ruby_claim_checker_qualifies : SoundAndCompleteChecker rubyClaimCheckerBool := by
  constructor
  · intro c h
    rw [rubyClaimCheckerBool_eq_checkClaim] at h
    exact checkClaim_sound c h
  · rw [rubyClaimCheckerBool_eq_checkClaim]
    exact positive_reference_accepted

/-- Emit a Ruby source expression from `RubyClaimExpr`. -/
def emitRubyClaimExpr : RubyClaimExpr → String
  | .field key => s!"claim[\"{key}\"]"
  | .litBool true => "true"
  | .litBool false => "false"
  | .litStr s => s!"\"{s}\""
  | .eq lhs rhs => s!"({emitRubyClaimExpr lhs} == {emitRubyClaimExpr rhs})"
  | .isBool e => s!"[true, false].include?({emitRubyClaimExpr e})"
  | .isPositiveInt e => s!"({emitRubyClaimExpr e}.is_a?(Integer) && ({emitRubyClaimExpr e} > 0))"
  | .andShort lhs rhs => s!"({emitRubyClaimExpr lhs} && {emitRubyClaimExpr rhs})"

/-- Emit the complete verified Ruby predicate module
`lib/rails_formal/generated/gap_178_claim_checker.rb`. -/
def emitRubyClaimCheckerFile : String :=
  String.intercalate "\n"
    [ "# frozen_string_literal: true"
    , ""
    , "# AUTO-GENERATED FROM Rails/SoundnessGap178.lean (emitRubyClaimCheckerFile)."
    , "# Do not hand-edit. Universal AST equivalence proved in Lean 4:"
    , "#   Rails.SoundnessGap178.ruby_claim_checker_equiv_all_inputs"
    , "#   Rails.SoundnessGap178.ruby_claim_checker_iff_guarantee"
    , "module RailsFormal"
    , "  module Gap178ClaimChecker"
    , "    module_function"
    , ""
    , "    def accepted?(claim)"
    , s!"      {emitRubyClaimExpr rubyClaimCheckAst}"
    , "    end"
    , "  end"
    , "end"
    ]

end Rails.SoundnessGap178
