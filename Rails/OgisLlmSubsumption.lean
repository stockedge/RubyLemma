import Std

/-!
W236: Zenn P1 + P2 - Provider-Abstracted LLM Candidate & General-Property
Proposer, Lean 4 Subsumption / Distinguishing-Input / General-Property Loop,
Interactive/Scripted OGIS Disambiguation, and Automatic RSpec Regression
Writeback.

This module formalizes and machine-checks the core Zenn-article DiscountPricing
OGIS workflow in pure Lean 4:

* Concrete candidate functions:
  - `discountA (price rate : Nat) : Nat := (price * (100 - rate)) / 100`
  - `discountB (price rate : Nat) : Nat := price - (price * rate) / 100`
  - `discountHallucinated (price rate : Nat) : Nat := price - rate`
* Concrete RSpec example predicate `DiscountExamples` and universal formal
  specification `DiscountSpecA`.
* Lean kernel candidate filtering (`filterCandidates`) that retains strictly
  the LLM-proposed candidates consistent with all extracted RSpec examples,
  rejecting hallucinated/unsound candidates with concrete counterexamples.
* Distinguishing-input separation at `(101, 10)` (`90 != 91`), proving that
  examples alone cannot disambiguate `discountA` vs `discountB`.
* General property proofs for `discountA`: upper bound (`<= price`), identity at
  `rate = 0`, zero at `rate = 100`, monotonicity in `price`, and refutation of
  the false LLM property `discountA price rate < price` (at `rate = 0`).
* Explicit human-signed disambiguation writeback (`(101, 10) -> 90`) that
  eliminates `discountB` and enforces `normativeApproved = false` unless an
  explicit non-empty human signature is provided on a uniquely surviving spec.
* Fail-closed boundary: unparsed free-text LLM output, unproved LLM claims,
  opaque external specs, empty candidate lists, or zero surviving candidates
  all yield `VerifyStatus.unknown`, `failClosed = true`, and
  `normativeApproved = false`.

All syntax in this file is pure ASCII.
-/

namespace OgisLlmSubsumption

/-! ## Verification verdicts and core DiscountPricing definitions -/

inductive VerifyStatus where
  | checked
  | refuted
  | unknown
  deriving Repr, DecidableEq

/-- Candidate A: truncate after multiplying by `(100 - rate)`. -/
def discountA (price rate : Nat) : Nat :=
  (price * (100 - rate)) / 100

/-- Candidate B: truncate discount amount first, then subtract from `price`. -/
def discountB (price rate : Nat) : Nat :=
  price - (price * rate) / 100

/-- Unsound hallucinated LLM candidate: subtracts `rate` directly from `price`. -/
def discountHallucinated (price rate : Nat) : Nat :=
  price - rate

/-- Concrete example-based RSpec observations from the Zenn DiscountPricing workflow. -/
def DiscountExamples (f : Nat -> Nat -> Nat) : Prop :=
  f 1000 10 = 900 /\
  f 2000 20 = 1600 /\
  f 5000 50 = 2500 /\
  f 1000 0 = 1000

/-- Universally quantified specification for Candidate A (`rate <= 100`). -/
def DiscountSpecA (f : Nat -> Nat -> Nat) : Prop :=
  forall price rate : Nat, rate <= 100 -> f price rate = discountA price rate

/-- Universally quantified specification for Candidate B (`rate <= 100`). -/
def DiscountSpecB (f : Nat -> Nat -> Nat) : Prop :=
  forall price rate : Nat, rate <= 100 -> f price rate = discountB price rate

/-! ## OGIS candidate representation, example filtering, and general properties -/

structure Example2 where
  price : Nat
  rate : Nat
  expected : Nat
  deriving Repr, DecidableEq

/-- Initial 4 example-based RSpec tests for DiscountPricing. -/
def initialDiscountExamples : List Example2 :=
  [ { price := 1000, rate := 10, expected := 900 },
    { price := 2000, rate := 20, expected := 1600 },
    { price := 5000, rate := 50, expected := 2500 },
    { price := 1000, rate := 0, expected := 1000 } ]

/-- Regression example written back when the human chooses Candidate A (`90`). -/
def regressionExampleA : Example2 :=
  { price := 101, rate := 10, expected := 90 }

/-- Regression example written back when the human chooses Candidate B (`91`). -/
def regressionExampleB : Example2 :=
  { price := 101, rate := 10, expected := 91 }

/-- Symbolic candidate formulas that an LLM proposer can emit. -/
inductive CandidateFormula where
  | mulRemainingDiv100
  | subDiscountDiv100
  | subRateHallucinated
  | flatZero
  | identityPrice
  deriving Repr, DecidableEq

/-- Executable semantics for symbolic 2-arg numeric candidate formulas. -/
def evalFormula (formula : CandidateFormula) (price rate : Nat) : Nat :=
  match formula with
  | CandidateFormula.mulRemainingDiv100 => discountA price rate
  | CandidateFormula.subDiscountDiv100 => discountB price rate
  | CandidateFormula.subRateHallucinated => discountHallucinated price rate
  | CandidateFormula.flatZero => 0
  | CandidateFormula.identityPrice => price

/-- Candidate proposed by the LLM proposer for Lean kernel filtering. -/
structure OgisCandidate where
  id : String
  formula : CandidateFormula
  llmProposed : Bool
  deriving Repr, DecidableEq

def candA : OgisCandidate :=
  { id := "discount_a_mul_remaining_div_100",
    formula := CandidateFormula.mulRemainingDiv100,
    llmProposed := true }

def candB : OgisCandidate :=
  { id := "discount_b_sub_discount_div_100",
    formula := CandidateFormula.subDiscountDiv100,
    llmProposed := true }

def candHallucinated : OgisCandidate :=
  { id := "discount_hallucinated_price_minus_rate",
    formula := CandidateFormula.subRateHallucinated,
    llmProposed := true }

/-- Standard Zenn LLM proposal list: 2 sound candidates + 1 hallucinated candidate. -/
def zennProposedCandidates : List OgisCandidate :=
  [candA, candB, candHallucinated]

def fitsExample (c : OgisCandidate) (ex : Example2) : Bool :=
  evalFormula c.formula ex.price ex.rate == ex.expected

def fitsAllExamples (c : OgisCandidate) (examples : List Example2) : Bool :=
  examples.all (fitsExample c)

/-- Lean kernel filter: retains strictly those candidates satisfying every example. -/
def filterCandidates (candidates : List OgisCandidate) (examples : List Example2) :
    List OgisCandidate :=
  candidates.filter (fun c => fitsAllExamples c examples)

/-- Distinguishing-input check between two surviving candidates. -/
def distinguishes (c1 c2 : OgisCandidate) (price rate : Nat) : Bool :=
  evalFormula c1.formula price rate != evalFormula c2.formula price rate

/-- General properties proposed by the LLM for `discountA`. -/
inductive GeneralPropertyKind where
  | lePrice
  | zeroRate
  | fullRate
  | monotonePrice
  | strictLtPrice
  deriving Repr, DecidableEq

/-- Mathematical proposition corresponding to each general property kind. -/
def propertyHoldsForDiscountA (p : GeneralPropertyKind) : Prop :=
  match p with
  | GeneralPropertyKind.lePrice =>
      forall price rate : Nat, rate <= 100 -> discountA price rate <= price
  | GeneralPropertyKind.zeroRate =>
      forall price : Nat, discountA price 0 = price
  | GeneralPropertyKind.fullRate =>
      forall price : Nat, discountA price 100 = 0
  | GeneralPropertyKind.monotonePrice =>
      forall p1 p2 rate : Nat, rate <= 100 -> p1 <= p2 ->
        discountA p1 rate <= discountA p2 rate
  | GeneralPropertyKind.strictLtPrice =>
      forall price rate : Nat, rate <= 100 -> discountA price rate < price

/-! ## Human disambiguation signature and fail-closed approval model -/

structure HumanSignature where
  reviewerId : String
  chosenPrice : Nat
  chosenRate : Nat
  chosenExpected : Nat
  signed : Bool
  deriving Repr, DecidableEq

/-- A human signature is valid only when explicitly signed with a non-empty reviewer ID. -/
def validHumanSignature (sig : Option HumanSignature) : Bool :=
  match sig with
  | none => false
  | some s => s.signed && !(s.reviewerId.isEmpty)

structure ApprovalDecision where
  status : VerifyStatus
  survivingCandidates : List OgisCandidate
  examplesAfterWriteback : List Example2
  humanSigned : Bool
  normativeApproved : Bool
  failClosed : Bool
  deriving Repr, DecidableEq

/-- Evaluate OGIS candidate filtering, optional human disambiguation writeback,
and normative approval gating. Normative approval is NEVER granted without an
explicit valid human signature and a single surviving candidate. -/
def evaluateOgisSession
    (proposed : List OgisCandidate)
    (examples : List Example2)
    (sig : Option HumanSignature) : ApprovalDecision :=
  let initialSurvivors := filterCandidates proposed examples
  match initialSurvivors with
  | [] =>
      { status := VerifyStatus.unknown,
        survivingCandidates := [],
        examplesAfterWriteback := examples,
        humanSigned := false,
        normativeApproved := false,
        failClosed := true }
  | [only] =>
      let signed := validHumanSignature sig
      { status := VerifyStatus.checked,
        survivingCandidates := [only],
        examplesAfterWriteback := examples,
        humanSigned := signed,
        normativeApproved := signed,
        failClosed := false }
  | _ :: _ :: _ =>
      match sig with
      | none =>
          { status := VerifyStatus.refuted,
            survivingCandidates := initialSurvivors,
            examplesAfterWriteback := examples,
            humanSigned := false,
            normativeApproved := false,
            failClosed := false }
      | some s =>
          if !s.signed || s.reviewerId.isEmpty then
            { status := VerifyStatus.refuted,
              survivingCandidates := initialSurvivors,
              examplesAfterWriteback := examples,
              humanSigned := false,
              normativeApproved := false,
              failClosed := false }
          else
            let writebackEx : Example2 :=
              { price := s.chosenPrice,
                rate := s.chosenRate,
                expected := s.chosenExpected }
            let augmented := examples ++ [writebackEx]
            let finalSurvivors := filterCandidates proposed augmented
            match finalSurvivors with
            | [winner] =>
                { status := VerifyStatus.checked,
                  survivingCandidates := [winner],
                  examplesAfterWriteback := augmented,
                  humanSigned := true,
                  normativeApproved := true,
                  failClosed := false }
            | [] =>
                { status := VerifyStatus.unknown,
                  survivingCandidates := [],
                  examplesAfterWriteback := augmented,
                  humanSigned := true,
                  normativeApproved := false,
                  failClosed := true }
            | _ :: _ :: _ =>
                { status := VerifyStatus.refuted,
                  survivingCandidates := finalSurvivors,
                  examplesAfterWriteback := augmented,
                  humanSigned := true,
                  normativeApproved := false,
                  failClosed := false }

/-- Classification of raw LLM proposal payloads at the fail-closed boundary. -/
inductive LlmProposalInput where
  | validCandidates (cands : List OgisCandidate)
  | unparsedFreeText (raw : String)
  | unprovedLlmClaim (claim : String)
  | opaqueExternalSpec (detail : String)
  deriving Repr, DecidableEq

structure ProposalGateVerdict where
  status : VerifyStatus
  failClosed : Bool
  normativeApproved : Bool
  deriving Repr, DecidableEq

def evaluateProposalInput
    (input : LlmProposalInput)
    (examples : List Example2)
    (sig : Option HumanSignature) : ProposalGateVerdict :=
  match input with
  | LlmProposalInput.validCandidates cands =>
      match cands with
      | [] =>
          { status := VerifyStatus.unknown,
            failClosed := true,
            normativeApproved := false }
      | _ :: _ =>
          let dec := evaluateOgisSession cands examples sig
          { status := dec.status,
            failClosed := dec.failClosed,
            normativeApproved := dec.normativeApproved }
  | LlmProposalInput.unparsedFreeText _ =>
      { status := VerifyStatus.unknown,
        failClosed := true,
        normativeApproved := false }
  | LlmProposalInput.unprovedLlmClaim _ =>
      { status := VerifyStatus.unknown,
        failClosed := true,
        normativeApproved := false }
  | LlmProposalInput.opaqueExternalSpec _ =>
      { status := VerifyStatus.unknown,
        failClosed := true,
        normativeApproved := false }

/-! ## Private helper lemmas -/

private theorem discountA_le_price_aux (price rate : Nat) (_hr : rate <= 100) :
    discountA price rate <= price := by
  unfold discountA
  have h1 : 100 - rate <= 100 := Nat.sub_le 100 rate
  have h2 : price * (100 - rate) <= price * 100 := Nat.mul_le_mul_left price h1
  have h3 : (price * (100 - rate)) / 100 <= (price * 100) / 100 :=
    Nat.div_le_div_right h2
  have h4 : (price * 100) / 100 = price := Nat.mul_div_cancel price (by decide : 0 < 100)
  rw [h4] at h3
  exact h3

private theorem discountA_zero_rate_aux (price : Nat) :
    discountA price 0 = price := by
  unfold discountA
  have hsub : 100 - 0 = 100 := rfl
  rw [hsub]
  exact Nat.mul_div_cancel price (by decide : 0 < 100)

private theorem discountA_full_rate_aux (price : Nat) :
    discountA price 100 = 0 := by
  unfold discountA
  simp

private theorem discountA_monotone_price_aux (p1 p2 rate : Nat) (_hr : rate <= 100)
    (hp : p1 <= p2) :
    discountA p1 rate <= discountA p2 rate := by
  unfold discountA
  have hmul : p1 * (100 - rate) <= p2 * (100 - rate) :=
    Nat.mul_le_mul_right (100 - rate) hp
  exact Nat.div_le_div_right hmul

private theorem discountA_not_strict_lt_aux :
    Not (propertyHoldsForDiscountA GeneralPropertyKind.strictLtPrice) := by
  intro hall
  have h0 : discountA 1000 0 < 1000 := hall 1000 0 (by decide)
  rw [discountA_zero_rate_aux 1000] at h0
  exact Nat.lt_irrefl 1000 h0

private theorem fitsExample_eq_true_iff (c : OgisCandidate) (ex : Example2) :
    fitsExample c ex = true <-> evalFormula c.formula ex.price ex.rate = ex.expected := by
  unfold fitsExample
  exact beq_iff_eq

private theorem fitsAllExamples_eq_true_iff (c : OgisCandidate) (examples : List Example2) :
    fitsAllExamples c examples = true <->
      forall ex : Example2, List.Mem ex examples ->
        evalFormula c.formula ex.price ex.rate = ex.expected := by
  unfold fitsAllExamples
  constructor
  case mp =>
    intro hall ex hmem
    have hf : fitsExample c ex = true := List.all_eq_true.mp hall ex hmem
    exact (fitsExample_eq_true_iff c ex).mp hf
  case mpr =>
    intro hall
    apply List.all_eq_true.mpr
    intro ex hmem
    exact (fitsExample_eq_true_iff c ex).mpr (hall ex hmem)

private theorem filterCandidates_mem_iff
    (cands : List OgisCandidate) (examples : List Example2) (c : OgisCandidate) :
    List.Mem c (filterCandidates cands examples) <->
      (List.Mem c cands /\
        forall ex : Example2, List.Mem ex examples ->
          evalFormula c.formula ex.price ex.rate = ex.expected) := by
  have hmf : List.Mem c (filterCandidates cands examples) <->
      (List.Mem c cands /\ fitsAllExamples c examples = true) :=
    List.mem_filter
  constructor
  case mp =>
    intro h
    have hpair := hmf.mp h
    exact And.intro hpair.1 ((fitsAllExamples_eq_true_iff c examples).mp hpair.2)
  case mpr =>
    intro h
    exact hmf.mpr (And.intro h.1 ((fitsAllExamples_eq_true_iff c examples).mpr h.2))

/-! ## Six required kernel theorems -/

/-- Theorem 1: Universal formal specification `DiscountSpecA` subsumes all
concrete RSpec examples (`DiscountExamples`), and `discountA` satisfies all
general properties (`lePrice`, `zeroRate`, `fullRate`, `monotonePrice`) while
refuting the overly strong LLM property `strictLtPrice` (`rate = 0`). -/
theorem spec_subsumes_examples_and_general_properties :
    (forall f : Nat -> Nat -> Nat, DiscountSpecA f -> DiscountExamples f) /\
    DiscountExamples discountA /\
    propertyHoldsForDiscountA GeneralPropertyKind.lePrice /\
    propertyHoldsForDiscountA GeneralPropertyKind.zeroRate /\
    propertyHoldsForDiscountA GeneralPropertyKind.fullRate /\
    propertyHoldsForDiscountA GeneralPropertyKind.monotonePrice /\
    Not (propertyHoldsForDiscountA GeneralPropertyKind.strictLtPrice) := by
  have hSub : forall f : Nat -> Nat -> Nat, DiscountSpecA f -> DiscountExamples f := by
    intro f hspec
    have h1 : f 1000 10 = 900 := by rw [hspec 1000 10 (by decide)]; rfl
    have h2 : f 2000 20 = 1600 := by rw [hspec 2000 20 (by decide)]; rfl
    have h3 : f 5000 50 = 2500 := by rw [hspec 5000 50 (by decide)]; rfl
    have h4 : f 1000 0 = 1000 := by rw [hspec 1000 0 (by decide)]; rfl
    exact And.intro h1 (And.intro h2 (And.intro h3 h4))
  have hExA : DiscountExamples discountA :=
    hSub discountA (fun _ _ _ => rfl)
  exact And.intro hSub
    (And.intro hExA
      (And.intro discountA_le_price_aux
        (And.intro discountA_zero_rate_aux
          (And.intro discountA_full_rate_aux
            (And.intro discountA_monotone_price_aux
              discountA_not_strict_lt_aux)))))

/-- Theorem 2: Both `discountA` and `discountB` satisfy all initial RSpec
examples and survive `filterCandidates`, yet are concretely separated at
`(101, 10)` (`90 != 91`), proving they are not universally equivalent. -/
theorem candidates_distinguished_at_101_10 :
    DiscountExamples discountA /\
    DiscountExamples discountB /\
    filterCandidates zennProposedCandidates initialDiscountExamples = [candA, candB] /\
    discountA 101 10 = 90 /\
    discountB 101 10 = 91 /\
    Not (discountA 101 10 = discountB 101 10) /\
    distinguishes candA candB 101 10 = true /\
    Not (forall price rate : Nat, rate <= 100 -> discountA price rate = discountB price rate) := by
  have hExA : DiscountExamples discountA := by
    exact And.intro rfl (And.intro rfl (And.intro rfl rfl))
  have hExB : DiscountExamples discountB := by
    exact And.intro rfl (And.intro rfl (And.intro rfl rfl))
  have hFilt : filterCandidates zennProposedCandidates initialDiscountExamples = [candA, candB] := by
    decide
  have hA : discountA 101 10 = 90 := rfl
  have hB : discountB 101 10 = 91 := rfl
  have hNe : Not (discountA 101 10 = discountB 101 10) := by
    rw [hA, hB]
    decide
  have hDist : distinguishes candA candB 101 10 = true := by
    decide
  have hNotEq : Not (forall price rate : Nat, rate <= 100 ->
      discountA price rate = discountB price rate) := by
    intro hall
    exact hNe (hall 101 10 (by decide))
  exact And.intro hExA
    (And.intro hExB
      (And.intro hFilt
        (And.intro hA
          (And.intro hB
            (And.intro hNe
              (And.intro hDist hNotEq))))))

/-- Theorem 3: The hallucinated LLM candidate `discountHallucinated` (`price - rate`)
fails concrete example `(1000, 10)` (`990 != 900`), is rejected by
`filterCandidates`, and `filterCandidates` is sound and complete for arbitrary
candidate and example lists. -/
theorem hallucinated_llm_candidate_rejected_by_examples :
    discountHallucinated 1000 10 = 990 /\
    Not (discountHallucinated 1000 10 = 900) /\
    Not (DiscountExamples discountHallucinated) /\
    fitsAllExamples candHallucinated initialDiscountExamples = false /\
    Not (List.Mem candHallucinated (filterCandidates zennProposedCandidates initialDiscountExamples)) /\
    (forall (cands : List OgisCandidate) (examples : List Example2) (c : OgisCandidate),
      List.Mem c (filterCandidates cands examples) <->
        (List.Mem c cands /\
          forall ex : Example2, List.Mem ex examples ->
            evalFormula c.formula ex.price ex.rate = ex.expected)) := by
  have hVal : discountHallucinated 1000 10 = 990 := rfl
  have hNe : Not (discountHallucinated 1000 10 = 900) := by
    rw [hVal]
    decide
  have hNotEx : Not (DiscountExamples discountHallucinated) := by
    intro hex
    exact hNe hex.1
  have hFitsFalse : fitsAllExamples candHallucinated initialDiscountExamples = false := by
    decide
  have hNotMem : Not (List.Mem candHallucinated
      (filterCandidates zennProposedCandidates initialDiscountExamples)) := by
    intro hmem
    have hall := ((filterCandidates_mem_iff zennProposedCandidates initialDiscountExamples candHallucinated).mp hmem).2
    have h1000 := hall { price := 1000, rate := 10, expected := 900 } (List.Mem.head _)
    exact hNe h1000
  exact And.intro hVal
    (And.intro hNe
      (And.intro hNotEx
        (And.intro hFitsFalse
          (And.intro hNotMem filterCandidates_mem_iff))))

/-- Theorem 4: Recording the human-signed disambiguation regression example
`(101, 10) -> 90` eliminates rival `candB` and leaves `[candA]` uniquely;
symmetrically choosing `91` eliminates `candA`; and appending any regression
example monotonically shrinks (never expands) the surviving candidate set. -/
theorem human_disambiguation_writeback_eliminates_rival :
    let sigA : HumanSignature :=
      { reviewerId := "reviewer-01",
        chosenPrice := 101,
        chosenRate := 10,
        chosenExpected := 90,
        signed := true }
    let sigB : HumanSignature :=
      { reviewerId := "reviewer-01",
        chosenPrice := 101,
        chosenRate := 10,
        chosenExpected := 91,
        signed := true }
    filterCandidates zennProposedCandidates (initialDiscountExamples ++ [regressionExampleA]) = [candA] /\
    Not (List.Mem candB (filterCandidates zennProposedCandidates (initialDiscountExamples ++ [regressionExampleA]))) /\
    evaluateOgisSession zennProposedCandidates initialDiscountExamples (some sigA) =
      { status := VerifyStatus.checked,
        survivingCandidates := [candA],
        examplesAfterWriteback := initialDiscountExamples ++ [regressionExampleA],
        humanSigned := true,
        normativeApproved := true,
        failClosed := false } /\
    filterCandidates zennProposedCandidates (initialDiscountExamples ++ [regressionExampleB]) = [candB] /\
    evaluateOgisSession zennProposedCandidates initialDiscountExamples (some sigB) =
      { status := VerifyStatus.checked,
        survivingCandidates := [candB],
        examplesAfterWriteback := initialDiscountExamples ++ [regressionExampleB],
        humanSigned := true,
        normativeApproved := true,
        failClosed := false } /\
    (forall (cands : List OgisCandidate) (examples : List Example2) (newEx : Example2) (c : OgisCandidate),
      List.Mem c (filterCandidates cands (examples ++ [newEx])) ->
        List.Mem c (filterCandidates cands examples)) := by
  dsimp only
  have hFiltA : filterCandidates zennProposedCandidates (initialDiscountExamples ++ [regressionExampleA]) = [candA] := by
    decide
  have hNoB : Not (List.Mem candB
      (filterCandidates zennProposedCandidates (initialDiscountExamples ++ [regressionExampleA]))) := by
    rw [hFiltA]
    intro hmem
    have heq : candB = candA := List.mem_singleton.mp hmem
    exact absurd heq (by decide)
  have hEvalA : evaluateOgisSession zennProposedCandidates initialDiscountExamples
      (some { reviewerId := "reviewer-01", chosenPrice := 101, chosenRate := 10, chosenExpected := 90, signed := true }) =
      { status := VerifyStatus.checked,
        survivingCandidates := [candA],
        examplesAfterWriteback := initialDiscountExamples ++ [regressionExampleA],
        humanSigned := true,
        normativeApproved := true,
        failClosed := false } := by
    decide
  have hFiltB : filterCandidates zennProposedCandidates (initialDiscountExamples ++ [regressionExampleB]) = [candB] := by
    decide
  have hEvalB : evaluateOgisSession zennProposedCandidates initialDiscountExamples
      (some { reviewerId := "reviewer-01", chosenPrice := 101, chosenRate := 10, chosenExpected := 91, signed := true }) =
      { status := VerifyStatus.checked,
        survivingCandidates := [candB],
        examplesAfterWriteback := initialDiscountExamples ++ [regressionExampleB],
        humanSigned := true,
        normativeApproved := true,
        failClosed := false } := by
    decide
  have hMono : forall (cands : List OgisCandidate) (examples : List Example2)
      (newEx : Example2) (c : OgisCandidate),
      List.Mem c (filterCandidates cands (examples ++ [newEx])) ->
        List.Mem c (filterCandidates cands examples) := by
    intro cands examples newEx c hmem
    have hpair := (filterCandidates_mem_iff cands (examples ++ [newEx]) c).mp hmem
    apply (filterCandidates_mem_iff cands examples c).mpr
    refine And.intro hpair.1 ?_
    intro ex hex
    exact hpair.2 ex (List.mem_append_left [newEx] hex)
  exact And.intro hFiltA
    (And.intro hNoB
      (And.intro hEvalA
        (And.intro hFiltB
          (And.intro hEvalB hMono))))

/-- Theorem 5: Normative approval (`normativeApproved = true`) requires BOTH an
explicit valid human signature (`validHumanSignature sig = true`) AND a unique
surviving candidate; without a human signature, `normativeApproved` is ALWAYS
`false`, and ambiguous survivors (`[candA, candB]`) without human choice yield
`VerifyStatus.refuted`. -/
theorem approved_spec_requires_explicit_human_signature :
    (forall (proposed : List OgisCandidate) (examples : List Example2) (sig : Option HumanSignature),
      (evaluateOgisSession proposed examples sig).normativeApproved = true ->
        validHumanSignature sig = true /\
        (evaluateOgisSession proposed examples sig).humanSigned = true /\
        (evaluateOgisSession proposed examples sig).survivingCandidates.length = 1) /\
    (forall (proposed : List OgisCandidate) (examples : List Example2),
      (evaluateOgisSession proposed examples none).normativeApproved = false) /\
    (forall (proposed : List OgisCandidate) (examples : List Example2) (s : HumanSignature),
      (s.signed = false \/ s.reviewerId.isEmpty = true) ->
        (evaluateOgisSession proposed examples (some s)).normativeApproved = false) /\
    (evaluateOgisSession zennProposedCandidates initialDiscountExamples none).status = VerifyStatus.refuted /\
    (evaluateOgisSession zennProposedCandidates initialDiscountExamples none).normativeApproved = false := by
  have hReq : forall (proposed : List OgisCandidate) (examples : List Example2)
      (sig : Option HumanSignature),
      (evaluateOgisSession proposed examples sig).normativeApproved = true ->
        validHumanSignature sig = true /\
        (evaluateOgisSession proposed examples sig).humanSigned = true /\
        (evaluateOgisSession proposed examples sig).survivingCandidates.length = 1 := by
    intro proposed examples sig happ
    cases hinit : filterCandidates proposed examples with
    | nil =>
        simp [evaluateOgisSession, hinit] at happ
    | cons c1 rest =>
        cases rest with
        | nil =>
            simp only [evaluateOgisSession, hinit] at happ |-
            exact And.intro happ (And.intro happ rfl)
        | cons c2 more =>
            cases sig with
            | none =>
                simp [evaluateOgisSession, hinit] at happ
            | some s =>
                cases hbad : (!s.signed || s.reviewerId.isEmpty) with
                | true =>
                    simp [evaluateOgisSession, hinit, hbad] at happ
                | false =>
                    cases hfin : filterCandidates proposed
                        (examples ++ [{ price := s.chosenPrice, rate := s.chosenRate, expected := s.chosenExpected }]) with
                    | nil =>
                        simp [evaluateOgisSession, hinit, hbad, hfin] at happ
                    | cons w wtail =>
                        cases wtail with
                        | nil =>
                            simp only [evaluateOgisSession, hinit, hbad, hfin] at happ |-
                            have hs : s.signed = true := by
                              cases hss : s.signed <;> simp [hss] at hbad
                              rfl
                            have he : s.reviewerId.isEmpty = false := by
                              cases hee : s.reviewerId.isEmpty <;> simp [hee] at hbad
                              rfl
                            have hval : validHumanSignature (some s) = true := by
                              simp [validHumanSignature, hs, he]
                            exact And.intro hval (And.intro rfl rfl)
                        | cons w2 wmore =>
                            simp [evaluateOgisSession, hinit, hbad, hfin] at happ
  have hNone : forall (proposed : List OgisCandidate) (examples : List Example2),
      (evaluateOgisSession proposed examples none).normativeApproved = false := by
    intro proposed examples
    cases hres : (evaluateOgisSession proposed examples none).normativeApproved with
    | false => rfl
    | true =>
        have hbad := (hReq proposed examples none hres).1
        simp [validHumanSignature] at hbad
  have hUnsigned : forall (proposed : List OgisCandidate) (examples : List Example2)
      (s : HumanSignature),
      (s.signed = false \/ s.reviewerId.isEmpty = true) ->
        (evaluateOgisSession proposed examples (some s)).normativeApproved = false := by
    intro proposed examples s hbad
    cases hres : (evaluateOgisSession proposed examples (some s)).normativeApproved with
    | false => rfl
    | true =>
        have hval := (hReq proposed examples (some s) hres).1
        cases hbad with
        | inl hns => simp [validHumanSignature, hns] at hval
        | inr hemp => simp [validHumanSignature, hemp] at hval
  have hAmbStatus :
      (evaluateOgisSession zennProposedCandidates initialDiscountExamples none).status =
        VerifyStatus.refuted := by
    decide
  have hAmbUnapp :
      (evaluateOgisSession zennProposedCandidates initialDiscountExamples none).normativeApproved =
        false := by
    decide
  exact And.intro hReq
    (And.intro hNone
      (And.intro hUnsigned
        (And.intro hAmbStatus hAmbUnapp)))

/-- Theorem 6: Unparsed LLM free text, unproved LLM claims, opaque external
specs, empty candidate proposals, or candidate sets where zero candidates
satisfy the examples ALL fail closed (`VerifyStatus.unknown`, `failClosed = true`,
`normativeApproved = false`). -/
theorem unproved_llm_proposal_or_empty_candidates_fails_closed :
    (forall (examples : List Example2) (sig : Option HumanSignature),
      evaluateProposalInput (LlmProposalInput.validCandidates []) examples sig =
        { status := VerifyStatus.unknown, failClosed := true, normativeApproved := false }) /\
    (forall (raw : String) (examples : List Example2) (sig : Option HumanSignature),
      evaluateProposalInput (LlmProposalInput.unparsedFreeText raw) examples sig =
        { status := VerifyStatus.unknown, failClosed := true, normativeApproved := false }) /\
    (forall (claim : String) (examples : List Example2) (sig : Option HumanSignature),
      evaluateProposalInput (LlmProposalInput.unprovedLlmClaim claim) examples sig =
        { status := VerifyStatus.unknown, failClosed := true, normativeApproved := false }) /\
    (forall (detail : String) (examples : List Example2) (sig : Option HumanSignature),
      evaluateProposalInput (LlmProposalInput.opaqueExternalSpec detail) examples sig =
        { status := VerifyStatus.unknown, failClosed := true, normativeApproved := false }) /\
    (forall (cands : List OgisCandidate) (examples : List Example2) (sig : Option HumanSignature),
      filterCandidates cands examples = [] ->
        evaluateOgisSession cands examples sig =
          { status := VerifyStatus.unknown,
            survivingCandidates := [],
            examplesAfterWriteback := examples,
            humanSigned := false,
            normativeApproved := false,
            failClosed := true }) := by
  have h1 : forall (examples : List Example2) (sig : Option HumanSignature),
      evaluateProposalInput (LlmProposalInput.validCandidates []) examples sig =
        { status := VerifyStatus.unknown, failClosed := true, normativeApproved := false } :=
    fun _ _ => rfl
  have h2 : forall (raw : String) (examples : List Example2) (sig : Option HumanSignature),
      evaluateProposalInput (LlmProposalInput.unparsedFreeText raw) examples sig =
        { status := VerifyStatus.unknown, failClosed := true, normativeApproved := false } :=
    fun _ _ _ => rfl
  have h3 : forall (claim : String) (examples : List Example2) (sig : Option HumanSignature),
      evaluateProposalInput (LlmProposalInput.unprovedLlmClaim claim) examples sig =
        { status := VerifyStatus.unknown, failClosed := true, normativeApproved := false } :=
    fun _ _ _ => rfl
  have h4 : forall (detail : String) (examples : List Example2) (sig : Option HumanSignature),
      evaluateProposalInput (LlmProposalInput.opaqueExternalSpec detail) examples sig =
        { status := VerifyStatus.unknown, failClosed := true, normativeApproved := false } :=
    fun _ _ _ => rfl
  have h5 : forall (cands : List OgisCandidate) (examples : List Example2) (sig : Option HumanSignature),
      filterCandidates cands examples = [] ->
        evaluateOgisSession cands examples sig =
          { status := VerifyStatus.unknown,
            survivingCandidates := [],
            examplesAfterWriteback := examples,
            humanSigned := false,
            normativeApproved := false,
            failClosed := true } := by
    intro cands examples sig hnil
    unfold evaluateOgisSession
    rw [hnil]
  exact And.intro h1 (And.intro h2 (And.intro h3 (And.intro h4 h5)))

end OgisLlmSubsumption
