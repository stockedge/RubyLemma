import Std

/-!
W238: Approved Spec to Ruby Property-Based Test (PBT) Generator and PR Stale
Auto-Reverification.

This module formalizes and proves core properties of:

* Approved universal specifications (`ApprovedSpec`) carrying source, schema,
  and specification digest manifests (`DigestManifest`), deterministic purity
  classifications (`SpecPurity`), distinguishing inputs, and boundary inputs.
* Deterministic PBT case generation (`generatePbtCases`) guaranteeing that
  every boundary input and every distinguishing input is always included in
  the generated PBT suite along with deterministic seeded trials.
* Counterexample shrinking (`shrinkPair`) terminating strictly on the natural
  number measure `price + rate`, preserving property failure, never increasing
  measure, and reaching a local minimum with no smaller failing neighbor.
* Freshness and `stale` detection (`checkFreshness`) proving `fresh` if and
  only if all three digests (`sourceDigest`, `schemaDigest`, `specDigest`)
  match, and proving any single digest mutation deterministically transitions
  freshness to `stale` and records the exact mutated artifact digest key.
* PR boundary diff detection (`prBoundaryDiff`) comparing `base` vs `head`
  policy specifications (approval threshold limits and discount formulas) and
  producing an exact shift witness (`100000` for `100000 -> 99999`) proved to
  be the unique boundary input separating `base` and `head`.
* Stale auto-reverification (`runStaleReverification`) catching a mutated
  implementation violation and shrinking the witness to a local minimum.
* Fail-closed `unknown` boundary for unapproved draft specifications, missing
  digest manifests, or non-deterministic / IO-bound properties, with
  `normativeApproved = false` unconditionally preserved.

All syntax in this file is pure ASCII.
-/

namespace SpecToPbtAndStaleSync

/-! ## Core status and specification types -/

inductive VerifyStatus where
  | checked
  | refuted
  | unknown
  deriving Repr, DecidableEq

inductive FreshnessStatus where
  | fresh
  | stale
  | unknown
  deriving Repr, DecidableEq

inductive PropertyKind where
  | boundedOutput
  | zeroRateIdentity
  | fullRateZero
  | monotonicity
  | approvalLimitThreshold
  deriving Repr, DecidableEq

inductive SpecPurity where
  | deterministicPure
  | ioDependent
  | unseededRandom
  deriving Repr, DecidableEq

structure PbtInput where
  price : Nat
  rate : Nat
  deriving Repr, DecidableEq

structure DigestManifest where
  sourceDigest : String
  schemaDigest : String
  specDigest : String
  deriving Repr, DecidableEq

structure ApprovedSpec where
  approved : Bool
  purity : SpecPurity
  manifest : Option DigestManifest
  properties : List PropertyKind
  distinguishingInputs : List PbtInput
  boundaryInputs : List PbtInput
  deriving Repr, DecidableEq

/-! ## List helper lemmas (pure ASCII, self-contained) -/

theorem mem_append_left {a : Type} :
    forall (xs ys : List a) (x : a), List.Mem x xs -> List.Mem x (xs ++ ys)
  | [], _, _, h => by cases h
  | _ :: xs, ys, _, List.Mem.head _ => List.Mem.head (xs ++ ys)
  | y :: xs, ys, x, List.Mem.tail _ h => List.Mem.tail y (mem_append_left xs ys x h)

theorem mem_append_right {a : Type} :
    forall (xs ys : List a) (x : a), List.Mem x ys -> List.Mem x (xs ++ ys)
  | [], _, _, h => h
  | y :: xs, ys, x, h => List.Mem.tail y (mem_append_right xs ys x h)

theorem list_find?_some_pred {a : Type} (p : a -> Bool) :
    forall (xs : List a) (x : a), xs.find? p = some x -> List.Mem x xs /\ p x = true
  | [], _, h => by cases h
  | y :: ys, x, h => by
      simp only [List.find?] at h
      cases hp : p y
      case false =>
        rw [hp] at h
        have ih := list_find?_some_pred p ys x h
        exact And.intro (List.Mem.tail y ih.1) ih.2
      case true =>
        rw [hp] at h
        cases h
        exact And.intro (List.Mem.head ys) hp

theorem list_find?_exists_of_mem {a : Type} (p : a -> Bool) :
    forall (xs : List a) (x : a), List.Mem x xs -> p x = true ->
      Exists (fun y => xs.find? p = some y)
  | [], _, hm, _ => by cases hm
  | y :: ys, x, hm, hpx => by
      simp only [List.find?]
      cases hpy : p y
      case true =>
        exact Exists.intro y rfl
      case false =>
        cases hm with
        | head =>
            rw [hpx] at hpy
            cases hpy
        | tail _ htail =>
            exact list_find?_exists_of_mem p ys x htail hpx

/-! ## Deterministic PBT suite generator -/

/-- Linear congruential generator step (pure, deterministic). -/
def seededStep (seed : Nat) : Nat :=
  (seed * 1103515245 + 12345) % 2147483648

/-- Generate `trialCount` deterministic seeded `(price, rate)` PBT inputs. -/
def generateSeededInputs (seed : Nat) : Nat -> List PbtInput
  | 0 => []
  | n + 1 =>
      let s1 := seededStep seed
      let s2 := seededStep s1
      { price := s1 % 100001, rate := s2 % 101 } :: generateSeededInputs s2 n

theorem generateSeededInputs_length (seed : Nat) :
    forall n : Nat, (generateSeededInputs seed n).length = n
  | 0 => rfl
  | n + 1 => by
      simp only [generateSeededInputs, List.length_cons]
      have ih := generateSeededInputs_length (seededStep (seededStep seed)) n
      omega

/-- Deterministic PBT suite combining boundaries, distinguishing inputs, and seeded trials. -/
def generatePbtCases (spec : ApprovedSpec) (seed : Nat) (trialCount : Nat) : List PbtInput :=
  spec.boundaryInputs ++ (spec.distinguishingInputs ++ generateSeededInputs seed trialCount)

/-- Theorem 1: Generated PBT suite always includes every boundary input and
    every distinguishing input, with exact deterministic total length. -/
theorem generated_pbt_includes_all_boundaries_and_distinguishing_inputs
    (spec : ApprovedSpec) (seed trialCount : Nat) :
    (forall inp : PbtInput, List.Mem inp spec.boundaryInputs ->
      List.Mem inp (generatePbtCases spec seed trialCount)) /\
    (forall inp : PbtInput, List.Mem inp spec.distinguishingInputs ->
      List.Mem inp (generatePbtCases spec seed trialCount)) /\
    (generatePbtCases spec seed trialCount).length =
      spec.boundaryInputs.length + spec.distinguishingInputs.length + trialCount := by
  refine And.intro ?hbound (And.intro ?hdist ?hlen)
  case hbound =>
    intro inp hmem
    unfold generatePbtCases
    exact mem_append_left spec.boundaryInputs
      (spec.distinguishingInputs ++ generateSeededInputs seed trialCount) inp hmem
  case hdist =>
    intro inp hmem
    unfold generatePbtCases
    apply mem_append_right
    exact mem_append_left spec.distinguishingInputs (generateSeededInputs seed trialCount) inp hmem
  case hlen =>
    unfold generatePbtCases
    simp only [List.length_append, generateSeededInputs_length]
    omega

/-! ## Counterexample shrinking with strict `price + rate` termination measure -/

/-- Termination measure for pair shrinking: `price + rate`. -/
def inputMeasure (inp : PbtInput) : Nat :=
  inp.price + inp.rate

/-- Strictly smaller neighbor candidates obtained by shrinking `price` or `rate`. -/
def shrinkCandidates (inp : PbtInput) : List PbtInput :=
  let priceCands : List PbtInput :=
    if inp.price = 0 then []
    else [
      { price := 0, rate := inp.rate },
      { price := inp.price / 2, rate := inp.rate },
      { price := inp.price - 1, rate := inp.rate }
    ]
  let rateCands : List PbtInput :=
    if inp.rate = 0 then []
    else [
      { price := inp.price, rate := 0 },
      { price := inp.price, rate := inp.rate / 2 },
      { price := inp.price, rate := inp.rate - 1 }
    ]
  priceCands ++ rateCands

theorem shrinkCandidates_strict_measure (inp c : PbtInput)
    (hmem : List.Mem c (shrinkCandidates inp)) :
    inputMeasure c < inputMeasure inp := by
  unfold shrinkCandidates at hmem
  unfold inputMeasure
  by_cases hp : inp.price = 0
  case pos =>
    by_cases hr : inp.rate = 0
    case pos =>
      simp only [hp, hr, ite_true, List.append_nil] at hmem
      cases hmem
    case neg =>
      simp only [hp, hr, ite_true, ite_false, List.nil_append] at hmem
      cases hmem with
      | head => dsimp only; omega
      | tail _ h1 =>
          cases h1 with
          | head => dsimp only; omega
          | tail _ h2 =>
              cases h2 with
              | head => dsimp only; omega
              | tail _ h3 => cases h3
  case neg =>
    by_cases hr : inp.rate = 0
    case pos =>
      simp only [hp, hr, ite_true, ite_false, List.append_nil] at hmem
      cases hmem with
      | head => dsimp only; omega
      | tail _ h1 =>
          cases h1 with
          | head => dsimp only; omega
          | tail _ h2 =>
              cases h2 with
              | head => dsimp only; omega
              | tail _ h3 => cases h3
    case neg =>
      simp only [hp, hr, ite_false, List.cons_append, List.nil_append] at hmem
      cases hmem with
      | head => dsimp only; omega
      | tail _ h1 =>
          cases h1 with
          | head => dsimp only; omega
          | tail _ h2 =>
              cases h2 with
              | head => dsimp only; omega
              | tail _ h3 =>
                  cases h3 with
                  | head => dsimp only; omega
                  | tail _ h4 =>
                      cases h4 with
                      | head => dsimp only; omega
                      | tail _ h5 =>
                          cases h5 with
                          | head => dsimp only; omega
                          | tail _ h6 => cases h6

/-- Find the first strictly smaller candidate that still violates `prop`. -/
def findSmallerFailing (prop : PbtInput -> Bool) (inp : PbtInput) : Option PbtInput :=
  (shrinkCandidates inp).find? (fun c => !(prop c))

theorem findSmallerFailing_spec (prop : PbtInput -> Bool) (inp next : PbtInput)
    (h : findSmallerFailing prop inp = some next) :
    prop next = false /\ inputMeasure next < inputMeasure inp := by
  unfold findSmallerFailing at h
  have hpred := list_find?_some_pred (fun c => !(prop c)) (shrinkCandidates inp) next h
  have hlt := shrinkCandidates_strict_measure inp next hpred.1
  have hfalse : prop next = false := by
    cases hpn : prop next
    case false => rfl
    case true =>
      have hb := hpred.2
      rw [hpn] at hb
      cases hb
  exact And.intro hfalse hlt

/-- Structurally recursive shrinking loop driven by a strict `Nat` measure bound. -/
def shrinkPairLoop : Nat -> (PbtInput -> Bool) -> PbtInput -> PbtInput
  | 0, _, inp => inp
  | fuel + 1, prop, inp =>
      match findSmallerFailing prop inp with
      | none => inp
      | some next => shrinkPairLoop fuel prop next

/-- Total counterexample shrinker bounded by exact measure `inputMeasure inp = price + rate`. -/
def shrinkPair (prop : PbtInput -> Bool) (inp : PbtInput) : PbtInput :=
  shrinkPairLoop (inputMeasure inp) prop inp

/-- Induction proving `shrinkPairLoop` terminates within `inputMeasure inp` steps,
    preserves failure, never grows measure, and reaches a local minimum. -/
theorem shrinkPairLoop_spec (prop : PbtInput -> Bool) :
    forall (fuel : Nat) (inp : PbtInput),
      inputMeasure inp <= fuel ->
      prop inp = false ->
      prop (shrinkPairLoop fuel prop inp) = false /\
      inputMeasure (shrinkPairLoop fuel prop inp) <= inputMeasure inp /\
      findSmallerFailing prop (shrinkPairLoop fuel prop inp) = none
  | 0, inp, hle, hfail => by
      simp only [shrinkPairLoop]
      refine And.intro hfail (And.intro (Nat.le_refl _) ?hmin)
      case hmin =>
        cases hfind : findSmallerFailing prop inp
        case none => rfl
        case some next =>
          have hlt := (findSmallerFailing_spec prop inp next hfind).2
          omega
  | fuel + 1, inp, hle, hfail => by
      simp only [shrinkPairLoop]
      cases hfind : findSmallerFailing prop inp
      case none =>
        exact And.intro hfail (And.intro (Nat.le_refl _) hfind)
      case some next =>
        dsimp only
        have hspec := findSmallerFailing_spec prop inp next hfind
        have hnext_le : inputMeasure next <= fuel := by omega
        have ih := shrinkPairLoop_spec prop fuel next hnext_le hspec.1
        refine And.intro ih.1 (And.intro ?hm ih.2.2)
        case hm => exact Nat.le_trans ih.2.1 (Nat.le_of_lt hspec.2)

/-- Theorem 2: `shrinkPair` terminates strictly on `price + rate`, preserves
    failure, never increases measure, and reaches a local minimum with no
    smaller failing neighbor. -/
theorem pbt_shrinker_terminates_and_preserves_failure
    (prop : PbtInput -> Bool) (inp : PbtInput) (hfail : prop inp = false) :
    prop (shrinkPair prop inp) = false /\
    inputMeasure (shrinkPair prop inp) <= inputMeasure inp /\
    findSmallerFailing prop (shrinkPair prop inp) = none :=
  shrinkPairLoop_spec prop (inputMeasure inp) inp (Nat.le_refl _) hfail

/-! ## Freshness and `stale` digest manifest verification -/

structure FreshnessReport where
  status : FreshnessStatus
  sourceMatch : Bool
  schemaMatch : Bool
  specMatch : Bool
  staleArtifacts : List String
  deriving Repr, DecidableEq

/-- Compare recorded vs current source/schema/spec digests to determine freshness. -/
def checkFreshness (recorded current : Option DigestManifest) : FreshnessReport :=
  match recorded, current with
  | some r, some c =>
      let srcOk := decide (r.sourceDigest = c.sourceDigest)
      let schOk := decide (r.schemaDigest = c.schemaDigest)
      let spcOk := decide (r.specDigest = c.specDigest)
      let staleList :=
        (if srcOk then [] else ["source_sha256"]) ++
        ((if schOk then [] else ["schema_sha256"]) ++
         (if spcOk then [] else ["spec_sha256"]))
      if srcOk && schOk && spcOk then
        { status := FreshnessStatus.fresh
          sourceMatch := true
          schemaMatch := true
          specMatch := true
          staleArtifacts := [] }
      else
        { status := FreshnessStatus.stale
          sourceMatch := srcOk
          schemaMatch := schOk
          specMatch := spcOk
          staleArtifacts := staleList }
  | _, _ =>
      { status := FreshnessStatus.unknown
        sourceMatch := false
        schemaMatch := false
        specMatch := false
        staleArtifacts := ["missing_manifest"] }

/-- Theorem 3: `checkFreshness` is `fresh` iff all 3 digests match, and any
    single digest mutation deterministically forces `stale` status and records
    the mutated artifact digest key. -/
theorem digest_mutation_forces_stale_status (r c : DigestManifest) :
    ((checkFreshness (some r) (some c)).status = FreshnessStatus.fresh <->
      (r.sourceDigest = c.sourceDigest /\
       r.schemaDigest = c.schemaDigest /\
       r.specDigest = c.specDigest)) /\
    ((r.sourceDigest != c.sourceDigest \/
      r.schemaDigest != c.schemaDigest \/
      r.specDigest != c.specDigest) ->
      (checkFreshness (some r) (some c)).status = FreshnessStatus.stale) /\
    (r.sourceDigest != c.sourceDigest ->
      List.Mem "source_sha256" (checkFreshness (some r) (some c)).staleArtifacts) /\
    (r.schemaDigest != c.schemaDigest ->
      List.Mem "schema_sha256" (checkFreshness (some r) (some c)).staleArtifacts) /\
    (r.specDigest != c.specDigest ->
      List.Mem "spec_sha256" (checkFreshness (some r) (some c)).staleArtifacts) := by
  refine And.intro ?hiff (And.intro ?hstale (And.intro ?hsrc (And.intro ?hsch ?hspc)))
  case hiff =>
    constructor
    case mp =>
      intro hfresh
      unfold checkFreshness at hfresh
      by_cases h1 : r.sourceDigest = c.sourceDigest
      case pos =>
        by_cases h2 : r.schemaDigest = c.schemaDigest
        case pos =>
          by_cases h3 : r.specDigest = c.specDigest
          case pos => exact And.intro h1 (And.intro h2 h3)
          case neg =>
            simp only [h1, h2, h3, decide_true, decide_false, Bool.and_true, Bool.and_false,
              Bool.false_eq_true, ite_false] at hfresh
            cases hfresh
        case neg =>
          simp only [h1, h2, decide_true, decide_false, Bool.and_false, Bool.false_and,
            Bool.false_eq_true, ite_false] at hfresh
          cases hfresh
      case neg =>
        simp only [h1, decide_false, Bool.false_and, Bool.false_eq_true, ite_false] at hfresh
        cases hfresh
    case mpr =>
      intro hall
      unfold checkFreshness
      simp only [hall.1, hall.2.1, hall.2.2, decide_true, Bool.and_true, ite_true]
  case hstale =>
    intro hmut
    unfold checkFreshness
    by_cases h1 : r.sourceDigest = c.sourceDigest
    case neg =>
      simp only [h1, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
    case pos =>
      by_cases h2 : r.schemaDigest = c.schemaDigest
      case neg =>
        simp only [h1, h2, decide_true, decide_false, Bool.and_false, Bool.false_and,
          Bool.false_eq_true, ite_false]
      case pos =>
        by_cases h3 : r.specDigest = c.specDigest
        case neg =>
          simp only [h1, h2, h3, decide_true, decide_false, Bool.and_true, Bool.and_false,
            Bool.false_eq_true, ite_false]
        case pos =>
          cases hmut with
          | inl hm1 => simp [h1] at hm1
          | inr hrest =>
              cases hrest with
              | inl hm2 => simp [h2] at hm2
              | inr hm3 => simp [h3] at hm3
  case hsrc =>
    intro hne
    have hneq : Not (r.sourceDigest = c.sourceDigest) := by
      intro heq
      simp [heq] at hne
    unfold checkFreshness
    simp only [hneq, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
    exact mem_append_left ["source_sha256"] _ "source_sha256" (List.Mem.head [])
  case hsch =>
    intro hne
    have hneq : Not (r.schemaDigest = c.schemaDigest) := by
      intro heq
      simp [heq] at hne
    unfold checkFreshness
    simp only [hneq, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
    apply mem_append_right
    exact mem_append_left ["schema_sha256"] _ "schema_sha256" (List.Mem.head [])
  case hspc =>
    intro hne
    have hneq : Not (r.specDigest = c.specDigest) := by
      intro heq
      simp [heq] at hne
    unfold checkFreshness
    simp only [hneq, decide_false, Bool.and_false, Bool.false_eq_true, ite_false]
    apply mem_append_right
    apply mem_append_right
    exact List.Mem.head []

/-! ## Policy semantics and PR boundary diff detection -/

inductive DiscountFormula where
  | floorDiv100
  | ceilDiv100
  | buggyOffByOne
  deriving Repr, DecidableEq

structure PolicySpec where
  approvalLimit : Nat
  discountFormula : DiscountFormula
  deriving Repr, DecidableEq

/-- Approval predicate: amounts strictly above `limit` require manual approval. -/
def requiresApproval (limit amount : Nat) : Bool :=
  decide (amount > limit)

/-- Executable discount formulas for reference, alternative rounding, and mutated bug. -/
def evalDiscount (f : DiscountFormula) (inp : PbtInput) : Nat :=
  match f with
  | DiscountFormula.floorDiv100 =>
      inp.price - (inp.price * inp.rate) / 100
  | DiscountFormula.ceilDiv100 =>
      inp.price - (inp.price * inp.rate + 99) / 100
  | DiscountFormula.buggyOffByOne =>
      if inp.price >= 50 && inp.rate >= 10 then
        inp.price + 1
      else
        inp.price - (inp.price * inp.rate) / 100

/-- Canonical distinguishing input separating all three discount formulas. -/
def distinguishingPair101 : PbtInput :=
  { price := 101, rate := 10 }

structure PrDiffResult where
  changed : Bool
  approvalBoundaryWitness : Option Nat
  formulaDistinguishingWitness : Option PbtInput
  deriving Repr, DecidableEq

/-- Compare `base` vs `head` policy specifications and compute exact shift witnesses. -/
def prBoundaryDiff (base head : PolicySpec) : PrDiffResult :=
  let limitWitness : Option Nat :=
    if base.approvalLimit = head.approvalLimit then none
    else some (Nat.min base.approvalLimit head.approvalLimit + 1)
  let formulaWitness : Option PbtInput :=
    if base.discountFormula = head.discountFormula then none
    else some distinguishingPair101
  { changed := limitWitness.isSome || formulaWitness.isSome
    approvalBoundaryWitness := limitWitness
    formulaDistinguishingWitness := formulaWitness }

/-- Concrete base policy (`approvalLimit = 100000`, `floorDiv100`). -/
def basePolicy100k : PolicySpec :=
  { approvalLimit := 100000, discountFormula := DiscountFormula.floorDiv100 }

/-- Concrete head PR policy (`approvalLimit = 99999`, `floorDiv100`). -/
def headPolicy99999 : PolicySpec :=
  { approvalLimit := 99999, discountFormula := DiscountFormula.floorDiv100 }

theorem evalDiscount_distinguishingPair101_injective (f1 f2 : DiscountFormula)
    (hne : f1 != f2) :
    evalDiscount f1 distinguishingPair101 != evalDiscount f2 distinguishingPair101 := by
  cases f1 <;> cases f2 <;> first | decide | (cases hne)

/-- Theorem 4: `prBoundaryDiff` detects exact boundary shift witnesses for any
    approval limit change or discount formula change, and for `100000 -> 99999`
    identifies `100000` as the unique separating amount. -/
theorem pr_boundary_diff_detects_exact_shift_witness (base head : PolicySpec) :
    (base.approvalLimit != head.approvalLimit ->
      Exists (fun w =>
        (prBoundaryDiff base head).changed = true /\
        (prBoundaryDiff base head).approvalBoundaryWitness = some w /\
        requiresApproval base.approvalLimit w != requiresApproval head.approvalLimit w)) /\
    (base.discountFormula != head.discountFormula ->
      (prBoundaryDiff base head).changed = true /\
      (prBoundaryDiff base head).formulaDistinguishingWitness = some distinguishingPair101 /\
      evalDiscount base.discountFormula distinguishingPair101 !=
        evalDiscount head.discountFormula distinguishingPair101) /\
    ((prBoundaryDiff basePolicy100k headPolicy99999).approvalBoundaryWitness = some 100000 /\
     requiresApproval 100000 100000 = false /\
     requiresApproval 99999 100000 = true /\
     (forall a : Nat,
       (requiresApproval 100000 a != requiresApproval 99999 a) = true <-> a = 100000)) := by
  refine And.intro ?hlim (And.intro ?hform ?hconc)
  case hlim =>
    intro hne
    have hneq : Not (base.approvalLimit = head.approvalLimit) := by
      intro heq
      simp [heq] at hne
    refine Exists.intro (Nat.min base.approvalLimit head.approvalLimit + 1) ?_
    refine And.intro ?hch (And.intro ?hw ?hsep)
    case hch =>
      unfold prBoundaryDiff
      simp only [hneq, ite_false, Option.isSome_some, Bool.true_or]
    case hw =>
      unfold prBoundaryDiff
      simp only [hneq, ite_false]
    case hsep =>
      unfold requiresApproval
      by_cases hlt : base.approvalLimit <= head.approvalLimit
      case pos =>
        have hmin : Nat.min base.approvalLimit head.approvalLimit = base.approvalLimit :=
          Nat.min_eq_left hlt
        rw [hmin]
        have h1 : base.approvalLimit + 1 > base.approvalLimit := by omega
        have h2 : Not (base.approvalLimit + 1 > head.approvalLimit) := by omega
        simp only [h1, h2, decide_true, decide_false]
        rfl
      case neg =>
        have hle2 : head.approvalLimit <= base.approvalLimit := by omega
        have hmin : Nat.min base.approvalLimit head.approvalLimit = head.approvalLimit :=
          Nat.min_eq_right hle2
        rw [hmin]
        have h1 : Not (head.approvalLimit + 1 > base.approvalLimit) := by omega
        have h2 : head.approvalLimit + 1 > head.approvalLimit := by omega
        simp only [h1, h2, decide_true, decide_false]
        rfl
  case hform =>
    intro hne
    have hneq : Not (base.discountFormula = head.discountFormula) := by
      intro heq
      simp [heq] at hne
    refine And.intro ?hch (And.intro ?hw ?hsep)
    case hch =>
      unfold prBoundaryDiff
      simp only [hneq, ite_false, Option.isSome_some, Bool.or_true]
    case hw =>
      unfold prBoundaryDiff
      simp only [hneq, ite_false]
    case hsep =>
      exact evalDiscount_distinguishingPair101_injective base.discountFormula head.discountFormula hne
  case hconc =>
    refine And.intro rfl (And.intro rfl (And.intro rfl ?huniq))
    case huniq =>
      intro a
      unfold requiresApproval
      constructor
      case mp =>
        intro hdiff
        by_cases h1 : a > 100000
        case pos =>
          have h2 : a > 99999 := by omega
          simp only [h1, h2, decide_true] at hdiff
          cases hdiff
        case neg =>
          by_cases h2 : a > 99999
          case pos => omega
          case neg =>
            simp only [h1, h2, decide_false] at hdiff
            cases hdiff
      case mpr =>
        intro ha
        rw [ha]
        decide

/-! ## Stale auto-reverification and fail-closed soundness boundary -/

/-- Executable universal property oracle for a discount implementation. -/
def discountSpecProp (f : DiscountFormula) (inp : PbtInput) : Bool :=
  if inp.rate <= 100 then
    decide (evalDiscount f inp <= inp.price) &&
    (if inp.rate = 0 then decide (evalDiscount f inp = inp.price) else true) &&
    (if inp.rate = 100 then decide (evalDiscount f inp = 0) else true)
  else
    true

theorem floorDiv100_satisfies_discountSpecProp (inp : PbtInput) :
    discountSpecProp DiscountFormula.floorDiv100 inp = true := by
  unfold discountSpecProp evalDiscount
  by_cases hr : inp.rate <= 100
  case neg =>
    simp only [hr, ite_false]
  case pos =>
    simp only [hr, ite_true]
    have hle : inp.price - (inp.price * inp.rate) / 100 <= inp.price := Nat.sub_le _ _
    simp only [hle, decide_true, Bool.true_and]
    by_cases hr0 : inp.rate = 0
    case pos =>
      simp only [hr0, ite_true]
      simp
    case neg =>
      simp only [hr0, ite_false, Bool.true_and]
      by_cases hr100 : inp.rate = 100
      case pos =>
        simp only [hr100, ite_true]
        have hfull : (inp.price * 100) / 100 = inp.price :=
          Nat.mul_div_cancel inp.price (by decide : 0 < 100)
        simp [hfull]
      case neg =>
        simp only [hr100, ite_false]

theorem buggyOffByOne_fails_at_distinguishingPair101 :
    discountSpecProp DiscountFormula.buggyOffByOne distinguishingPair101 = false :=
  rfl

theorem buggyOffByOne_minimal_counterexample_is_50_10 :
    shrinkPair (discountSpecProp DiscountFormula.buggyOffByOne) distinguishingPair101 =
      { price := 50, rate := 10 } /\
    discountSpecProp DiscountFormula.buggyOffByOne { price := 50, rate := 10 } = false /\
    findSmallerFailing (discountSpecProp DiscountFormula.buggyOffByOne)
      { price := 50, rate := 10 } = none :=
  And.intro rfl (And.intro rfl rfl)

structure ReverificationResult where
  freshness : FreshnessStatus
  status : VerifyStatus
  rawCounterexample : Option PbtInput
  shrunkCounterexample : Option PbtInput
  normativeApproved : Bool
  deriving Repr, DecidableEq

/-- Full approval-gated, freshness-checked, shrinking PBT auto-reverification. -/
def runStaleReverification
    (spec : ApprovedSpec)
    (recorded current : Option DigestManifest)
    (impl : DiscountFormula)
    (seed trialCount : Nat) : ReverificationResult :=
  if !spec.approved || spec.purity != SpecPurity.deterministicPure then
    { freshness := FreshnessStatus.unknown
      status := VerifyStatus.unknown
      rawCounterexample := none
      shrunkCounterexample := none
      normativeApproved := false }
  else
    match recorded, current with
    | some r, some c =>
        let fresh := checkFreshness (some r) (some c)
        let cases := generatePbtCases spec seed trialCount
        match cases.find? (fun inp => !(discountSpecProp impl inp)) with
        | some bad =>
            let shrunk := shrinkPair (discountSpecProp impl) bad
            { freshness := fresh.status
              status := VerifyStatus.refuted
              rawCounterexample := some bad
              shrunkCounterexample := some shrunk
              normativeApproved := false }
        | none =>
            { freshness := fresh.status
              status := VerifyStatus.checked
              rawCounterexample := none
              shrunkCounterexample := none
              normativeApproved := false }
    | _, _ =>
        { freshness := FreshnessStatus.unknown
          status := VerifyStatus.unknown
          rawCounterexample := none
          shrunkCounterexample := none
          normativeApproved := false }

/-- Theorem 5: On any approved pure spec containing `(101, 10)` as a
    distinguishing input, mutating the implementation and its source digest
    forces `stale` freshness, causes auto-reverification to return `refuted`,
    and produces a shrunk minimal failing counterexample; whereas the clean
    `floorDiv100` implementation satisfies `discountSpecProp` universally. -/
theorem stale_reverification_catches_mutated_impl_violation
    (spec : ApprovedSpec) (r c : DigestManifest) (seed trialCount : Nat)
    (happroved : spec.approved = true)
    (hpure : spec.purity = SpecPurity.deterministicPure)
    (hdist : List.Mem distinguishingPair101 spec.distinguishingInputs)
    (hsrcMut : r.sourceDigest != c.sourceDigest) :
    (runStaleReverification spec (some r) (some c) DiscountFormula.buggyOffByOne seed trialCount).freshness =
      FreshnessStatus.stale /\
    (runStaleReverification spec (some r) (some c) DiscountFormula.buggyOffByOne seed trialCount).status =
      VerifyStatus.refuted /\
    Exists (fun raw =>
      Exists (fun shrunk =>
        (runStaleReverification spec (some r) (some c) DiscountFormula.buggyOffByOne seed trialCount).rawCounterexample = some raw /\
        (runStaleReverification spec (some r) (some c) DiscountFormula.buggyOffByOne seed trialCount).shrunkCounterexample = some shrunk /\
        discountSpecProp DiscountFormula.buggyOffByOne shrunk = false /\
        inputMeasure shrunk <= inputMeasure raw /\
        findSmallerFailing (discountSpecProp DiscountFormula.buggyOffByOne) shrunk = none)) /\
    (forall inp : PbtInput, discountSpecProp DiscountFormula.floorDiv100 inp = true) := by
  have hgen := generated_pbt_includes_all_boundaries_and_distinguishing_inputs spec seed trialCount
  have hmem : List.Mem distinguishingPair101 (generatePbtCases spec seed trialCount) :=
    hgen.2.1 distinguishingPair101 hdist
  have hbadPred : (!(discountSpecProp DiscountFormula.buggyOffByOne distinguishingPair101)) = true := by
    rw [buggyOffByOne_fails_at_distinguishingPair101]
    rfl
  have hex := list_find?_exists_of_mem
    (fun inp => !(discountSpecProp DiscountFormula.buggyOffByOne inp))
    (generatePbtCases spec seed trialCount)
    distinguishingPair101 hmem hbadPred
  cases hex with
  | intro bad hfind =>
    have hbadSpec := list_find?_some_pred
      (fun inp => !(discountSpecProp DiscountFormula.buggyOffByOne inp))
      (generatePbtCases spec seed trialCount)
      bad hfind
    have hbadFail : discountSpecProp DiscountFormula.buggyOffByOne bad = false := by
      cases hb : discountSpecProp DiscountFormula.buggyOffByOne bad
      case false => rfl
      case true =>
        have hp := hbadSpec.2
        rw [hb] at hp
        cases hp
    have hshrink := pbt_shrinker_terminates_and_preserves_failure
      (discountSpecProp DiscountFormula.buggyOffByOne) bad hbadFail
    have hstale : (checkFreshness (some r) (some c)).status = FreshnessStatus.stale :=
      (digest_mutation_forces_stale_status r c).2.1 (Or.inl hsrcMut)
    have hrun :
        runStaleReverification spec (some r) (some c) DiscountFormula.buggyOffByOne seed trialCount =
        { freshness := (checkFreshness (some r) (some c)).status
          status := VerifyStatus.refuted
          rawCounterexample := some bad
          shrunkCounterexample := some (shrinkPair (discountSpecProp DiscountFormula.buggyOffByOne) bad)
          normativeApproved := false } := by
      unfold runStaleReverification
      simp only [happroved, hpure, Bool.not_true, bne_self_eq_false, Bool.or_self,
        Bool.false_eq_true, ite_false, hfind]
    refine And.intro ?hf (And.intro ?hs (And.intro ?hw floorDiv100_satisfies_discountSpecProp))
    case hf =>
      rw [hrun]
      exact hstale
    case hs =>
      rw [hrun]
    case hw =>
      refine Exists.intro bad (Exists.intro (shrinkPair (discountSpecProp DiscountFormula.buggyOffByOne) bad) ?_)
      rw [hrun]
      exact And.intro rfl (And.intro rfl (And.intro hshrink.1 (And.intro hshrink.2.1 hshrink.2.2)))

/-- Theorem 6: Unapproved drafts, non-deterministic / IO-bound properties, or
    missing digest manifests always fail closed to `VerifyStatus.unknown`, and
    `normativeApproved` is unconditionally `false`. -/
theorem unapproved_or_nondeterministic_pbt_fails_closed
    (spec : ApprovedSpec) (recorded current : Option DigestManifest)
    (impl : DiscountFormula) (seed trialCount : Nat) :
    (runStaleReverification spec recorded current impl seed trialCount).normativeApproved = false /\
    (spec.approved = false ->
      (runStaleReverification spec recorded current impl seed trialCount).status = VerifyStatus.unknown) /\
    (spec.purity != SpecPurity.deterministicPure ->
      (runStaleReverification spec recorded current impl seed trialCount).status = VerifyStatus.unknown) /\
    ((recorded = none \/ current = none) ->
      (runStaleReverification spec recorded current impl seed trialCount).status = VerifyStatus.unknown /\
      (runStaleReverification spec recorded current impl seed trialCount).freshness = FreshnessStatus.unknown) := by
  refine And.intro ?hnorm (And.intro ?hunapp (And.intro ?himpure ?hmiss))
  case hnorm =>
    unfold runStaleReverification
    cases hg : (!spec.approved || spec.purity != SpecPurity.deterministicPure)
    case true =>
      rfl
    case false =>
      dsimp only
      cases recorded <;> cases current
      case none.none => rfl
      case none.some => rfl
      case some.none => rfl
      case some.some =>
        dsimp only
        cases (generatePbtCases spec seed trialCount).find? (fun inp => !(discountSpecProp impl inp)) <;> rfl
  case hunapp =>
    intro hna
    unfold runStaleReverification
    simp only [hna, Bool.not_false, Bool.true_or, ite_true]
  case himpure =>
    intro himp
    unfold runStaleReverification
    simp only [himp, Bool.or_true, ite_true]
  case hmiss =>
    intro hnone
    unfold runStaleReverification
    cases hg : (!spec.approved || spec.purity != SpecPurity.deterministicPure)
    case true =>
      exact And.intro rfl rfl
    case false =>
      dsimp only
      cases hnone with
      | inl hr =>
          rw [hr]
          cases current <;> exact And.intro rfl rfl
      | inr hc =>
          rw [hc]
          cases recorded <;> exact And.intro rfl rfl

end SpecToPbtAndStaleSync
