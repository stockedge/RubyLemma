import Std

/-!
W234: Extended Domain Ambiguity Detection for BigDecimal Rounding Modes,
Date/Time & Timezone Boundaries, and Array/Hash Equality & Merge.

This module formalizes and proves:
1. Exact scaled decimal rounding (`halfUp`, `halfEven`, `floorMode`, `truncZero`)
   matching CRuby `BigDecimal#round` semantics, with concrete midpoint divergence
   witnesses (`2.5`, `0.5`, `-2.5`) and universal agreement for all off-midpoint
   integers (`forall n : Int`).
2. Date/Time inclusive vs exclusive expiry boundaries and UTC (`+00:00`) vs JST
   (`+09:00`) local-day / billing-month boundary flip at `2026-03-31 15:00:00Z`
   (`epoch = 1774969200`).
3. Strict collection equality hierarchy (`listEq -> bagEq -> setEq`) with
   concrete witnesses separating each level (`[1, 2]` vs `[2, 1]` and
   `[1, 1, 2]` vs `[1, 2]`).
4. Hash merge (`mergeRightWins` vs `mergeLeftWins`) universal agreement on
   disjoint keys and concrete collision witness on key `"rate"`.
5. Strict fail-closed `unknown` boundary for IEEE-754 `NaN`/`Infinity`,
   TZDB/locale DST transitions, and arbitrary custom comparators, with
   `normativeApproved = false` everywhere.

All syntax in this file is pure ASCII.
-/

namespace ExtendedDomainAmbiguity

/-! ## Verification verdicts and domain boundary classification -/

inductive VerifyStatus where
  | checked
  | refuted
  | unknown
  deriving Repr, BEq, DecidableEq

/-! ## Part 1: Exact scaled decimal model (integer tenths `n / 10`) -/

structure ScaledDec where
  tenths : Int
  deriving Repr, BEq, DecidableEq

inductive RoundingMode where
  | halfUp
  | halfEven
  | floorMode
  | truncZero
  deriving Repr, BEq, DecidableEq

/-- Round a scaled decimal `d.tenths / 10` to an integer under `mode`.
Uses truncated division (`Int.tdiv` / `Int.tmod`) for `truncZero`, `halfUp`
(CRuby `BigDecimal::ROUND_HALF_UP`, away from zero on ties), and `halfEven`
(CRuby `BigDecimal::ROUND_HALF_EVEN`, banker's rounding), and floor division
(`Int.fdiv`) for `floorMode` (CRuby `BigDecimal::ROUND_FLOOR`). -/
def roundScaled (mode : RoundingMode) (d : ScaledDec) : Int :=
  let q := Int.tdiv d.tenths 10
  let r := Int.tmod d.tenths 10
  match mode with
  | RoundingMode.truncZero => q
  | RoundingMode.floorMode => Int.fdiv d.tenths 10
  | RoundingMode.halfUp =>
      if r >= 5 then q + 1
      else if r <= -5 then q - 1
      else q
  | RoundingMode.halfEven =>
      if r > 5 then q + 1
      else if r == 5 then (if q % 2 == 0 then q else q + 1)
      else if r < -5 then q - 1
      else if r == -5 then (if q % 2 == 0 then q else q - 1)
      else q

/-- Theorem 1: Concrete midpoint divergence witnesses separating `halfUp` and
`halfEven` at `2.5` (`25`), `0.5` (`5`), and `-2.5` (`-25`), plus `floorMode`
vs `truncZero` at `-0.4` (`-4`). -/
theorem bigdecimal_half_up_vs_half_even_midpoint_witness :
    roundScaled RoundingMode.halfUp { tenths := 25 } = 3 /\
    roundScaled RoundingMode.halfEven { tenths := 25 } = 2 /\
    roundScaled RoundingMode.halfUp { tenths := 25 } !=
      roundScaled RoundingMode.halfEven { tenths := 25 } /\
    roundScaled RoundingMode.halfUp { tenths := 5 } = 1 /\
    roundScaled RoundingMode.halfEven { tenths := 5 } = 0 /\
    roundScaled RoundingMode.halfUp { tenths := 5 } !=
      roundScaled RoundingMode.halfEven { tenths := 5 } /\
    roundScaled RoundingMode.halfUp { tenths := -25 } = -3 /\
    roundScaled RoundingMode.halfEven { tenths := -25 } = -2 /\
    roundScaled RoundingMode.floorMode { tenths := -4 } = -1 /\
    roundScaled RoundingMode.truncZero { tenths := -4 } = 0 := by
  decide

private theorem tmod_ne_five_of_emod_ne_five (n : Int) (hne : n % 10 != 5) :
    Int.tmod n 10 != 5 /\ Int.tmod n 10 != -5 := by
  have hneProp : Not (n % 10 = 5) := by
    intro heq
    rw [heq] at hne
    simp at hne
  have hdecomp : 10 * Int.tdiv n 10 + Int.tmod n 10 = n := Int.mul_tdiv_add_tmod n 10
  have hnePos : Int.tmod n 10 != 5 := by
    cases h : (Int.tmod n 10 == 5) with
    | false => simp [bne, h]
    | true =>
        have hr : Int.tmod n 10 = 5 := by simpa using h
        have hmod : n % 10 = 5 := by omega
        exact False.elim (hneProp hmod)
  have hneNeg : Int.tmod n 10 != -5 := by
    cases h : (Int.tmod n 10 == -5) with
    | false => simp [bne, h]
    | true =>
        have hr : Int.tmod n 10 = -5 := by simpa using h
        have hmod : n % 10 = 5 := by omega
        exact False.elim (hneProp hmod)
  exact And.intro hnePos hneNeg

private theorem round_halfUp_eq_halfEven_of_tmod_ne (n : Int)
    (hpos : Int.tmod n 10 != 5) (hneg : Int.tmod n 10 != -5) :
    roundScaled RoundingMode.halfUp { tenths := n } =
      roundScaled RoundingMode.halfEven { tenths := n } := by
  have hp : Not (Int.tmod n 10 = 5) := by
    intro heq
    rw [heq] at hpos
    simp at hpos
  have hn : Not (Int.tmod n 10 = -5) := by
    intro heq
    rw [heq] at hneg
    simp at hneg
  unfold roundScaled
  dsimp only
  have hbeq5 : (Int.tmod n 10 == 5) = false := by
    cases h : (Int.tmod n 10 == 5) with
    | false => rfl
    | true => exact False.elim (hp (by simpa using h))
  have hbeqm5 : (Int.tmod n 10 == -5) = false := by
    cases h : (Int.tmod n 10 == -5) with
    | false => rfl
    | true => exact False.elim (hn (by simpa using h))
  simp only [hbeq5, hbeqm5, Bool.false_eq_true, ite_false]
  split
  case isTrue hge =>
    have hgt : Int.tmod n 10 > 5 := by omega
    simp [hgt]
  case isFalse hnge =>
    have hngt : Not (Int.tmod n 10 > 5) := by omega
    simp only [hngt, ite_false]
    split
    case isTrue hle =>
      have hlt : Int.tmod n 10 < -5 := by omega
      simp [hlt]
    case isFalse hnle =>
      have hnlt : Not (Int.tmod n 10 < -5) := by omega
      simp [hnlt]

/-- Theorem 2: Universal agreement of `halfUp` and `halfEven` across ALL
non-midpoint integers `n : Int` (both in Euclidean remainder form
`n % 10 != 5 /\ n % 10 != -5` and truncated remainder form
`Int.tmod n 10 != 5 /\ Int.tmod n 10 != -5`). -/
theorem bigdecimal_rounding_agrees_off_midpoint_all_int :
    (forall n : Int,
      n % 10 != 5 /\ n % 10 != -5 ->
      roundScaled RoundingMode.halfUp { tenths := n } =
        roundScaled RoundingMode.halfEven { tenths := n }) /\
    (forall n : Int,
      Int.tmod n 10 != 5 /\ Int.tmod n 10 != -5 ->
      roundScaled RoundingMode.halfUp { tenths := n } =
        roundScaled RoundingMode.halfEven { tenths := n }) := by
  constructor
  case left =>
    intro n h
    have ht := tmod_ne_five_of_emod_ne_five n h.1
    exact round_halfUp_eq_halfEven_of_tmod_ne n ht.1 ht.2
  case right =>
    intro n h
    exact round_halfUp_eq_halfEven_of_tmod_ne n h.1 h.2

/-! ## Part 2: Date/Time boundary and timezone offset model -/

abbrev EpochSec := Int
abbrev TzOffsetSec := Int

def secondsPerDay : Int := 86400
def utcOffsetSec : TzOffsetSec := 0
def jstOffsetSec : TzOffsetSec := 32400

/-- `2026-03-31 15:00:00Z` = `2026-04-01 00:00:00+09:00`. -/
def witnessEpoch20260331T1500Z : EpochSec := 1774969200

inductive ExpirySemantics where
  | inclusive
  | exclusive
  deriving Repr, BEq, DecidableEq

def isActiveAt (sem : ExpirySemantics) (now deadline : EpochSec) : Bool :=
  match sem with
  | ExpirySemantics.inclusive => decide (now <= deadline)
  | ExpirySemantics.exclusive => decide (now < deadline)

def localDayNumber (epoch : EpochSec) (tzOffset : TzOffsetSec) : Int :=
  Int.fdiv (epoch + tzOffset) secondsPerDay

structure CivilDate where
  year : Int
  month : Int
  day : Int
  deriving Repr, BEq, DecidableEq

/-- Exact proleptic Gregorian calendar date from Unix day number (days since 1970-01-01). -/
def civilDateFromDay (z0 : Int) : CivilDate :=
  let z := z0 + 719468
  let era := Int.fdiv z 146097
  let doe := z - era * 146097
  let yoe := Int.fdiv (doe - Int.fdiv doe 1460 + Int.fdiv doe 36524 - Int.fdiv doe 146096) 365
  let y := yoe + era * 400
  let doy := doe - (365 * yoe + Int.fdiv yoe 4 - Int.fdiv yoe 100)
  let mp := Int.fdiv (5 * doy + 2) 153
  let d := doy - Int.fdiv (153 * mp + 2) 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  let year := if m <= 2 then y + 1 else y
  { year := year, month := m, day := d }

def localCivilDate (epoch : EpochSec) (tzOffset : TzOffsetSec) : CivilDate :=
  civilDateFromDay (localDayNumber epoch tzOffset)

/-- Theorem 3: Inclusive (`now <= deadline`) vs exclusive (`now < deadline`)
expiry disagree at exact boundary `now = deadline` and agree everywhere else;
at `2026-03-31 15:00:00Z` (`1774969200`), UTC (`+00:00`) yields `2026-03-31`
while JST (`+09:00`) yields `2026-04-01`, flipping both local day and month. -/
theorem datetime_inclusive_vs_exclusive_and_tz_midnight_witness :
    (forall now deadline : EpochSec,
      now = deadline ->
      isActiveAt ExpirySemantics.inclusive now deadline = true /\
      isActiveAt ExpirySemantics.exclusive now deadline = false) /\
    (forall now deadline : EpochSec,
      now != deadline ->
      isActiveAt ExpirySemantics.inclusive now deadline =
        isActiveAt ExpirySemantics.exclusive now deadline) /\
    localDayNumber witnessEpoch20260331T1500Z utcOffsetSec = 20543 /\
    localDayNumber witnessEpoch20260331T1500Z jstOffsetSec = 20544 /\
    localCivilDate witnessEpoch20260331T1500Z utcOffsetSec =
      { year := 2026, month := 3, day := 31 } /\
    localCivilDate witnessEpoch20260331T1500Z jstOffsetSec =
      { year := 2026, month := 4, day := 1 } /\
    localCivilDate witnessEpoch20260331T1500Z utcOffsetSec !=
      localCivilDate witnessEpoch20260331T1500Z jstOffsetSec /\
    (localCivilDate witnessEpoch20260331T1500Z utcOffsetSec).month !=
      (localCivilDate witnessEpoch20260331T1500Z jstOffsetSec).month := by
  have hEq : forall now deadline : EpochSec,
      now = deadline ->
      isActiveAt ExpirySemantics.inclusive now deadline = true /\
      isActiveAt ExpirySemantics.exclusive now deadline = false := by
    intro now deadline heq
    subst heq
    simp [isActiveAt]
  have hNe : forall now deadline : EpochSec,
      now != deadline ->
      isActiveAt ExpirySemantics.inclusive now deadline =
        isActiveAt ExpirySemantics.exclusive now deadline := by
    intro now deadline hne
    have hneProp : Not (now = deadline) := by
      intro heq
      rw [heq] at hne
      simp at hne
    unfold isActiveAt
    by_cases hlt : now < deadline
    case pos =>
      have hle : now <= deadline := Int.le_of_lt hlt
      simp [hlt, hle]
    case neg =>
      have hnle : Not (now <= deadline) := by
        intro hle
        exact hneProp (Int.le_antisymm hle (Int.not_lt.mp hlt))
      simp [hlt, hnle]
  exact And.intro hEq (And.intro hNe (by decide))

/-! ## Part 3: Collection equality hierarchy (`listEq -> bagEq -> setEq`) -/

def countElem {alpha : Type} [DecidableEq alpha] (x : alpha) : List alpha -> Nat
  | [] => 0
  | y :: ys => (if x = y then 1 else 0) + countElem x ys

def memBool {alpha : Type} [DecidableEq alpha] (x : alpha) : List alpha -> Bool
  | [] => false
  | y :: ys => if x = y then true else memBool x ys

def listEq {alpha : Type} (xs ys : List alpha) : Prop :=
  xs = ys

def bagEq {alpha : Type} [DecidableEq alpha] (xs ys : List alpha) : Prop :=
  forall x : alpha, countElem x xs = countElem x ys

def setEq {alpha : Type} [DecidableEq alpha] (xs ys : List alpha) : Prop :=
  forall x : alpha, memBool x xs = memBool x ys

private theorem memBool_eq_true_iff_count_pos {alpha : Type} [DecidableEq alpha]
    (x : alpha) (xs : List alpha) :
    memBool x xs = true <-> 0 < countElem x xs := by
  induction xs with
  | nil =>
      simp [memBool, countElem]
  | cons y ys ih =>
      unfold memBool countElem
      by_cases hxy : x = y
      case pos =>
        simp [hxy]
        omega
      case neg => simp [hxy, ih]

private theorem memBool_eq_of_count_eq {alpha : Type} [DecidableEq alpha]
    (x : alpha) (xs ys : List alpha) (h : countElem x xs = countElem x ys) :
    memBool x xs = memBool x ys := by
  cases hx : memBool x xs with
  | false =>
      cases hy : memBool x ys with
      | false => rfl
      | true =>
          have hpos : 0 < countElem x ys := (memBool_eq_true_iff_count_pos x ys).mp hy
          rw [<- h] at hpos
          have ht : memBool x xs = true := (memBool_eq_true_iff_count_pos x xs).mpr hpos
          rw [hx] at ht
          exact False.elim (Bool.false_ne_true ht)
  | true =>
      cases hy : memBool x ys with
      | false =>
          have hpos : 0 < countElem x xs := (memBool_eq_true_iff_count_pos x xs).mp hx
          rw [h] at hpos
          have ht : memBool x ys = true := (memBool_eq_true_iff_count_pos x ys).mpr hpos
          rw [hy] at ht
          exact False.elim (Bool.false_ne_true ht)
      | true => rfl

/-- Theorem 4: Strict inclusion hierarchy `listEq -> bagEq -> setEq` with
concrete witnesses `[1, 2]` vs `[2, 1]` (separating list from multiset/bag)
and `[1, 1, 2]` vs `[1, 2]` (separating multiset/bag from set). -/
theorem array_list_multiset_set_strict_hierarchy_witnesses :
    (forall xs ys : List Int, listEq xs ys -> bagEq xs ys) /\
    (forall xs ys : List Int, bagEq xs ys -> setEq xs ys) /\
    Not (listEq ([1, 2] : List Int) [2, 1]) /\
    bagEq ([1, 2] : List Int) [2, 1] /\
    setEq ([1, 2] : List Int) [2, 1] /\
    Not (bagEq ([1, 1, 2] : List Int) [1, 2]) /\
    setEq ([1, 1, 2] : List Int) [1, 2] := by
  have h1 : forall xs ys : List Int, listEq xs ys -> bagEq xs ys := by
    intro xs ys heq x
    rw [heq]
  have h2 : forall xs ys : List Int, bagEq xs ys -> setEq xs ys := by
    intro xs ys hbag x
    exact memBool_eq_of_count_eq x xs ys (hbag x)
  have h3 : Not (listEq ([1, 2] : List Int) [2, 1]) := by
    intro heq
    cases heq
  have h4 : bagEq ([1, 2] : List Int) [2, 1] := by
    intro x
    by_cases hx1 : x = 1
    case pos => subst hx1; decide
    case neg =>
      by_cases hx2 : x = 2
      case pos => subst hx2; decide
      case neg => simp [countElem, hx1, hx2]
  have h5 : setEq ([1, 2] : List Int) [2, 1] := h2 [1, 2] [2, 1] h4
  have h6 : Not (bagEq ([1, 1, 2] : List Int) [1, 2]) := by
    intro hbag
    have h1eq := hbag 1
    have hne : Not (countElem (1 : Int) [1, 1, 2] = countElem (1 : Int) [1, 2]) := by decide
    exact hne h1eq
  have h7 : setEq ([1, 1, 2] : List Int) [1, 2] := by
    intro x
    by_cases hx1 : x = 1
    case pos => subst hx1; decide
    case neg =>
      by_cases hx2 : x = 2
      case pos => subst hx2; decide
      case neg => simp [memBool, hx1, hx2]
  exact And.intro h1 (And.intro h2 (And.intro h3 (And.intro h4 (And.intro h5 (And.intro h6 h7)))))

/-! ## Part 4: Hash merge semantics (`mergeRightWins` vs `mergeLeftWins`) -/

abbrev HashEntries := List (Prod String Int)

def hashLookup (k : String) : HashEntries -> Option Int
  | [] => none
  | (k', v) :: rest => if k = k' then some v else hashLookup k rest

/-- Ruby `lhs.merge(rhs)`: right-hand entries take precedence on key collision. -/
def mergeRightWins (lhs rhs : HashEntries) : HashEntries :=
  rhs ++ lhs

/-- Reverse merge `rhs.merge(lhs)`: left-hand entries take precedence on key collision. -/
def mergeLeftWins (lhs rhs : HashEntries) : HashEntries :=
  lhs ++ rhs

def hashKeysDisjoint (lhs rhs : HashEntries) : Prop :=
  forall k : String, hashLookup k lhs = none \/ hashLookup k rhs = none

private theorem hashLookup_append (k : String) (a b : HashEntries) :
    hashLookup k (a ++ b) =
      match hashLookup k a with
      | some v => some v
      | none => hashLookup k b := by
  induction a with
  | nil =>
      simp [hashLookup]
  | cons kv rest ih =>
      cases kv with
      | mk k' v =>
          by_cases hk : k = k'
          case pos => simp [hashLookup, hk]
          case neg => simp only [List.cons_append, hashLookup, hk, ite_false, ih]

def collisionLhs : HashEntries := [("rate", 10), ("base", 100)]
def collisionRhs : HashEntries := [("rate", 20), ("tax", 5)]

/-- Theorem 5: `mergeRightWins` and `mergeLeftWins` agree on every key when
inputs have disjoint keys, while colliding key `"rate"` separates them
(`some 20` vs `some 10`). -/
theorem hash_merge_left_vs_right_collision_witness :
    (forall (lhs rhs : HashEntries),
      hashKeysDisjoint lhs rhs ->
      forall k : String,
        hashLookup k (mergeRightWins lhs rhs) = hashLookup k (mergeLeftWins lhs rhs)) /\
    hashLookup "rate" (mergeRightWins collisionLhs collisionRhs) = some 20 /\
    hashLookup "rate" (mergeLeftWins collisionLhs collisionRhs) = some 10 /\
    hashLookup "rate" (mergeRightWins collisionLhs collisionRhs) !=
      hashLookup "rate" (mergeLeftWins collisionLhs collisionRhs) /\
    hashLookup "base" (mergeRightWins collisionLhs collisionRhs) =
      hashLookup "base" (mergeLeftWins collisionLhs collisionRhs) /\
    hashLookup "tax" (mergeRightWins collisionLhs collisionRhs) =
      hashLookup "tax" (mergeLeftWins collisionLhs collisionRhs) := by
  have hdisj : forall (lhs rhs : HashEntries),
      hashKeysDisjoint lhs rhs ->
      forall k : String,
        hashLookup k (mergeRightWins lhs rhs) = hashLookup k (mergeLeftWins lhs rhs) := by
    intro lhs rhs hd k
    unfold mergeRightWins mergeLeftWins
    rw [hashLookup_append, hashLookup_append]
    cases hd k with
    | inl hl =>
        rw [hl]
        cases hashLookup k rhs <;> rfl
    | inr hr =>
        rw [hr]
        cases hashLookup k lhs <;> rfl
  exact And.intro hdisj (by decide)

/-! ## Part 5: Claim refutation and fail-closed `unknown` boundary -/

inductive EquivalenceClaim where
  | halfUpEqualsHalfEvenAllTenths
  | utcEqualsJstCalendarMonthAllEpochs
  | mergeRightEqualsMergeLeftAllHashes
  deriving Repr, BEq, DecidableEq

def evaluateEquivalenceClaim (c : EquivalenceClaim) : VerifyStatus :=
  match c with
  | EquivalenceClaim.halfUpEqualsHalfEvenAllTenths => VerifyStatus.refuted
  | EquivalenceClaim.utcEqualsJstCalendarMonthAllEpochs => VerifyStatus.refuted
  | EquivalenceClaim.mergeRightEqualsMergeLeftAllHashes => VerifyStatus.refuted

inductive ExtendedDomainFeature where
  | exactScaledDecimal
  | fixedOffsetDateTime
  | intListEquality
  | stringIntHashMerge
  | ieee754NanOrInfinity (label : String)
  | tzdbDstTransition (zone : String)
  | arbitraryCustomComparator (typeName : String)
  deriving Repr, BEq, DecidableEq

structure BoundaryDecision where
  status : VerifyStatus
  failClosed : Bool
  normativeApproved : Bool
  deriving Repr, BEq, DecidableEq

def evaluateDomainFeature (f : ExtendedDomainFeature) : BoundaryDecision :=
  match f with
  | ExtendedDomainFeature.exactScaledDecimal =>
      { status := VerifyStatus.checked, failClosed := false, normativeApproved := false }
  | ExtendedDomainFeature.fixedOffsetDateTime =>
      { status := VerifyStatus.checked, failClosed := false, normativeApproved := false }
  | ExtendedDomainFeature.intListEquality =>
      { status := VerifyStatus.checked, failClosed := false, normativeApproved := false }
  | ExtendedDomainFeature.stringIntHashMerge =>
      { status := VerifyStatus.checked, failClosed := false, normativeApproved := false }
  | ExtendedDomainFeature.ieee754NanOrInfinity _ =>
      { status := VerifyStatus.unknown, failClosed := true, normativeApproved := false }
  | ExtendedDomainFeature.tzdbDstTransition _ =>
      { status := VerifyStatus.unknown, failClosed := true, normativeApproved := false }
  | ExtendedDomainFeature.arbitraryCustomComparator _ =>
      { status := VerifyStatus.unknown, failClosed := true, normativeApproved := false }

/-- Theorem 6: IEEE-754 `NaN`/`Infinity`, locale/TZDB DST transitions, and
arbitrary custom object comparators all fail closed to `unknown` with
`failClosed = true` and `normativeApproved = false`; no domain feature is
ever normatively approved automatically. -/
theorem unmodeled_nan_dst_or_custom_cmp_fails_closed :
    (forall label : String,
      evaluateDomainFeature (ExtendedDomainFeature.ieee754NanOrInfinity label) =
        { status := VerifyStatus.unknown, failClosed := true, normativeApproved := false }) /\
    (forall zone : String,
      evaluateDomainFeature (ExtendedDomainFeature.tzdbDstTransition zone) =
        { status := VerifyStatus.unknown, failClosed := true, normativeApproved := false }) /\
    (forall typeName : String,
      evaluateDomainFeature (ExtendedDomainFeature.arbitraryCustomComparator typeName) =
        { status := VerifyStatus.unknown, failClosed := true, normativeApproved := false }) /\
    (forall f : ExtendedDomainFeature,
      (evaluateDomainFeature f).normativeApproved = false) := by
  exact And.intro (fun _ => rfl)
    (And.intro (fun _ => rfl)
      (And.intro (fun _ => rfl)
        (fun f => by cases f <;> rfl)))

end ExtendedDomainAmbiguity
