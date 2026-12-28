/-
Copyright (c) 2026 RubyLean contributors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RubyLean ML50 IR team
-/
import Lean

/-!
# ML50 Numeric IR: fixed width integers, division profiles, IEEE classes, decimals, arrays

This module is the language-independent numeric core for ML50 issue #101.

Proved here:

* unsigned and two's-complement wrapping stay inside their declared width;
* signed wrap acts as the identity on in-range values, and a concrete overflow witness is
  *not* the unbounded integer sum (so an unconditional `Int`/`Real` abstraction is unsound);
* floor and truncating division/modulo are distinct, and division by zero is an explicit fault;
* IEEE-754 special-value propagation is modeled as a partial classification (finite operands
  return `none`, because exact rounding belongs to the separate rounding bound);
* a round-to-nearest-even integer shift satisfies the half-ulp error bound;
* decimal addition and multiplication are exact on scaled integers;
* row-major 2-D indexing is in-bounds, and broadcasting compatibility is symmetric;
* per-profile division-kind checks reject profile misuse.

Not proved here: that a concrete Ruby/Python/Node/C/IEEE runtime implements these rules in all
cases. That is tested independently against those runtimes by `test/ml50_ir_oracle_test.rb`.
The module never substitutes a real number for a wrapping, NaN, or faulting operation.
-/

namespace LeanRuby.IR.Numeric

/-! ### Fixed-width integer semantics -/

def pow2 (w : Nat) : Int := 2 ^ w

def pow10 (k : Nat) : Int := 10 ^ k

theorem pow2_pos (w : Nat) : 0 < pow2 w := by
  unfold pow2
  have h : (0 : Nat) < 2 ^ w := Nat.two_pow_pos w
  exact_mod_cast h

theorem pow10_pos (k : Nat) : 0 < pow10 k := by
  unfold pow10
  have h : (0 : Nat) < 10 ^ k := by
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih (by decide)
  exact_mod_cast h

/-- Unsigned residue in `[0, 2^w)`. -/
def wrapUnsigned (w : Nat) (x : Int) : Int := Int.emod x (pow2 w)

/-- Two's-complement width-`w` value in `[-2^(w-1), 2^(w-1))`. -/
def wrapSigned (w : Nat) (x : Int) : Int :=
  Int.emod (x + pow2 (w - 1)) (2 * pow2 (w - 1)) - pow2 (w - 1)

def signedMin (w : Nat) : Int := -pow2 (w - 1)

def signedMax (w : Nat) : Int := pow2 (w - 1) - 1

theorem wrapUnsigned_nonneg (w : Nat) (x : Int) : 0 ≤ wrapUnsigned w x := by
  unfold wrapUnsigned
  exact Int.emod_nonneg x (by have := pow2_pos w; omega)

theorem wrapUnsigned_lt (w : Nat) (x : Int) : wrapUnsigned w x < pow2 w := by
  unfold wrapUnsigned
  exact Int.emod_lt_of_pos x (pow2_pos w)

theorem wrapSigned_ge (w : Nat) (_hw : 0 < w) (x : Int) : signedMin w ≤ wrapSigned w x := by
  unfold wrapSigned signedMin
  have hm : 0 < pow2 (w - 1) := pow2_pos (w - 1)
  have hden : 0 < 2 * pow2 (w - 1) := by omega
  have h : 0 ≤ Int.emod (x + pow2 (w - 1)) (2 * pow2 (w - 1)) :=
    Int.emod_nonneg _ (by omega)
  omega

theorem wrapSigned_lt (w : Nat) (_hw : 0 < w) (x : Int) : wrapSigned w x < signedMax w + 1 := by
  unfold wrapSigned signedMax
  have hm : 0 < pow2 (w - 1) := pow2_pos (w - 1)
  have hden : 0 < 2 * pow2 (w - 1) := by omega
  have h : Int.emod (x + pow2 (w - 1)) (2 * pow2 (w - 1)) < 2 * pow2 (w - 1) :=
    Int.emod_lt_of_pos _ hden
  omega

theorem wrapUnsigned_eq_of_bounds {w : Nat} {x : Int} (h0 : 0 ≤ x) (hlt : x < pow2 w) :
    wrapUnsigned w x = x := by
  unfold wrapUnsigned
  exact Int.emod_eq_of_lt h0 hlt

theorem wrapSigned_eq_of_bounds {w : Nat} (_hw : 0 < w) {x : Int}
    (hlo : signedMin w ≤ x) (hhi : x < signedMax w + 1) :
    wrapSigned w x = x := by
  unfold signedMin at hlo
  unfold signedMax at hhi
  unfold wrapSigned
  have hm : 0 < pow2 (w - 1) := pow2_pos (w - 1)
  have hnonneg : 0 ≤ x + pow2 (w - 1) := by omega
  have hlt : x + pow2 (w - 1) < 2 * pow2 (w - 1) := by omega
  have hem : Int.emod (x + pow2 (w - 1)) (2 * pow2 (w - 1)) = x + pow2 (w - 1) :=
    Int.emod_eq_of_lt hnonneg hlt
  rw [hem]
  omega

/-- Overflow predicate for signed addition. It is a predicate, not a silent truncation. -/
def signedAddOverflows (w : Nat) (a b : Int) : Bool :=
  decide (a + b < signedMin w ∨ signedMax w < a + b)

theorem signedAdd_wrap_of_in_range {w : Nat} (hw : 0 < w) {a b : Int}
    (hno : signedAddOverflows w a b = false) :
    wrapSigned w (a + b) = a + b := by
  apply wrapSigned_eq_of_bounds hw
  · have hnot : ¬ (a + b < signedMin w ∨ signedMax w < a + b) := by
      simpa [signedAddOverflows] using hno
    omega
  · have hnot : ¬ (a + b < signedMin w ∨ signedMax w < a + b) := by
      simpa [signedAddOverflows] using hno
    omega

theorem i32_max_plus_one_overflows : signedAddOverflows 32 2147483647 1 = true := by decide

theorem i32_max_plus_one_wraps : wrapSigned 32 (2147483647 + 1) = -2147483648 := by decide

/-- The canonical counterexample: a wrapping machine addition is not the unbounded integer
addition. This is why the numeric IR cannot be abstracted to `Int`/`Real` unconditionally. -/
theorem i32_wrap_is_not_unbounded :
    wrapSigned 32 (2147483647 + 1) ≠ (2147483647 + 1 : Int) := by decide

theorem u32_max_plus_one_wraps : wrapUnsigned 32 (4294967295 + 1) = 0 := by decide

/-! ### Division and modulo profiles -/

inductive DivKind where
  | floor
  | trunc
  deriving Repr, BEq, DecidableEq

inductive DivFault where
  | divisionByZero
  deriving Repr, BEq, DecidableEq

inductive DivResult where
  | value (n : Int)
  | fault (f : DivFault)
  deriving Repr, BEq, DecidableEq

def divInt (kind : DivKind) (a b : Int) : DivResult :=
  if b = 0 then .fault .divisionByZero
  else
    match kind with
    | .floor => .value (Int.fdiv a b)
    | .trunc => .value (Int.tdiv a b)

def modInt (kind : DivKind) (a b : Int) : DivResult :=
  if b = 0 then .fault .divisionByZero
  else
    match kind with
    | .floor => .value (Int.fmod a b)
    | .trunc => .value (Int.tmod a b)

/-- Floor division/modulo reconstruct the dividend when the divisor is non-zero. -/
theorem floor_div_mod_identity (a b : Int) (_h : b ≠ 0) :
    b * Int.fdiv a b + Int.fmod a b = a :=
  Int.mul_fdiv_add_fmod a b

theorem floor_div_zero_faults (a : Int) : divInt .floor a 0 = .fault .divisionByZero := by
  simp [divInt]

theorem trunc_div_zero_faults (a : Int) : divInt .trunc a 0 = .fault .divisionByZero := by
  simp [divInt]

theorem floor_vs_trunc_negative_seven_two :
    divInt .floor (-7) 2 = .value (-4) ∧ divInt .trunc (-7) 2 = .value (-3) := by
  decide

theorem floor_mod_negative_seven_two : modInt .floor (-7) 2 = .value 1 := by decide
theorem trunc_mod_negative_seven_two : modInt .trunc (-7) 2 = .value (-1) := by decide

theorem floor_div_is_not_trunc :
    divInt .floor (-7) 2 ≠ divInt .trunc (-7) 2 := by decide

theorem floor_div_zero_is_not_a_value (a : Int) :
    divInt .floor a 0 ≠ .value (Int.fdiv a 0) := by
  simp [divInt]

/-! ### Profile-specific operation admission -/

inductive Profile where
  | ruby
  | python
  | cInt32
  | javaInt64
  | jsNumber
  deriving Repr, BEq, DecidableEq

def Profile.allowedDivKind : Profile → Option DivKind
  | .ruby => some .floor
  | .python => some .floor
  | .cInt32 => some .trunc
  | .javaInt64 => some .trunc
  | .jsNumber => none

inductive CheckResult where
  | ok (result : DivResult)
  | error (code : String)
  deriving Repr, BEq, DecidableEq

def checkedDiv (p : Profile) (kind : DivKind) (a b : Int) : CheckResult :=
  match p.allowedDivKind with
  | none => .error "profile_division_kind_unsupported"
  | some allowed =>
      if kind == allowed then .ok (divInt kind a b)
      else .error "profile_division_kind_mismatch"

theorem ruby_rejects_trunc : checkedDiv .ruby .trunc 7 2 = .error "profile_division_kind_mismatch" := by
  decide

theorem c_int32_rejects_floor : checkedDiv .cInt32 .floor 7 2 = .error "profile_division_kind_mismatch" := by
  decide

theorem js_number_rejects_integer_division :
    checkedDiv .jsNumber .floor 7 2 = .error "profile_division_kind_unsupported" := by
  decide

theorem ruby_floor_checked : checkedDiv .ruby .floor (-7) 2 = .ok (.value (-4)) := by decide

theorem python_floor_checked : checkedDiv .python .floor (-7) 2 = .ok (.value (-4)) := by decide

theorem c_trunc_checked : checkedDiv .cInt32 .trunc (-7) 2 = .ok (.value (-3)) := by decide

/-! ### IEEE-754 special-value classification -/

/-- Special-value classes. Finite nonzero values are retained only as a sign class; exact finite
rounding is deliberately `none` below. -/
inductive FPClass where
  | nan
  | inf (negative : Bool)
  | zero (negative : Bool)
  | finiteNonzero (negative : Bool)
  deriving Repr, BEq, DecidableEq

/-- Addition on special values. `none` means the result needs exact finite rounding. -/
def addClass : FPClass → FPClass → Option FPClass
  | .nan, _ => some .nan
  | _, .nan => some .nan
  | .inf s, .inf t => if s = t then some (.inf s) else some .nan
  | .inf s, _ => some (.inf s)
  | _, .inf s => some (.inf s)
  | .zero s, .zero t => some (.zero (s && t))
  | .zero _, .finiteNonzero t => some (.finiteNonzero t)
  | .finiteNonzero s, .zero _ => some (.finiteNonzero s)
  | .finiteNonzero _, .finiteNonzero _ => none

/-- Division on special values. `none` means both operands are finite nonzero and exact rounding
is required. -/
def divClass : FPClass → FPClass → Option FPClass
  | .nan, _ => some .nan
  | _, .nan => some .nan
  | .inf _, .inf _ => some .nan
  | .inf s, _ => some (.inf s)
  | _, .inf _ => some (.zero false)
  | .zero _, .zero _ => some .nan
  | .zero s, .finiteNonzero t => some (.zero (s != t))
  | .finiteNonzero s, .zero t => some (.inf (s != t))
  | .finiteNonzero _, .finiteNonzero _ => none

/-- IEEE equality: NaN is unequal to everything (including itself), and both signed zeros compare
equal. This is intentionally not real equality. -/
def ieeeEq : FPClass → FPClass → Bool
  | .nan, _ => false
  | _, .nan => false
  | .zero _, .zero _ => true
  | .inf s, .inf t => s == t
  | .finiteNonzero s, .finiteNonzero t => s == t
  | _, _ => false

theorem addClass_nan_left (x : FPClass) : addClass .nan x = some .nan := by
  cases x <;> rfl

theorem addClass_nan_right (x : FPClass) : addClass x .nan = some .nan := by
  cases x <;> rfl

theorem addClass_inf_conflict : addClass (.inf false) (.inf true) = some .nan := by
  rfl

theorem addClass_inf_agrees : addClass (.inf false) (.inf false) = some (.inf false) := by
  rfl

theorem addClass_opposite_zeros : addClass (.zero false) (.zero true) = some (.zero false) := by
  rfl

theorem addClass_finite_needs_rounding :
    addClass (.finiteNonzero false) (.finiteNonzero true) = none := by rfl

theorem divClass_zero_zero : divClass (.zero false) (.zero false) = some .nan := by rfl

theorem divClass_positive_by_zero :
    divClass (.finiteNonzero false) (.zero false) = some (.inf false) := by rfl

theorem divClass_negative_by_zero :
    divClass (.finiteNonzero true) (.zero false) = some (.inf true) := by rfl

theorem divClass_inf_over_inf : divClass (.inf false) (.inf false) = some .nan := by rfl

theorem divClass_finite_needs_rounding :
    divClass (.finiteNonzero false) (.finiteNonzero false) = none := by rfl

theorem ieee_nan_not_equal : ieeeEq .nan .nan = false := by rfl

theorem ieee_zeros_equal : ieeeEq (.zero false) (.zero true) = true := by rfl

/-- A NaN result cannot be represented by any finite class, so a total real-valued interpretation
of IEEE division is impossible. -/
theorem zero_div_zero_is_not_finite :
    divClass (.zero false) (.zero false) ≠ some (.finiteNonzero false) := by decide

/-- Classify a native Lean `Float` (binary64) by its IEEE special class. This is used by the
runtime oracle; the Lean proofs above are about the symbolic class function, not about the
floating-point hardware. -/
def classifyFloat (x : Float) : FPClass :=
  if x.isNaN then .nan
  else if x.isInf then .inf ((x.toBits &&& 0x8000000000000000).toNat != 0)
  else if x == 0.0 then .zero ((x.toBits &&& 0x8000000000000000).toNat != 0)
  else .finiteNonzero ((x.toBits &&& 0x8000000000000000).toNat != 0)

/-! ### Round-to-nearest-even and the half-ulp error bound -/

/-- Round `x / 2^k` to an integer, ties to even. This models a fixed binary scale, not the whole
IEEE-754 format. -/
def roundShift (x : Int) (k : Nat) : Int :=
  let q := Int.fdiv x (pow2 k)
  let r := Int.fmod x (pow2 k)
  if 2 * r < pow2 k then q
  else if 2 * r = pow2 k then (if Int.fmod q 2 = 0 then q else q + 1)
  else q + 1

/-- The rounded scaled value differs from the exact scaled value by at most half an ulp. -/
theorem roundShift_error_bound (x : Int) (k : Nat) (hk : 0 < k) :
    -(pow2 k / 2) ≤ roundShift x k * pow2 k - x ∧
      roundShift x k * pow2 k - x ≤ pow2 k / 2 := by
  have hd : 0 < pow2 k := pow2_pos k
  have hdEven : pow2 k / 2 * 2 = pow2 k := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    unfold pow2
    rw [Int.pow_succ]
    rw [Int.mul_ediv_cancel _ (by decide : (2 : Int) ≠ 0)]
  have hx : x = Int.fdiv x (pow2 k) * pow2 k + Int.fmod x (pow2 k) :=
    (Int.fdiv_mul_add_fmod x (pow2 k)).symm
  unfold roundShift
  dsimp only
  generalize hq : Int.fdiv x (pow2 k) = q at *
  generalize hr : Int.fmod x (pow2 k) = r at *
  have hr0 : 0 ≤ r := by rw [← hr]; exact Int.fmod_nonneg_of_pos x hd
  have hrlt : r < pow2 k := by rw [← hr]; exact Int.fmod_lt_of_pos x hd
  have hqDiff : q * pow2 k - x = -r := by rw [hx]; omega
  have hq1Diff : (q + 1) * pow2 k - x = pow2 k - r := by
    rw [hx, Int.add_mul]
    simp
    omega
  split
  · rename_i hlt
    have hhalf : r ≤ pow2 k / 2 := by omega
    rw [hqDiff]
    constructor <;> omega
  · split
    · rename_i heq
      have hrEq : r = pow2 k / 2 := by omega
      split
      · rw [hqDiff]; constructor <;> omega
      · rw [hq1Diff]; constructor <;> omega
    · rename_i hge hne
      have hhalf : pow2 k / 2 < r := by omega
      rw [hq1Diff]
      constructor <;> omega

/-! ### Exact decimal arithmetic -/

structure Decimal where
  coeff : Int
  scale : Nat
  deriving Repr, BEq, DecidableEq

def Decimal.scaleTo (a : Decimal) (s : Nat) : Int :=
  a.coeff * pow10 (s - a.scale)

def Decimal.add (a b : Decimal) : Decimal :=
  let s := max a.scale b.scale
  { coeff := a.scaleTo s + b.scaleTo s, scale := s }

def Decimal.mul (a b : Decimal) : Decimal :=
  { coeff := a.coeff * b.coeff, scale := a.scale + b.scale }

theorem Decimal.add_comm_coeff (a b : Decimal) : (a.add b).coeff = (b.add a).coeff := by
  unfold Decimal.add Decimal.scaleTo
  rw [Nat.max_comm a.scale b.scale]
  ac_rfl

theorem Decimal.mul_comm_coeff (a b : Decimal) :
    (a.mul b).coeff = (b.mul a).coeff := by
  unfold Decimal.mul
  rw [Int.mul_comm]

theorem Decimal.mul_scale (a b : Decimal) : (a.mul b).scale = a.scale + b.scale := rfl

/-- Exact scaled addition has no rounding step: 0.1 + 0.2 is exactly 0.3 in this representation. -/
theorem decimal_one_tenth_plus_two_tenths :
    (Decimal.add ⟨1, 1⟩ ⟨2, 1⟩).coeff = 3 ∧
      (Decimal.add ⟨1, 1⟩ ⟨2, 1⟩).scale = 1 := by
  decide

theorem decimal_exact_third_of_cent :
    Decimal.mul ⟨1, 2⟩ ⟨33, 2⟩ = ⟨33, 4⟩ := by decide

/-! ### Shapes, indices, broadcasting -/

structure Shape where
  dims : List Nat
  deriving Repr, BEq, DecidableEq

def Shape.size (s : Shape) : Nat := s.dims.foldl (fun acc d => acc * d) 1

/-- Row-major index for a two-dimensional array. -/
def flatIndex2 (row col rows cols : Nat) : Option Nat :=
  if row < rows && col < cols then some (row * cols + col) else none

theorem flatIndex2_lt {row col rows cols n : Nat}
    (h : flatIndex2 row col rows cols = some n) : n < rows * cols := by
  unfold flatIndex2 at h
  split at h
  · rename_i hb
    simp at h
    subst h
    have hb' : row < rows ∧ col < cols := by simpa using hb
    have hrow : row + 1 ≤ rows := Nat.succ_le_of_lt hb'.1
    have h1 : row * cols + col < row * cols + cols := Nat.add_lt_add_left hb'.2 _
    have h2 : row * cols + cols = (row + 1) * cols := by
      rw [Nat.succ_mul]
    have h3 : (row + 1) * cols ≤ rows * cols := Nat.mul_le_mul_right cols hrow
    omega
  · simp at h

theorem flatIndex2_oob_left (rows cols : Nat) : flatIndex2 rows 0 rows cols = none := by
  simp [flatIndex2]

/-- Broadcast compatibility for one dimension: equal sizes, or one side is 1. -/
def broadcastDim (a b : Nat) : Option Nat :=
  if a = b then some a
  else if a = 1 then some b
  else if b = 1 then some a
  else none

theorem broadcastDim_comm (a b : Nat) : broadcastDim a b = broadcastDim b a := by
  by_cases hab : a = b
  · subst b
    simp [broadcastDim]
  · by_cases ha : a = 1
    · subst a
      have hb1 : b ≠ 1 := fun h => hab h.symm
      simp [broadcastDim, hab, hb1]
    · by_cases hb : b = 1
      · subst b
        simp [broadcastDim, hab, Ne.symm ha]
      · have hba : b ≠ a := fun h => hab h.symm
        simp [broadcastDim, hab, ha, hb, hba]

theorem broadcastDim_one_left (b : Nat) : broadcastDim 1 b = some b := by
  unfold broadcastDim
  by_cases h : (1 : Nat) = b
  · simp [h]
  · simp [h]

theorem broadcastDim_conflict : broadcastDim 2 3 = none := by decide

theorem broadcastDim_ok : broadcastDim 1 4 = some 4 := by decide

def broadcastShape : List Nat → List Nat → Option (List Nat)
  | [], [] => some []
  | a :: as, b :: bs =>
      match broadcastDim a b, broadcastShape as bs with
      | some d, some ds => some (d :: ds)
      | _, _ => none
  | _, _ => none

theorem broadcastShape_same (s : List Nat) : broadcastShape s s = some s := by
  induction s with
  | nil => rfl
  | cons a as ih => simp [broadcastShape, broadcastDim, ih]

theorem broadcastShape_conflict : broadcastShape [2, 3] [2, 4] = none := by decide

/-- A concrete rank-2 broadcast: `[1, 3]` against `[2, 3]` yields `[2, 3]`. -/
theorem broadcastShape_row : broadcastShape [1, 3] [2, 3] = some [2, 3] := by decide

end LeanRuby.IR.Numeric
