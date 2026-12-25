namespace Rails.ModelValidation

inductive Operator where
  | gt | ge | lt | le | eq | ne

def accepts (op : Operator) (bound x : Int) : Bool :=
  match op with
  | .gt => decide (x > bound)
  | .ge => decide (x ≥ bound)
  | .lt => decide (x < bound)
  | .le => decide (x ≤ bound)
  | .eq => decide (x = bound)
  | .ne => decide (x ≠ bound)

def acceptsRat (op : Operator) (bound : Int) (x : Rat) : Bool :=
  match op with
  | .gt => decide (x > Rat.ofInt bound)
  | .ge => decide (x ≥ Rat.ofInt bound)
  | .lt => decide (x < Rat.ofInt bound)
  | .le => decide (x ≤ Rat.ofInt bound)
  | .eq => decide (x = Rat.ofInt bound)
  | .ne => decide (x ≠ Rat.ofInt bound)

def acceptsRatBound (op : Operator) (bound x : Rat) : Bool :=
  match op with
  | .gt => decide (x > bound)
  | .ge => decide (x ≥ bound)
  | .lt => decide (x < bound)
  | .le => decide (x ≤ bound)
  | .eq => decide (x = bound)
  | .ne => decide (x ≠ bound)

theorem rational_bound_rejects_equal :
    acceptsRatBound .gt (Rat.divInt 31 2) (Rat.divInt 31 2) = false := by decide
theorem rational_bound_accepts_tenth_above :
    acceptsRatBound .gt (Rat.divInt 31 2) (Rat.divInt 78 5) = true := by decide
theorem rational_bound_rejects_tenth_below :
    acceptsRatBound .gt (Rat.divInt 31 2) (Rat.divInt 77 5) = false := by decide

def acceptsRatRange (lower upper : Int) (excludeUpper : Bool) (x : Rat) : Bool :=
  decide (x ≥ Rat.ofInt lower) &&
    (if excludeUpper then decide (x < Rat.ofInt upper) else decide (x ≤ Rat.ofInt upper))

def numericalityTypeGate (onlyNumeric isNumeric : Bool) : Bool :=
  !onlyNumeric || isNumeric

theorem only_numeric_accepts_numeric : numericalityTypeGate true true = true := by decide
theorem only_numeric_rejects_non_numeric : numericalityTypeGate true false = false := by decide

def conditionalApplies (enabled isUnless : Bool) : Bool :=
  if isUnless then !enabled else enabled

/-- Ruby callback conditions use Ruby truthiness: only nil and false are falsey. -/
inductive RubyConditionValue where
  | nil
  | boolean (value : Bool)
  | integer (value : Int)
  | string (value : String)
  deriving DecidableEq, Repr

def rubyConditionTruthy : RubyConditionValue → Bool
  | .nil => false
  | .boolean value => value
  | .integer _ | .string _ => true

def rubyConditionalApplies (expectsTruthy : Bool) (value : RubyConditionValue) : Bool :=
  rubyConditionTruthy value == expectsTruthy

/-- Semantics of the supported `attribute ||= literal` callback on a typed
nullable non-boolean ActiveRecord attribute. Type casting happens before this
rule; only nil selects the default. -/
def defaultIfNil {α : Type} (default : α) (value : Option α) : α :=
  value.getD default

/-- Semantics of `attribute ||= literal` after ActiveRecord boolean casting.
Ruby's `||=` replaces both nil and false, while preserving true. -/
def defaultIfFalsey (default : Bool) (value : Option Bool) : Bool :=
  if value == some true then true else default

/-- Finite input classes observed for the supported ActiveRecord integer cast
probe contract. This is deliberately a sample model, not the full Rails cast
implementation. -/
inductive IntegerCastProbe where
  | nilValue | integer (value : Int) | emptyString | whitespaceString | invalidString
  | numericString (value : Int) | decimalString (whole : Int) | exponentString (whole : Int)
  | falseBoolean | trueBoolean | container
  deriving DecidableEq, Repr

def castIntegerProbe : IntegerCastProbe → Option Int
  | .nilValue | .emptyString | .whitespaceString | .container => none
  | .integer value | .numericString value | .decimalString value | .exponentString value => some value
  | .invalidString | .falseBoolean => some 0
  | .trueBoolean => some 1

def integerDefaultAfterCast (default : Int) (probe : IntegerCastProbe) : Int :=
  defaultIfNil default (castIntegerProbe probe)

/-- Finite representative inputs observed for Rails string type casting; this
is not a complete model of every object implementing Ruby `to_s`. -/
inductive StringCastProbe where
  | nilValue | string (value : String) | integer (value : Int)
  | falseBoolean | trueBoolean | emptyArray | emptyObject
  deriving DecidableEq, Repr

def castStringProbe : StringCastProbe → Option String
  | .nilValue => none
  | .string value => some value
  | .integer value => some value.repr
  | .falseBoolean => some "f"
  | .trueBoolean => some "t"
  | .emptyArray => some "[]"
  | .emptyObject => some "{}"

def stringDefaultAfterCast (default : String) (probe : StringCastProbe) : String :=
  defaultIfNil default (castStringProbe probe)

theorem nil_default_is_used (default : α) : defaultIfNil default (none : Option α) = default := by
  rfl

theorem non_nil_value_bypasses_default (default value : α) :
    defaultIfNil default (some value) = value := by
  rfl

theorem integer_default_preserves_zero (default : Int) :
    defaultIfNil default (some 0) = 0 := by
  rfl

theorem integer_default_preserves_negative (default : Int) :
    defaultIfNil default (some (-1)) = -1 := by
  rfl

theorem string_default_preserves_empty (default : String) :
    defaultIfNil default (some "") = "" := by
  rfl

theorem integer_cast_nil_uses_default (default : Int) :
    integerDefaultAfterCast default .nilValue = default := by
  rfl

theorem integer_cast_blank_uses_default (default : Int) :
    integerDefaultAfterCast default .emptyString = default := by
  rfl

theorem integer_cast_invalid_string_is_zero (default : Int) :
    integerDefaultAfterCast default .invalidString = 0 := by
  rfl

theorem integer_cast_boolean_values (default : Int) :
    integerDefaultAfterCast default .falseBoolean = 0 ∧
    integerDefaultAfterCast default .trueBoolean = 1 := by
  constructor <;> rfl

theorem integer_cast_container_uses_default (default : Int) :
    integerDefaultAfterCast default .container = default := by
  rfl

theorem string_cast_nil_uses_default (default : String) :
    stringDefaultAfterCast default .nilValue = default := by
  rfl

theorem string_cast_empty_is_preserved (default : String) :
    stringDefaultAfterCast default (.string "") = "" := by
  rfl

theorem string_cast_boolean_and_containers (default : String) :
    stringDefaultAfterCast default .falseBoolean = "f" ∧
    stringDefaultAfterCast default .trueBoolean = "t" ∧
    stringDefaultAfterCast default .emptyArray = "[]" ∧
    stringDefaultAfterCast default .emptyObject = "{}" := by
  constructor
  · rfl
  constructor
  · rfl
  constructor <;> rfl

theorem boolean_default_replaces_nil (default : Bool) :
    defaultIfFalsey default none = default := by
  rfl

theorem boolean_default_replaces_false (default : Bool) :
    defaultIfFalsey default (some false) = default := by
  rfl

theorem boolean_default_preserves_true (default : Bool) :
    defaultIfFalsey default (some true) = true := by
  rfl

/-- Complete truth table for the supported boolean `||=` callback model.
The first two cases replace falsey ActiveRecord states (nil and false) with
the configured default; an already-true state is preserved. -/
theorem boolean_default_falsey_truth_table (default : Bool) :
    defaultIfFalsey default none = default ∧
    defaultIfFalsey default (some false) = default ∧
    defaultIfFalsey default (some true) = true := by
  exact ⟨boolean_default_replaces_nil default,
    boolean_default_replaces_false default,
    boolean_default_preserves_true default⟩

#print axioms nil_default_is_used
#print axioms non_nil_value_bypasses_default
#print axioms integer_default_preserves_zero
#print axioms integer_default_preserves_negative
#print axioms string_default_preserves_empty
#print axioms integer_cast_nil_uses_default
#print axioms integer_cast_blank_uses_default
#print axioms integer_cast_invalid_string_is_zero
#print axioms integer_cast_boolean_values
#print axioms integer_cast_container_uses_default
#print axioms string_cast_nil_uses_default
#print axioms string_cast_empty_is_preserved
#print axioms string_cast_boolean_and_containers
#print axioms boolean_default_replaces_nil
#print axioms boolean_default_replaces_false
#print axioms boolean_default_preserves_true
#print axioms boolean_default_falsey_truth_table

theorem ruby_zero_is_truthy : rubyConditionTruthy (.integer 0) = true := by rfl
theorem ruby_empty_string_is_truthy : rubyConditionTruthy (.string "") = true := by rfl
theorem ruby_nil_is_falsey : rubyConditionTruthy .nil = false := by rfl
theorem ruby_false_is_falsey : rubyConditionTruthy (.boolean false) = false := by rfl

theorem if_integer_zero_condition_applies :
    rubyConditionalApplies true (.integer 0) = true := by rfl
theorem unless_nil_condition_applies :
    rubyConditionalApplies false .nil = true := by rfl
theorem unless_empty_string_condition_skips :
    rubyConditionalApplies false (.string "") = false := by rfl

theorem if_boolean_true_applies : conditionalApplies true false = true := by decide
theorem if_boolean_false_skips : conditionalApplies false false = false := by decide
theorem unless_boolean_false_applies : conditionalApplies false true = true := by decide

def conditionalComparisonAccepts (enabled isUnless : Bool) (op : Operator) (bound x : Int) : Bool :=
  !conditionalApplies enabled isUnless || accepts op bound x

theorem if_false_skips_comparison (op : Operator) (bound x : Int) :
    conditionalComparisonAccepts false false op bound x = true := by
  simp [conditionalComparisonAccepts, conditionalApplies]

theorem unless_true_skips_comparison (op : Operator) (bound x : Int) :
    conditionalComparisonAccepts true true op bound x = true := by
  simp [conditionalComparisonAccepts, conditionalApplies]

theorem if_true_enforces_comparison (op : Operator) (bound x : Int) :
    conditionalComparisonAccepts true false op bound x = accepts op bound x := by
  simp [conditionalComparisonAccepts, conditionalApplies]

theorem unless_false_enforces_comparison (op : Operator) (bound x : Int) :
    conditionalComparisonAccepts false true op bound x = accepts op bound x := by
  simp [conditionalComparisonAccepts, conditionalApplies]

def conditionalListApplies (isUnless : Bool) (conditions : List Bool) : Bool :=
  if isUnless then !(conditions.any id) else conditions.all id

def conditionalListComparisonAccepts (isUnless : Bool) (conditions : List Bool)
    (op : Operator) (bound x : Int) : Bool :=
  !conditionalListApplies isUnless conditions || accepts op bound x

theorem if_all_conditions_enforce_comparison (conditions : List Bool) (op : Operator)
    (bound x : Int) (active : conditions.all id = true) :
    conditionalListComparisonAccepts false conditions op bound x = accepts op bound x := by
  simp [conditionalListComparisonAccepts, conditionalListApplies, active]

theorem if_failed_condition_skips_comparison (conditions : List Bool) (op : Operator)
    (bound x : Int) (inactive : conditions.all id = false) :
    conditionalListComparisonAccepts false conditions op bound x = true := by
  simp [conditionalListComparisonAccepts, conditionalListApplies, inactive]

theorem unless_all_conditions_enforce_comparison (conditions : List Bool) (op : Operator)
    (bound x : Int) (active : conditions.any id = false) :
    conditionalListComparisonAccepts true conditions op bound x = accepts op bound x := by
  simp [conditionalListComparisonAccepts, conditionalListApplies, active]

theorem unless_failed_condition_skips_comparison (conditions : List Bool) (op : Operator)
    (bound x : Int) (inactive : conditions.any id = true) :
    conditionalListComparisonAccepts true conditions op bound x = true := by
  simp [conditionalListComparisonAccepts, conditionalListApplies, inactive]

#print axioms if_false_skips_comparison
#print axioms unless_true_skips_comparison
#print axioms if_true_enforces_comparison
#print axioms unless_false_enforces_comparison
#print axioms if_all_conditions_enforce_comparison
#print axioms if_failed_condition_skips_comparison
#print axioms unless_all_conditions_enforce_comparison
#print axioms unless_failed_condition_skips_comparison

inductive NumericalityInput where
  | integerValue
  | integerLexeme
  | decimalValue
  | decimalLexeme
  | other
  deriving DecidableEq, Repr

def onlyIntegerAccepts : NumericalityInput → Bool
  | .integerValue | .integerLexeme => true
  | .decimalValue | .decimalLexeme | .other => false

theorem only_integer_accepts_integer_lexeme : onlyIntegerAccepts .integerLexeme = true := by decide
theorem only_integer_rejects_integral_float_lexeme : onlyIntegerAccepts .decimalValue = false := by decide
theorem only_integer_rejects_decimal_string : onlyIntegerAccepts .decimalLexeme = false := by decide

theorem attribute_bounds_accept_lower_successor :
    accepts .gt 0 1 && accepts .le 10 1 = true := by decide
theorem attribute_bounds_accept_upper_endpoint :
    accepts .gt 0 10 && accepts .le 10 10 = true := by decide
theorem attribute_bounds_reject_upper_successor :
    accepts .gt 0 11 && accepts .le 10 11 = false := by decide

theorem acceptsRatRange_inclusive_lower : acceptsRatRange 10 13 true (Rat.ofInt 10) = true := by decide
theorem acceptsRatRange_exclusive_upper : acceptsRatRange 10 13 true (Rat.ofInt 13) = false := by decide
theorem acceptsRatRange_rejects_below : acceptsRatRange 10 13 true (Rat.ofInt 9) = false := by decide

def parityPasses (odd : Bool) (value : Int) : Bool :=
  if odd then decide (value % 2 ≠ 0) else decide (value % 2 = 0)

theorem parity_odd_accepts_fifteen : parityPasses true 15 = true := by decide
theorem parity_odd_rejects_sixteen : parityPasses true 16 = false := by decide
theorem parity_even_accepts_sixteen : parityPasses false 16 = true := by decide
theorem parity_even_rejects_fifteen : parityPasses false 15 = false := by decide

theorem acceptsRat_three_halves_above_one :
    acceptsRat .gt 1 (Rat.divInt 3 2) = true := by decide

theorem acceptsRat_three_halves_below_two :
    acceptsRat .lt 2 (Rat.divInt 3 2) = true := by decide

theorem acceptsRat_149_tenths_below_fifteen :
    acceptsRat .ge 15 (Rat.divInt 149 10) = false := by decide

theorem acceptsRat_151_tenths_above_fifteen :
    acceptsRat .ge 15 (Rat.divInt 151 10) = true := by decide

theorem acceptsRatBound_rational_equal_rejected :
    acceptsRatBound .gt (Rat.divInt 31 2) (Rat.divInt 31 2) = false := by decide

theorem acceptsRatBound_rational_upper_probe_accepted :
    acceptsRatBound .gt (Rat.divInt 31 2) (Rat.divInt 78 5) = true := by decide

theorem acceptsRatBound_decimal_lower_probe_rejected :
    acceptsRatBound .gt (Rat.divInt 31 2) (Rat.divInt 77 5) = false := by decide

#print axioms acceptsRat_149_tenths_below_fifteen
#print axioms acceptsRat_151_tenths_above_fifteen

inductive AcceptanceValue where
  | text (value : String)
  | boolean (value : Bool)
  deriving DecidableEq, Repr

def acceptancePasses (accepted : List AcceptanceValue) (value : AcceptanceValue) : Bool :=
  accepted.any fun candidate => decide (candidate = value)

theorem acceptance_passes_iff_member (accepted : List AcceptanceValue) (value : AcceptanceValue) :
    acceptancePasses accepted value = true ↔ value ∈ accepted := by
  simp [acceptancePasses]

theorem default_acceptance_rejects_false :
    acceptancePasses [.text "1", .boolean true] (.boolean false) = false := by
  decide

theorem custom_acceptance_does_not_coerce_text_to_boolean :
    acceptancePasses [.text "yes"] (.boolean true) = false := by
  decide

def representative (bound x : Int) : Int :=
  if x < bound then bound - 1 else if x > bound then bound + 1 else bound

theorem accepts_representative (op : Operator) (bound x : Int) :
    accepts op bound x = accepts op bound (representative bound x) := by
  cases op <;> simp [accepts, representative] <;> (split <;> try split) <;> omega

theorem three_probes_suffice (a b : Operator) (bound : Int)
    (agree : ∀ y ∈ [bound - 1, bound, bound + 1], accepts a bound y = accepts b bound y) :
    ∀ x : Int, accepts a bound x = accepts b bound x := by
  intro x
  rw [accepts_representative a bound x, accepts_representative b bound x]
  apply agree
  unfold representative
  (split <;> try split) <;> simp

def rejectedByGuard {Key Value : Type} [DecidableEq Value]
    (conditions : List (Key × Value)) (input : Key → Value) : Bool :=
  conditions.all fun pair => decide (input pair.1 = pair.2)

theorem guard_fires_iff {Key Value : Type} [DecidableEq Value]
    (conditions : List (Key × Value)) (input : Key → Value) :
    rejectedByGuard conditions input = true ↔
      ∀ pair ∈ conditions, input pair.1 = pair.2 := by
  simp [rejectedByGuard]

theorem changed_field_disables_guard {Key Value : Type} [DecidableEq Value]
    (conditions : List (Key × Value)) (input : Key → Value) (key : Key) (value : Value)
    (used : (key, value) ∈ conditions) (changed : input key ≠ value) :
    rejectedByGuard conditions input = false := by
  cases h : rejectedByGuard conditions input with
  | false => rfl
  | true => exact False.elim (changed ((guard_fires_iff conditions input).mp h (key, value) used))

def sameRegion (b x y : Int) : Prop :=
  (x < b ↔ y < b) ∧ (x > b ↔ y > b)

theorem region_preserves_test (op : Operator) (b x y : Int) (h : sameRegion b x y) :
    accepts op b x = accepts op b y := by
  unfold sameRegion at h
  cases op <;> simp [accepts] <;> omega

theorem boundary_cover (bounds : List Int) (nonempty : bounds ≠ []) (x : Int) :
    ∃ y, (∃ b ∈ bounds, y ∈ [b - 1, b, b + 1]) ∧ ∀ b ∈ bounds, sameRegion b x y := by
  induction bounds with
  | nil => contradiction
  | cons b rest ih =>
    have near : representative b x ∈ [b - 1, b, b + 1] := by
      unfold representative
      (split <;> try split) <;> simp
    have own : sameRegion b x (representative b x) := by
      unfold sameRegion representative
      (split <;> try split) <;> omega
    by_cases empty : rest = []
    · subst rest
      exact ⟨_, ⟨b, by simp, near⟩, by simpa using own⟩
    obtain ⟨y, ⟨k, hk, hy⟩, retained⟩ := ih empty
    by_cases ok : sameRegion b x y
    · refine ⟨y, ⟨k, List.mem_cons_of_mem _ hk, hy⟩, ?_⟩
      exact List.forall_mem_cons.mpr ⟨ok, retained⟩
    refine ⟨_, ⟨b, by simp, near⟩, List.forall_mem_cons.mpr ⟨own, ?_⟩⟩
    intro c hc
    have old := retained c hc
    unfold sameRegion at ok old ⊢
    unfold representative
    (split <;> try split) <;> omega

def acceptsAll (tests : List (Operator × Int)) (x : Int) : Bool :=
  tests.all fun t => accepts t.1 t.2 x

theorem guard_boundary_witness (tests : List (Operator × Int)) (nonempty : tests ≠ []) (x : Int) :
    ∃ y, (∃ t ∈ tests, y ∈ [t.2 - 1, t.2, t.2 + 1]) ∧ acceptsAll tests x = acceptsAll tests y := by
  obtain ⟨y, ⟨b, hb, hy⟩, cover⟩ := boundary_cover (tests.map Prod.snd) (by simpa using nonempty) x
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
  refine ⟨y, ⟨t, ht, hy⟩, ?_⟩
  have agree : ∀ u ∈ tests, accepts u.1 u.2 x = accepts u.1 u.2 y := by
    intro u hu
    exact region_preserves_test _ _ _ _ (cover _ (List.mem_map.mpr ⟨u, hu, rfl⟩))
  apply Bool.eq_iff_iff.mpr
  simp only [acceptsAll, List.all_eq_true]
  exact ⟨fun h u hu => (agree u hu).symm.trans (h u hu), fun h u hu => (agree u hu).trans (h u hu)⟩

inductive GuardExpr (Key : Type) where
  | atom (key : Key)
  | both (left right : GuardExpr Key)
  | either (left right : GuardExpr Key)

def GuardExpr.eval {Key : Type} (truth : Key → Bool) : GuardExpr Key → Bool
  | .atom key => truth key
  | .both left right => eval truth left && eval truth right
  | .either left right => eval truth left || eval truth right

theorem guard_expr_congr {Key : Type} (expr : GuardExpr Key) (p q : Key → Bool)
    (agree : ∀ k, p k = q k) : expr.eval p = expr.eval q := by
  induction expr with
  | atom key => exact agree key
  | both a b ia ib => simp [GuardExpr.eval, ia, ib]
  | either a b ia ib => simp [GuardExpr.eval, ia, ib]

theorem pair_order_cover (a b : Int) :
    ∃ x ∈ ([0, 1] : List Int), ∃ y ∈ ([0, 1] : List Int),
      ∀ op, accepts op b a = accepts op y x := by
  by_cases lt : a < b
  · refine ⟨0, by simp, 1, by simp, ?_⟩
    intro op
    cases op <;> simp [accepts] <;> omega
  by_cases gt : a > b
  · refine ⟨1, by simp, 0, by simp, ?_⟩
    intro op
    cases op <;> simp [accepts] <;> omega
  refine ⟨0, by simp, 0, by simp, ?_⟩
  intro op
  cases op <;> simp [accepts] <;> omega

def rejectOp : Operator → Operator
  | .lt => .ge
  | .le => .gt
  | .gt => .le
  | .ge => .lt
  | .eq => .ne
  | .ne => .eq

theorem comparison_rejection (op : Operator) (bound x : Int) :
    accepts (rejectOp op) bound x = !accepts op bound x := by
  apply Bool.eq_iff_iff.mpr
  cases op <;> simp [rejectOp, accepts] <;> omega

def defaultIfNone (current fallback : Option String) : Option String :=
  match current with
  | some value => some value
  | none => fallback

theorem defaultIfNone_preserves_value (current fallback : String) :
    defaultIfNone (some current) (some fallback) = some current := by
  simp [defaultIfNone]

theorem defaultIfNone_supplies_missing_value (fallback : String) :
    defaultIfNone none (some fallback) = some fallback := by
  simp [defaultIfNone]

namespace Prefix

variable {Key : Type}

structure Test (Key : Type) where
  left : Key
  right : Key
  op : Operator

def Test.run (test : Test Key) (point : Key → Int) : Bool :=
  accepts test.op (point test.right) (point test.left)

def extend (assigned : Key → Bool) (initial suffix : Key → Int) (key : Key) : Int :=
  if assigned key then initial key else suffix key

def compatible (assigned : Key → Bool) (a b : Key → Int) (t : Test Key) : Prop :=
  if assigned t.left && assigned t.right then
    ((a t.left < a t.right ↔ b t.left < b t.right) ∧
     (a t.left > a t.right ↔ b t.left > b t.right))
  else
    (assigned t.left = true → a t.left = b t.left) ∧
    (assigned t.right = true → a t.right = b t.right)

theorem test_extension (assigned : Key → Bool) (a b suffix : Key → Int) (t : Test Key)
    (h : compatible assigned a b t) :
    t.run (extend assigned a suffix) = t.run (extend assigned b suffix) := by
  unfold compatible at h
  unfold Test.run extend
  cases hl : assigned t.left <;> cases hr : assigned t.right <;> simp [hl, hr] at h ⊢
  · rw [h]
  · rw [h]
  · cases t.op <;> simp [accepts] <;> omega

theorem guard_extension (assigned : Key → Bool) (a b suffix : Key → Int)
    {Atom : Type} (tests : Atom → Test Key) (expr : GuardExpr Atom)
    (h : ∀ atom, compatible assigned a b (tests atom)) :
    expr.eval (fun atom => (tests atom).run (extend assigned a suffix)) =
      expr.eval (fun atom => (tests atom).run (extend assigned b suffix)) := by
  apply guard_expr_congr
  intro atom
  exact test_extension assigned a b suffix _ (h atom)

theorem witness_iff (assigned : Key → Bool) {Atom : Type} (tests : Atom → Test Key)
    (expr : GuardExpr Atom) (original kept : List (Key → Int)) (suffix : Key → Int)
    (subset : ∀ b ∈ kept, b ∈ original)
    (cover : ∀ a ∈ original, ∃ b ∈ kept, ∀ k, compatible assigned a b (tests k))
    (outcome : Bool) :
    (∃ a ∈ original, expr.eval (fun k => (tests k).run (extend assigned a suffix)) = outcome) ↔
    (∃ b ∈ kept, expr.eval (fun k => (tests k).run (extend assigned b suffix)) = outcome) := by
  constructor
  · rintro ⟨a, ha, result⟩
    obtain ⟨b, hb, same⟩ := cover a ha
    exact ⟨b, hb, (guard_extension assigned a b suffix tests expr same).symm.trans result⟩
  · rintro ⟨b, hb, result⟩
    exact ⟨b, subset b hb, result⟩

end Prefix

def uniqueAvailable (occupied : List Int) (value : Int) : Bool :=
  !(occupied.contains value)

theorem unique_duplicate_rejected (occupied : List Int) (value : Int)
    (seen : value ∈ occupied) :
    uniqueAvailable occupied value = false := by
  simp [uniqueAvailable, seen]

theorem unique_fresh_accepted (occupied : List Int) (value : Int)
    (fresh : value ∉ occupied) :
    uniqueAvailable occupied value = true := by
  simp [uniqueAvailable, fresh]

theorem unique_nil_not_occupied (occupied : List Int) :
    uniqueAvailable occupied 0 = !(occupied.contains 0) := by
  simp [uniqueAvailable]

def conditionalUniqueAvailable (isUnless : Bool) (conditions : List Bool) (occupied : List Int) (value : Int) : Bool :=
  !conditionalListApplies isUnless conditions || uniqueAvailable occupied value

theorem if_all_conditions_reject_duplicate (conditions : List Bool) (value : Int)
    (active : conditions.all id = true) :
    conditionalUniqueAvailable false conditions [value] value = false := by
  simp [conditionalUniqueAvailable, conditionalListApplies, active, uniqueAvailable]

theorem if_failed_condition_allows_duplicate (conditions : List Bool) (value : Int)
    (inactive : conditions.all id = false) :
    conditionalUniqueAvailable false conditions [value] value = true := by
  simp [conditionalUniqueAvailable, conditionalListApplies, inactive]

theorem unless_all_conditions_reject_duplicate (conditions : List Bool) (value : Int)
    (active : conditions.any id = false) :
    conditionalUniqueAvailable true conditions [value] value = false := by
  simp [conditionalUniqueAvailable, conditionalListApplies, active, uniqueAvailable]

theorem unless_failed_condition_allows_duplicate (conditions : List Bool) (value : Int)
    (inactive : conditions.any id = true) :
    conditionalUniqueAvailable true conditions [value] value = true := by
  simp [conditionalUniqueAvailable, conditionalListApplies, inactive]

#print axioms if_all_conditions_reject_duplicate
#print axioms if_failed_condition_allows_duplicate
#print axioms unless_all_conditions_reject_duplicate
#print axioms unless_failed_condition_allows_duplicate

structure NumericalitySpec where
  allowNil : Bool
  greaterThan : Option Int := none
  greaterThanOrEqualTo : Option Int := none
  lessThan : Option Int := none
  lessThanOrEqualTo : Option Int := none
  otherThan : Option Int := none
  deriving Repr, BEq, DecidableEq

def acceptsNumericality (spec : NumericalitySpec) : Option Int → Bool
  | none => spec.allowNil
  | some v =>
    spec.greaterThan.all (fun b => decide (v > b)) &&
    spec.greaterThanOrEqualTo.all (fun b => decide (v ≥ b)) &&
    spec.lessThan.all (fun b => decide (v < b)) &&
    spec.lessThanOrEqualTo.all (fun b => decide (v ≤ b)) &&
    spec.otherThan.all (fun b => decide (v ≠ b))

theorem allow_nil_accepts_none (spec : NumericalitySpec) (h : spec.allowNil = true) :
    acceptsNumericality spec none = true := by
  simp [acceptsNumericality, h]

theorem disallow_nil_rejects_none (spec : NumericalitySpec) (h : spec.allowNil = false) :
    acceptsNumericality spec none = false := by
  simp [acceptsNumericality, h]

theorem other_than_rejects_excluded (spec : NumericalitySpec) (target : Int)
    (h : spec.otherThan = some target) :
    acceptsNumericality spec (some target) = false := by
  simp [acceptsNumericality, h]

theorem other_than_only_accepts_distinct (allowNil : Bool) (target v : Int) (hne : v ≠ target) :
    acceptsNumericality { allowNil := allowNil, otherThan := some target } (some v) = true := by
  simp [acceptsNumericality, hne]

theorem greater_than_bound_enforced (spec : NumericalitySpec) (b v : Int)
    (h : spec.greaterThan = some b) (hle : v ≤ b) :
    acceptsNumericality spec (some v) = false := by
  have hgt : decide (v > b) = false := by
    simp only [decide_eq_false_iff_not]
    omega
  simp [acceptsNumericality, h, hgt]

/-- ASCII-only lowercase conversion; this models ASCII whitespace/case normalization,
not full Unicode case-folding. -/
def asciiLowerChar (c : Char) : Char :=
  if 'A' ≤ c ∧ c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- ASCII-only uppercase conversion; this models ASCII whitespace/case normalization,
not full Unicode case-folding. -/
def asciiUpperChar (c : Char) : Char :=
  if 'a' ≤ c ∧ c ≤ 'z' then Char.ofNat (c.toNat - 32) else c

/-- ASCII whitespace predicate; this models ASCII whitespace normalization, not full
Unicode whitespace handling. -/
def isAsciiSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

def stripLeftChars : List Char → List Char
  | [] => []
  | c :: cs => if isAsciiSpace c then stripLeftChars cs else c :: cs

def stripRightChars (cs : List Char) : List Char :=
  (stripLeftChars cs.reverse).reverse

/-- ASCII whitespace `strip` model over character lists; this models ASCII whitespace/case
normalization, not full Unicode case-folding. -/
def stripChars (cs : List Char) : List Char :=
  (stripLeftChars (stripLeftChars cs).reverse).reverse

private theorem char_le_iff_toNat_le (a b : Char) : a ≤ b ↔ a.toNat ≤ b.toNat := by
  rw [Char.le_def, UInt32.le_iff_toNat_le]
  rfl

private theorem char_ofNat_toNat_of_lt (n : Nat) (h : n < 55296) : (Char.ofNat n).toNat = n := by
  unfold Char.ofNat
  rw [dite_eq_left (Or.inl h)]
  unfold Char.ofNatAux Char.toNat
  simp

theorem asciiLowerChar_idempotent (c : Char) :
    asciiLowerChar (asciiLowerChar c) = asciiLowerChar c := by
  unfold asciiLowerChar
  by_cases h : 'A' ≤ c ∧ c ≤ 'Z'
  · have hle : c.toNat ≤ 90 := by
      have := (char_le_iff_toNat_le c 'Z').mp h.2
      simpa using this
    have hge : 65 ≤ c.toNat := by
      have := (char_le_iff_toNat_le 'A' c).mp h.1
      simpa using this
    have hvalid : c.toNat + 32 < 55296 := by omega
    have hto : (Char.ofNat (c.toNat + 32)).toNat = c.toNat + 32 :=
      char_ofNat_toNat_of_lt _ hvalid
    have hneg : ¬ ('A' ≤ Char.ofNat (c.toNat + 32) ∧
        Char.ofNat (c.toNat + 32) ≤ 'Z') := by
      intro hc
      have hZ : (Char.ofNat (c.toNat + 32)).toNat ≤ 90 := by
        have := (char_le_iff_toNat_le _ 'Z').mp hc.2
        simpa using this
      omega
    simp [h, hneg]
  · simp [h]

theorem asciiUpperChar_idempotent (c : Char) :
    asciiUpperChar (asciiUpperChar c) = asciiUpperChar c := by
  unfold asciiUpperChar
  by_cases h : 'a' ≤ c ∧ c ≤ 'z'
  · have hle : c.toNat ≤ 122 := by
      have := (char_le_iff_toNat_le c 'z').mp h.2
      simpa using this
    have hge : 97 ≤ c.toNat := by
      have := (char_le_iff_toNat_le 'a' c).mp h.1
      simpa using this
    have hvalid : c.toNat - 32 < 55296 := by omega
    have hto : (Char.ofNat (c.toNat - 32)).toNat = c.toNat - 32 :=
      char_ofNat_toNat_of_lt _ hvalid
    have hneg : ¬ ('a' ≤ Char.ofNat (c.toNat - 32) ∧
        Char.ofNat (c.toNat - 32) ≤ 'z') := by
      intro hc
      have ha : 97 ≤ (Char.ofNat (c.toNat - 32)).toNat := by
        have := (char_le_iff_toNat_le 'a' _).mp hc.1
        simpa using this
      omega
    simp [h, hneg]
  · simp [h]

theorem asciiDowncaseChars_idempotent (cs : List Char) :
    (cs.map asciiLowerChar).map asciiLowerChar = cs.map asciiLowerChar := by
  simp [List.map_map, Function.comp_def, asciiLowerChar_idempotent]

theorem asciiUpcaseChars_idempotent (cs : List Char) :
    (cs.map asciiUpperChar).map asciiUpperChar = cs.map asciiUpperChar := by
  simp [List.map_map, Function.comp_def, asciiUpperChar_idempotent]

theorem stripLeftChars_idempotent (cs : List Char) :
    stripLeftChars (stripLeftChars cs) = stripLeftChars cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    by_cases hsp : isAsciiSpace c = true
    · have hcs : stripLeftChars (c :: cs) = stripLeftChars cs := by
        simp [stripLeftChars, hsp]
      calc
        stripLeftChars (stripLeftChars (c :: cs)) = stripLeftChars (stripLeftChars cs) := by
          rw [hcs]
        _ = stripLeftChars cs := ih
        _ = stripLeftChars (c :: cs) := hcs.symm
    · have hfalse : isAsciiSpace c = false := by
        cases hh : isAsciiSpace c <;> simp_all
      have hcs : stripLeftChars (c :: cs) = c :: cs := by
        simp [stripLeftChars, hfalse]
      rw [hcs, hcs]

private theorem stripLeftChars_empty_or_nonSpace_head (cs : List Char) :
    stripLeftChars cs = [] ∨
      ∃ c rest, stripLeftChars cs = c :: rest ∧ isAsciiSpace c = false := by
  induction cs with
  | nil => left; rfl
  | cons c cs ih =>
    by_cases hsp : isAsciiSpace c = true
    · have hcs : stripLeftChars (c :: cs) = stripLeftChars cs := by
        simp [stripLeftChars, hsp]
      rcases ih with hempty | ⟨head, rest, heq, hns⟩
      · left
        rw [hcs]
        exact hempty
      · right
        refine ⟨head, rest, ?_, hns⟩
        rw [hcs]
        exact heq
    · have hfalse : isAsciiSpace c = false := by
        cases hh : isAsciiSpace c <;> simp_all
      have hcs : stripLeftChars (c :: cs) = c :: cs := by
        simp [stripLeftChars, hfalse]
      right
      exact ⟨c, cs, hcs, hfalse⟩

private theorem stripLeftChars_append_nonSpace_last (pre : List Char) (c : Char)
    (hns : isAsciiSpace c = false) :
    ∃ head, stripLeftChars (pre ++ [c]) = head ++ [c] := by
  induction pre with
  | nil => exact ⟨[], by simp [stripLeftChars, hns]⟩
  | cons a pre ih =>
    by_cases ha : isAsciiSpace a = true
    · rcases ih with ⟨head, hhead⟩
      refine ⟨head, ?_⟩
      have hpre : stripLeftChars (a :: (pre ++ [c])) = stripLeftChars (pre ++ [c]) := by
        simp [stripLeftChars, ha]
      simpa [List.cons_append] using hpre.trans hhead
    · have hfalse : isAsciiSpace a = false := by
        cases hh : isAsciiSpace a <;> simp_all
      refine ⟨a :: pre, ?_⟩
      simp [stripLeftChars, hfalse]

private theorem stripRightChars_idempotent (cs : List Char) :
    stripRightChars (stripRightChars cs) = stripRightChars cs := by
  unfold stripRightChars
  rw [List.reverse_reverse, stripLeftChars_idempotent]

private theorem stripChars_eq_stripRightChars (cs : List Char) :
    stripChars cs = stripRightChars (stripLeftChars cs) := rfl

private theorem stripChars_empty_or_nonSpace_head (cs : List Char) :
    stripChars cs = [] ∨
      ∃ c rest, stripChars cs = c :: rest ∧ isAsciiSpace c = false := by
  rcases stripLeftChars_empty_or_nonSpace_head cs with hempty | ⟨c, rest, heq, hns⟩
  · left
    unfold stripChars
    simp [hempty, stripLeftChars]
  · obtain ⟨head, hhead⟩ :=
      stripLeftChars_append_nonSpace_last rest.reverse c hns
    right
    refine ⟨c, head.reverse, ?_, hns⟩
    unfold stripChars
    rw [heq]
    simp only [List.reverse_cons]
    rw [hhead]
    simp

theorem stripChars_idempotent (cs : List Char) :
    stripChars (stripChars cs) = stripChars cs := by
  have hfix : stripLeftChars (stripChars cs) = stripChars cs := by
    rcases stripChars_empty_or_nonSpace_head cs with hempty | ⟨c, rest, heq, hns⟩
    · simp [hempty, stripLeftChars]
    · rw [heq]
      simp [stripLeftChars, hns]
  calc
    stripChars (stripChars cs) = stripRightChars (stripLeftChars (stripChars cs)) :=
      stripChars_eq_stripRightChars _
    _ = stripRightChars (stripChars cs) := by rw [hfix]
    _ = stripRightChars (stripRightChars (stripLeftChars cs)) :=
      congrArg stripRightChars (stripChars_eq_stripRightChars cs).symm
    _ = stripRightChars (stripLeftChars cs) := stripRightChars_idempotent _
    _ = stripChars cs := (stripChars_eq_stripRightChars cs).symm

inductive DependentPolicy where
  | destroy
  | restrictWithError
  deriving Repr, BEq, DecidableEq

structure AssocState where
  parentIds : List Nat
  childOwnerIds : List Nat
  deriving Repr, BEq, DecidableEq

structure DeleteOutcome where
  accepted : Bool
  state : AssocState
  deriving Repr, BEq, DecidableEq

def applyParentDelete (policy : DependentPolicy) (st : AssocState) (pid : Nat) : DeleteOutcome :=
  let hasChildren := st.childOwnerIds.contains pid
  match policy with
  | .destroy =>
    { accepted := true,
      state := { parentIds := st.parentIds.filter (· != pid),
                 childOwnerIds := st.childOwnerIds.filter (· != pid) } }
  | .restrictWithError =>
    if hasChildren then
      { accepted := false, state := st }
    else
      { accepted := true,
        state := { parentIds := st.parentIds.filter (· != pid),
                   childOwnerIds := st.childOwnerIds } }

theorem dependent_destroy_accepts_and_removes_children (st : AssocState) (pid : Nat) :
    (applyParentDelete .destroy st pid).accepted = true ∧
      pid ∉ (applyParentDelete .destroy st pid).state.parentIds ∧
      pid ∉ (applyParentDelete .destroy st pid).state.childOwnerIds := by
  simp [applyParentDelete, List.mem_filter]

theorem restrict_with_error_rejects_and_preserves_state (st : AssocState) (pid : Nat)
    (h : pid ∈ st.childOwnerIds) :
    applyParentDelete .restrictWithError st pid = { accepted := false, state := st } := by
  have hc : st.childOwnerIds.contains pid = true := List.contains_iff_mem.mpr h
  unfold applyParentDelete
  simp only [hc, ite_true]

theorem restrict_with_error_accepts_without_children (st : AssocState) (pid : Nat)
    (h : pid ∉ st.childOwnerIds) :
    (applyParentDelete .restrictWithError st pid).accepted = true ∧
      pid ∉ (applyParentDelete .restrictWithError st pid).state.parentIds := by
  have hc : st.childOwnerIds.contains pid = false := by
    cases hb : st.childOwnerIds.contains pid with
    | false => rfl
    | true => exact False.elim (h (List.contains_iff_mem.mp hb))
  unfold applyParentDelete
  simp only [hc]
  constructor
  · rfl
  · simp [List.mem_filter]

#print axioms allow_nil_accepts_none
#print axioms disallow_nil_rejects_none
#print axioms other_than_rejects_excluded
#print axioms other_than_only_accepts_distinct
#print axioms greater_than_bound_enforced
#print axioms asciiLowerChar_idempotent
#print axioms asciiUpperChar_idempotent
#print axioms asciiDowncaseChars_idempotent
#print axioms asciiUpcaseChars_idempotent
#print axioms stripLeftChars_idempotent
#print axioms stripChars_idempotent
#print axioms dependent_destroy_accepts_and_removes_children
#print axioms restrict_with_error_rejects_and_preserves_state
#print axioms restrict_with_error_accepts_without_children

inductive NullableDependentPolicy where
  | destroy
  | deleteAll
  | restrictWithError
  | nullify
  deriving Repr, BEq, DecidableEq

structure NullableAssocState where
  parentIds : List Nat
  childOwnerIds : List (Option Nat)
  deriving Repr, BEq, DecidableEq

structure NullableDeleteOutcome where
  accepted : Bool
  state : NullableAssocState
  deriving Repr, BEq, DecidableEq

def applyParentDeleteNullable (policy : NullableDependentPolicy)
    (st : NullableAssocState) (pid : Nat) : NullableDeleteOutcome :=
  let hasChildren := st.childOwnerIds.contains (some pid)
  match policy with
  | .destroy | .deleteAll =>
    { accepted := true,
      state := { parentIds := st.parentIds.filter (· != pid),
                 childOwnerIds := st.childOwnerIds.filter (· != some pid) } }
  | .restrictWithError =>
    if hasChildren then
      { accepted := false, state := st }
    else
      { accepted := true,
        state := { parentIds := st.parentIds.filter (· != pid),
                   childOwnerIds := st.childOwnerIds } }
  | .nullify =>
    { accepted := true,
      state := { parentIds := st.parentIds.filter (· != pid),
                 childOwnerIds := st.childOwnerIds.map (fun owner => if owner == some pid then none else owner) } }

theorem dependent_nullify_accepts_and_nullifies_children
    (st : NullableAssocState) (pid : Nat) :
    let out := applyParentDeleteNullable .nullify st pid
    out.accepted = true ∧
      pid ∉ out.state.parentIds ∧
      (some pid) ∉ out.state.childOwnerIds ∧
      out.state.childOwnerIds.length = st.childOwnerIds.length := by
  have hnever : ∀ owner : Option Nat,
      (if owner == some pid then none else owner) ≠ some pid := by
    intro owner
    by_cases h : owner = some pid
    · rw [h]
      simp
    · have hbeq : (owner == some pid) = false := beq_eq_false_iff_ne.mpr h
      simp [hbeq]
      exact h
  simp only [applyParentDeleteNullable]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · simp [List.mem_filter]
  · rw [List.mem_map]
    rintro ⟨owner, _howner, hEq⟩
    exact hnever owner hEq
  · simp

theorem dependent_nullify_preserves_other_children
    (st : NullableAssocState) (pid other : Nat) (hne : other ≠ pid) :
    let out := applyParentDeleteNullable .nullify st pid
    (some other ∈ out.state.childOwnerIds) ↔ (some other ∈ st.childOwnerIds) := by
  have hmap : ∀ owner : Option Nat,
      ((if owner == some pid then none else owner) = some other) ↔
        (owner = some other) := by
    intro owner
    by_cases h : owner = some pid
    · rw [h]
      have hne' : pid ≠ other := fun h' => hne h'.symm
      simp [hne']
    · have hbeq : (owner == some pid) = false := beq_eq_false_iff_ne.mpr h
      simp [hbeq]
  simp only [applyParentDeleteNullable]
  simp only [List.mem_map]
  constructor
  · rintro ⟨owner, howner, hEq⟩
    have heq : owner = some other := (hmap owner).mp hEq
    rw [heq] at howner
    exact howner
  · intro hmem
    exact ⟨some other, hmem, (hmap (some other)).mpr rfl⟩

theorem dependent_delete_all_accepts_and_removes_children
    (st : NullableAssocState) (pid : Nat) :
    let out := applyParentDeleteNullable .deleteAll st pid
    out.accepted = true ∧
      pid ∉ out.state.parentIds ∧
      (some pid) ∉ out.state.childOwnerIds := by
  simp [applyParentDeleteNullable, List.mem_filter]

theorem dependent_nullable_restrict_rejects_with_children
    (st : NullableAssocState) (pid : Nat)
    (h : some pid ∈ st.childOwnerIds) :
    applyParentDeleteNullable .restrictWithError st pid =
      { accepted := false, state := st } := by
  have hc : st.childOwnerIds.contains (some pid) = true :=
    List.contains_iff_mem.mpr h
  unfold applyParentDeleteNullable
  simp only [hc, ite_true]

structure LengthSpec where
  min? : Option Nat := none
  max? : Option Nat := none
  exact? : Option Nat := none
  allowBlank : Bool := false
  deriving Repr, BEq, DecidableEq

/-- Length validation model. `allowBlank` accepts only the empty string
(`s.length == 0`); it does not model Rails' full Unicode whitespace
blankness. -/
def acceptsLength (spec : LengthSpec) (s : String) : Bool :=
  if spec.allowBlank && s.length == 0 then true
  else
    let minOk := match spec.min? with | none => true | some m => decide (m ≤ s.length)
    let maxOk := match spec.max? with | none => true | some m => decide (s.length ≤ m)
    let exactOk := match spec.exact? with | none => true | some m => decide (s.length = m)
    minOk && maxOk && exactOk

def acceptsInclusion {α : Type} [DecidableEq α] (allowed : List α) (v : α) : Bool :=
  allowed.contains v

def acceptsExclusion {α : Type} [DecidableEq α] (forbidden : List α) (v : α) : Bool :=
  !forbidden.contains v

theorem length_min_rejects_shorter (spec : LengthSpec) (s : String) (m : Nat)
    (hblank : spec.allowBlank = false) (hmin : spec.min? = some m)
    (hshort : s.length < m) :
    acceptsLength spec s = false := by
  have hdec : decide (m ≤ s.length) = false :=
    decide_eq_false (Nat.not_le.mpr hshort)
  simp [acceptsLength, hblank, hmin, hdec]

theorem length_max_rejects_longer (spec : LengthSpec) (s : String) (m : Nat)
    (hblank : spec.allowBlank = false) (hmax : spec.max? = some m)
    (hlonger : m < s.length) :
    acceptsLength spec s = false := by
  have hdec : decide (s.length ≤ m) = false :=
    decide_eq_false (Nat.not_le.mpr hlonger)
  simp [acceptsLength, hblank, hmax, hdec]

theorem length_exact_accepts_iff (s : String) (m : Nat) :
    acceptsLength { min? := none, max? := none, exact? := some m, allowBlank := false } s = true ↔
      s.length = m := by
  simp [acceptsLength]

theorem length_allow_blank_accepts_empty (spec : LengthSpec) :
    acceptsLength { spec with allowBlank := true } "" = true := by
  simp [acceptsLength]

theorem inclusion_accepts_iff_mem {α : Type} [DecidableEq α] (allowed : List α) (v : α) :
    acceptsInclusion allowed v = true ↔ v ∈ allowed := by
  exact List.contains_iff_mem

theorem exclusion_rejects_mem {α : Type} [DecidableEq α] (forbidden : List α) (v : α)
    (h : v ∈ forbidden) :
    acceptsExclusion forbidden v = false := by
  have hc : forbidden.contains v = true := List.contains_iff_mem.mpr h
  unfold acceptsExclusion
  rw [hc]
  simp

#print axioms dependent_nullify_accepts_and_nullifies_children
#print axioms dependent_nullify_preserves_other_children
#print axioms dependent_delete_all_accepts_and_removes_children
#print axioms dependent_nullable_restrict_rejects_with_children
#print axioms length_min_rejects_shorter
#print axioms length_max_rejects_longer
#print axioms length_exact_accepts_iff
#print axioms length_allow_blank_accepts_empty
#print axioms inclusion_accepts_iff_mem
#print axioms exclusion_rejects_mem

inductive StrictDeletePolicy where
  | destroy
  | deleteAll
  | nullify
  | restrictWithError
  | restrictWithException
  deriving Repr, BEq, DecidableEq

structure StrictDeleteOutcome where
  accepted : Bool
  raised : Bool
  state : NullableAssocState
  deriving Repr, BEq, DecidableEq

def applyStrictParentDelete (policy : StrictDeletePolicy)
    (st : NullableAssocState) (pid : Nat) : StrictDeleteOutcome :=
  let hasChildren := st.childOwnerIds.contains (some pid)
  match policy with
  | .destroy | .deleteAll =>
    { accepted := true, raised := false,
      state := { parentIds := st.parentIds.filter (· != pid),
                 childOwnerIds := st.childOwnerIds.filter (· != some pid) } }
  | .nullify =>
    { accepted := true, raised := false,
      state := { parentIds := st.parentIds.filter (· != pid),
                 childOwnerIds := st.childOwnerIds.map (fun owner => if owner == some pid then none else owner) } }
  | .restrictWithError =>
    if hasChildren then
      { accepted := false, raised := false, state := st }
    else
      { accepted := true, raised := false,
        state := { parentIds := st.parentIds.filter (· != pid),
                   childOwnerIds := st.childOwnerIds } }
  | .restrictWithException =>
    if hasChildren then
      { accepted := false, raised := true, state := st }
    else
      { accepted := true, raised := false,
        state := { parentIds := st.parentIds.filter (· != pid),
                   childOwnerIds := st.childOwnerIds } }

theorem restrict_with_exception_raises_and_preserves_state
    (st : NullableAssocState) (pid : Nat)
    (h : some pid ∈ st.childOwnerIds) :
    applyStrictParentDelete .restrictWithException st pid =
      { accepted := false, raised := true, state := st } := by
  have hc : st.childOwnerIds.contains (some pid) = true :=
    List.contains_iff_mem.mpr h
  unfold applyStrictParentDelete
  simp only [hc, ite_true]

theorem restrict_with_exception_accepts_without_children
    (st : NullableAssocState) (pid : Nat)
    (h : some pid ∉ st.childOwnerIds) :
    let out := applyStrictParentDelete .restrictWithException st pid
    out.accepted = true ∧ out.raised = false ∧ pid ∉ out.state.parentIds := by
  have hc : st.childOwnerIds.contains (some pid) = false := by
    cases hb : st.childOwnerIds.contains (some pid) with
    | false => rfl
    | true => exact False.elim (h (List.contains_iff_mem.mp hb))
  unfold applyStrictParentDelete
  simp only [hc]
  refine ⟨?_, ?_, ?_⟩
  · rfl
  · rfl
  · simp [List.mem_filter]

structure HasOneState where
  parentIds : List Nat
  childOwner : Option Nat
  deriving Repr, BEq, DecidableEq

structure HasOneDeleteOutcome where
  accepted : Bool
  raised : Bool
  state : HasOneState
  deriving Repr, BEq, DecidableEq

def applyHasOneDelete (policy : StrictDeletePolicy)
    (st : HasOneState) (pid : Nat) : HasOneDeleteOutcome :=
  let hasChild := st.childOwner == some pid
  let removeParent : HasOneState :=
    { parentIds := st.parentIds.filter (· != pid), childOwner := st.childOwner }
  match policy with
  | .destroy | .deleteAll =>
    { accepted := true, raised := false,
      state := if hasChild then { removeParent with childOwner := none } else removeParent }
  | .nullify =>
    { accepted := true, raised := false,
      state := if hasChild then { removeParent with childOwner := none } else removeParent }
  | .restrictWithError =>
    if hasChild then
      { accepted := false, raised := false, state := st }
    else
      { accepted := true, raised := false, state := removeParent }
  | .restrictWithException =>
    if hasChild then
      { accepted := false, raised := true, state := st }
    else
      { accepted := true, raised := false, state := removeParent }

theorem has_one_destroy_removes_child (st : HasOneState) (pid : Nat)
    (h : st.childOwner = some pid) :
    let out := applyHasOneDelete .destroy st pid
    out.accepted = true ∧ out.raised = false ∧
      pid ∉ out.state.parentIds ∧ out.state.childOwner = none := by
  have hbeq : (st.childOwner == some pid) = true := beq_iff_eq.mpr h
  simp [applyHasOneDelete, hbeq, List.mem_filter]

theorem has_one_nullify_clears_child_fk (st : HasOneState) (pid : Nat)
    (h : st.childOwner = some pid) :
    let out := applyHasOneDelete .nullify st pid
    out.accepted = true ∧ out.raised = false ∧
      pid ∉ out.state.parentIds ∧ out.state.childOwner = none := by
  have hbeq : (st.childOwner == some pid) = true := beq_iff_eq.mpr h
  simp [applyHasOneDelete, hbeq, List.mem_filter]

#print axioms restrict_with_exception_raises_and_preserves_state
#print axioms restrict_with_exception_accepts_without_children
#print axioms has_one_destroy_removes_child
#print axioms has_one_nullify_clears_child_fk

/-- Anchored literal format validation model. This models an anchored literal
ASCII/UTF-8 prefix and/or suffix and empty-string `allowBlank`; it does not model
arbitrary regular expressions, flags, character classes, or Unicode whitespace
blankness. -/
structure AnchoredFormatSpec where
  prefix? : Option String := none
  suffix? : Option String := none
  allowBlank : Bool := false
  deriving Repr, BEq, DecidableEq

def acceptsAnchoredFormat (spec : AnchoredFormatSpec) (s : String) : Bool :=
  if spec.allowBlank && s.length == 0 then true
  else
    let preOk := match spec.prefix? with | none => true | some p => s.startsWith p
    let sufOk := match spec.suffix? with | none => true | some suf => s.endsWith suf
    preOk && sufOk

theorem format_prefix_accepts_iff (p s : String) :
    acceptsAnchoredFormat { prefix? := some p, suffix? := none, allowBlank := false } s = true ↔
      s.startsWith p = true := by
  simp [acceptsAnchoredFormat]

theorem format_suffix_accepts_iff (suf s : String) :
    acceptsAnchoredFormat { prefix? := none, suffix? := some suf, allowBlank := false } s = true ↔
      s.endsWith suf = true := by
  simp [acceptsAnchoredFormat]

theorem format_prefix_rejects_mismatch (p s : String) (h : s.startsWith p = false) :
    acceptsAnchoredFormat { prefix? := some p, suffix? := none, allowBlank := false } s = false := by
  simp [acceptsAnchoredFormat, h]

theorem format_allow_blank_accepts_empty (spec : AnchoredFormatSpec) :
    acceptsAnchoredFormat { spec with allowBlank := true } "" = true := by
  simp [acceptsAnchoredFormat]

#print axioms format_prefix_accepts_iff
#print axioms format_suffix_accepts_iff
#print axioms format_prefix_rejects_mismatch
#print axioms format_allow_blank_accepts_empty

theorem format_prefix_and_suffix_accepts_iff (p suf s : String) :
    acceptsAnchoredFormat { prefix? := some p, suffix? := some suf, allowBlank := false } s = true ↔
      s.startsWith p = true ∧ s.endsWith suf = true := by
  simp [acceptsAnchoredFormat]

/-- Exact-literal anchored format model. It models `\A<literal>\z` restricted to
literal equality and empty-string `allowBlank`; it does not model arbitrary regular
expressions, character classes, alternation, flags, or Unicode whitespace blankness. -/
def acceptsExactFormat (literal : String) (allowBlank : Bool) (s : String) : Bool :=
  if allowBlank && s.length == 0 then true else s == literal

theorem format_exact_literal_accepts_iff (literal s : String) :
    acceptsExactFormat literal false s = true ↔ s = literal := by
  simp [acceptsExactFormat]

structure ExclusionSpec (α : Type) where
  excluded : List α
  allowNil : Bool := false

/-- Restricted exclusion model over `Option α`. This is distinct from the existing
list-membership `acceptsExclusion` helper; it models only membership rejection and
`allowNil` for `none`, not arbitrary Rails validators or predicates. -/
def acceptsExclusionSpec {α : Type} [BEq α] (spec : ExclusionSpec (α := α))
    (v : Option α) : Bool :=
  match v with
  | none => spec.allowNil
  | some x => !spec.excluded.contains x

theorem has_one_restrict_with_error_rejects_with_child (st : HasOneState) (pid : Nat)
    (h : st.childOwner = some pid) :
    applyHasOneDelete .restrictWithError st pid =
      { accepted := false, raised := false, state := st } := by
  have hbeq : (st.childOwner == some pid) = true := beq_iff_eq.mpr h
  simp [applyHasOneDelete, hbeq]

theorem has_one_restrict_with_error_accepts_without_child (st : HasOneState) (pid : Nat)
    (h : st.childOwner ≠ some pid) :
    let out := applyHasOneDelete .restrictWithError st pid
    out.accepted = true ∧ out.raised = false ∧ pid ∉ out.state.parentIds := by
  have hbeq : (st.childOwner == some pid) = false := beq_eq_false_iff_ne.mpr h
  simp [applyHasOneDelete, hbeq, List.mem_filter]

theorem has_one_restrict_with_exception_raises_with_child (st : HasOneState) (pid : Nat)
    (h : st.childOwner = some pid) :
    applyHasOneDelete .restrictWithException st pid =
      { accepted := false, raised := true, state := st } := by
  have hbeq : (st.childOwner == some pid) = true := beq_iff_eq.mpr h
  simp [applyHasOneDelete, hbeq]

theorem has_one_restrict_with_exception_accepts_without_child (st : HasOneState)
    (pid : Nat) (h : st.childOwner ≠ some pid) :
    let out := applyHasOneDelete .restrictWithException st pid
    out.accepted = true ∧ out.raised = false ∧ pid ∉ out.state.parentIds := by
  have hbeq : (st.childOwner == some pid) = false := beq_eq_false_iff_ne.mpr h
  simp [applyHasOneDelete, hbeq, List.mem_filter]

theorem exclusion_rejects_member {α : Type} [BEq α] [LawfulBEq α]
    (spec : ExclusionSpec (α := α)) (x : α) (h : x ∈ spec.excluded) :
    acceptsExclusionSpec spec (some x) = false := by
  simp [acceptsExclusionSpec, h]

theorem exclusion_accepts_nonmember {α : Type} [BEq α] [LawfulBEq α]
    (spec : ExclusionSpec (α := α)) (x : α) (h : x ∉ spec.excluded) :
    acceptsExclusionSpec spec (some x) = true := by
  simp [acceptsExclusionSpec, h]

theorem exclusion_allow_nil_accepts_none {α : Type} [BEq α]
    (spec : ExclusionSpec (α := α)) (h : spec.allowNil = true) :
    acceptsExclusionSpec spec none = true := by
  simp [acceptsExclusionSpec, h]

#print axioms format_prefix_and_suffix_accepts_iff
#print axioms format_exact_literal_accepts_iff
#print axioms has_one_restrict_with_error_rejects_with_child
#print axioms has_one_restrict_with_error_accepts_without_child
#print axioms has_one_restrict_with_exception_raises_with_child
#print axioms has_one_restrict_with_exception_accepts_without_child
#print axioms exclusion_rejects_member
#print axioms exclusion_accepts_nonmember
#print axioms exclusion_allow_nil_accepts_none

end Rails.ModelValidation
