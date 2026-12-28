namespace Rails.Gen02

/-- Values admitted by the single-argument GEN-02.W1 grouping slice. -/
inductive Value where
  | int (n : Int)
  | bool (b : Bool)
  deriving Repr, BEq, DecidableEq

inductive InputType where
  | int
  | bool
  deriving Repr, BEq, DecidableEq

inductive OutputType where
  | int
  | bool
  deriving Repr, BEq, DecidableEq

/-- One extracted expectation attached to a structural target group. -/
structure Claim where
  id : Nat
  input : Value
  expected : Value
  positive : Bool
  deriving Repr, BEq, DecidableEq

/-- Group key: structural target plus argument and output type. -/
structure GroupKey where
  target : String
  inputType : InputType
  outputType : OutputType
  deriving Repr, BEq, DecidableEq

/-- Conflict test on two same-group claims for the same concrete input. -/
def contradicts (out : OutputType) (a b : Claim) : Bool :=
  if a.positive && b.positive then
    decide (a.expected ≠ b.expected)
  else if a.positive != b.positive then
    decide (a.expected = b.expected)
  else
    match out with
    | .bool => decide (a.expected ≠ b.expected)
    | .int => false

theorem positive_opposites_conflict (out : OutputType) (a b : Claim)
    (ha : a.positive = true) (hb : b.positive = true) (h : a.expected ≠ b.expected) :
    contradicts out a b = true := by
  unfold contradicts
  have hc : (a.positive && b.positive) = true := by rw [ha, hb]; rfl
  rw [ite_eq_left hc]
  exact decide_eq_true h

theorem polarity_same_value_conflict (out : OutputType) (a b : Claim)
    (ha : a.positive = true) (hb : b.positive = false) (h : a.expected = b.expected) :
    contradicts out a b = true := by
  unfold contradicts
  have h1 : ¬ ((a.positive && b.positive) = true) := by
    rw [ha, hb]
    exact Bool.false_ne_true
  have h2 : (a.positive != b.positive) = true := by rw [ha, hb]; rfl
  rw [ite_eq_right h1, ite_eq_left h2]
  exact decide_eq_true h

theorem bool_double_negative_conflict (a b : Claim)
    (ha : a.positive = false) (hb : b.positive = false) (h : a.expected ≠ b.expected) :
    contradicts .bool a b = true := by
  unfold contradicts
  have h1 : ¬ ((a.positive && b.positive) = true) := by
    rw [ha, hb]
    exact Bool.false_ne_true
  have h2 : ¬ ((a.positive != b.positive) = true) := by
    rw [ha, hb]
    exact Bool.false_ne_true
  rw [ite_eq_right h1, ite_eq_right h2]
  exact decide_eq_true h

theorem int_double_negative_compatible (a b : Claim)
    (ha : a.positive = false) (hb : b.positive = false) :
    contradicts .int a b = false := by
  unfold contradicts
  have h1 : ¬ ((a.positive && b.positive) = true) := by
    rw [ha, hb]
    exact Bool.false_ne_true
  have h2 : ¬ ((a.positive != b.positive) = true) := by
    rw [ha, hb]
    exact Bool.false_ne_true
  rw [ite_eq_right h1, ite_eq_right h2]

theorem positive_duplicate_not_conflict (out : OutputType) (a b : Claim)
    (ha : a.positive = true) (hb : b.positive = true) (h : a.expected = b.expected) :
    contradicts out a b = false := by
  unfold contradicts
  have hc : (a.positive && b.positive) = true := by rw [ha, hb]; rfl
  have hn : ¬ (a.expected ≠ b.expected) := by rw [h]; intro hh; exact hh rfl
  rw [ite_eq_left hc]
  exact decide_eq_false hn

theorem polarity_distinct_compatible (out : OutputType) (a b : Claim)
    (ha : a.positive = true) (hb : b.positive = false) (h : a.expected ≠ b.expected) :
    contradicts out a b = false := by
  unfold contradicts
  have h1 : ¬ ((a.positive && b.positive) = true) := by
    rw [ha, hb]
    exact Bool.false_ne_true
  have h2 : (a.positive != b.positive) = true := by rw [ha, hb]; rfl
  rw [ite_eq_right h1, ite_eq_left h2]
  exact decide_eq_false h

/-- Worked values from the neutral conflict fixture: same target/input pair. -/
def approveTrue : Claim :=
  { id := 1, input := .int 500, expected := .bool true, positive := true }

def approveFalse : Claim :=
  { id := 2, input := .int 500, expected := .bool false, positive := true }

def leaveNegated : Claim :=
  { id := 3, input := .int 3, expected := .bool true, positive := false }

def leavePositive : Claim :=
  { id := 4, input := .int 3, expected := .bool true, positive := true }

def boolBothNegTrue : Claim :=
  { id := 5, input := .bool true, expected := .bool true, positive := false }

def boolBothNegFalse : Claim :=
  { id := 6, input := .bool true, expected := .bool false, positive := false }

theorem neutral_fixture_conflicts :
    contradicts .bool approveTrue approveFalse = true ∧
    contradicts .bool leaveNegated leavePositive = true ∧
    contradicts .bool boolBothNegTrue boolBothNegFalse = true := by
  decide

theorem same_name_different_target_key :
    ("NeutralAmountRule.approve?", InputType.int, OutputType.bool) ≠
    ("NeutralLeaveRule.approve?", InputType.int, OutputType.bool) := by
  decide

#print axioms positive_opposites_conflict
#print axioms polarity_same_value_conflict
#print axioms bool_double_negative_conflict
#print axioms int_double_negative_compatible
#print axioms positive_duplicate_not_conflict
#print axioms polarity_distinct_compatible
#print axioms neutral_fixture_conflicts
#print axioms same_name_different_target_key

end Rails.Gen02
