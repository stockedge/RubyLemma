namespace Rails.Gen01

/-- Source-level values supported by the GEN-01.W1 equality subset. -/
inductive Value where
  | int (n : Int)
  | bool (b : Bool)
  deriving Repr, BEq, DecidableEq

/-- RSpec `eq` semantics for integer and boolean literals, including polarity. -/
def eqHolds (expected observed : Value) (positive : Bool) : Bool :=
  let same := decide (expected = observed)
  if positive then same else !same

theorem eq_positive_iff (expected observed : Value) :
    eqHolds expected observed true = true ↔ expected = observed := by
  simp [eqHolds]

theorem eq_negative_iff (expected observed : Value) :
    eqHolds expected observed false = true ↔ expected ≠ observed := by
  simp [eqHolds]

theorem inverted_expected_fails (expected observed : Value) (h : expected ≠ observed) :
    eqHolds expected observed true = false := by
  simp [eqHolds, h]

theorem observed_cannot_replace_expected (expected observed : Value) (h : expected ≠ observed) :
    eqHolds expected observed true = false ∧ eqHolds observed observed true = true := by
  simp [eqHolds, h]

/-- Conjunction of every extracted obligation, in source order. -/
def allHold (checks : List Bool) : Bool :=
  checks.all id

theorem all_hold_iff_forall (checks : List Bool) :
    allHold checks = true ↔ ∀ b ∈ checks, b = true := by
  simp [allHold]

theorem missing_obligation_not_success (checks : List Bool) (h : false ∈ checks) :
    allHold checks = false := by
  simp [allHold, h]

/-- Neutral target model used only for the worked GEN-01.W1 fixture. -/
def neutralRuleApprovable (amount : Int) : Bool :=
  decide (0 ≤ amount) && decide (amount ≤ 100000)

def neutralRuleCount (amount : Int) : Int :=
  amount + 1

def neutralRuleOk (flag : Bool) : Bool :=
  flag

/-- One generated obligation per extracted expectation (all positive). -/
def t0 : Bool := eqHolds (.bool true) (.bool (neutralRuleApprovable 0)) true
def t1 : Bool := eqHolds (.bool true) (.bool (neutralRuleApprovable 100000)) true
def t2 : Bool := eqHolds (.int 0) (.int (neutralRuleCount 1)) false
def t3 : Bool := eqHolds (.bool true) (.bool (neutralRuleOk true)) true
def t4 : Bool := eqHolds (.bool true) (.bool (neutralRuleOk false)) false
def t5 : Bool := eqHolds (.bool true) (.bool (neutralRuleOk true)) true

theorem T_0 : t0 = true := by decide
theorem T_1 : t1 = true := by decide
theorem T_2 : t2 = true := by decide
theorem T_3 : t3 = true := by decide
theorem T_4 : t4 = true := by decide
theorem T_5 : t5 = true := by decide

/-- Full conjunction over every extracted expectation; omissions are explicit. -/
def allExpectations : Bool := allHold [t0, t1, t2, t3, t4, t5]

theorem all_expectations : allExpectations = true := by decide

theorem missing_obligation_is_not_success : allHold [t0, t1, false] = false := by decide

#print axioms T_0
#print axioms T_1
#print axioms T_2
#print axioms T_3
#print axioms T_4
#print axioms T_5
#print axioms all_expectations

end Rails.Gen01
