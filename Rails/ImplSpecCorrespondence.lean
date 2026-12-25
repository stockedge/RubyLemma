/-
  Work 5 (#200 W-RF03.2 / W-RF03.3):
  Implementation-to-Specification Correspondence for a Pure Integer-Comparison Ruby Method.

  Proves in Lean 4:
    1. Conformance: every evaluation of the extracted PureRubyAST satisfies the specification.
    2. Uniqueness: the specification uniquely determines the return value for every integer input.
    3. Bidirectional equivalence: AST evaluation equals `y` iff `specPermits x y`.
    4. Shared-bug negative example: when both implementation and spec share the same
       off-by-one mistake (`≤ 99999`), they agree with each other yet BOTH violate the
       independent normative requirement at `x = 100000`.

  Explicit TCB / Unproved Boundary:
    Prism AST extraction from Ruby source text and CRuby interpreter execution
    are outside the Lean kernel TCB and are monitored via source SHA-256 pinning
    and differential CRuby PBT.

  Zero `sorry`, zero unapproved axioms.
-/

namespace Rails.ImplSpecCorrespondence

inductive PureRubyExpr where
  | boolLit (b : Bool)
  | geConst (c : Int)
  | leConst (c : Int)
  | andExpr (a b : PureRubyExpr)
  | orExpr (a b : PureRubyExpr)
  | iteExpr (cond tBranch fBranch : PureRubyExpr)
  deriving Repr, BEq, DecidableEq

def evalPureRuby (x : Int) : PureRubyExpr → Bool
  | .boolLit b => b
  | .geConst c => decide (x ≥ c)
  | .leConst c => decide (x ≤ c)
  | .andExpr a b => evalPureRuby x a && evalPureRuby x b
  | .orExpr a b => evalPureRuby x a || evalPureRuby x b
  | .iteExpr c t f => if evalPureRuby x c then evalPureRuby x t else evalPureRuby x f

/-- Extracted AST for `NeutralAmountApprovalRule.approvable?(amount_yen)` on Integer inputs. -/
def amountApprovalAst : PureRubyExpr :=
  .andExpr (.geConst 0) (.leConst 100000)

/-- Specification relation permitting exact boolean output for each integer input. -/
def amountApprovalSpec (x : Int) (y : Bool) : Prop :=
  y = decide (0 ≤ x ∧ x ≤ 100000)

theorem impl_conforms_to_spec (x : Int) :
    amountApprovalSpec x (evalPureRuby x amountApprovalAst) := by
  simp [amountApprovalSpec, evalPureRuby, amountApprovalAst]

theorem spec_uniquely_determines_output (x : Int) (y1 y2 : Bool)
    (h1 : amountApprovalSpec x y1) (h2 : amountApprovalSpec x y2) :
    y1 = y2 := by
  rw [h1, h2]

theorem impl_spec_bidirectional_equiv (x : Int) (y : Bool) :
    evalPureRuby x amountApprovalAst = y ↔ amountApprovalSpec x y := by
  constructor
  · intro h
    rw [← h]
    exact impl_conforms_to_spec x
  · intro h
    exact spec_uniquely_determines_output x _ y (impl_conforms_to_spec x) h

/-! ## Negative Example: Shared Bug in Both Implementation & Spec Caught by Independent Norm -/

def sharedBugAst : PureRubyExpr :=
  .andExpr (.geConst 0) (.leConst 99999)

def sharedBugSpec (x : Int) (y : Bool) : Prop :=
  y = decide (0 ≤ x ∧ x ≤ 99999)

def independentNormAt100000 (f : Int → Bool) : Prop :=
  f 100000 = true

theorem shared_bug_impl_matches_buggy_spec (x : Int) :
    sharedBugSpec x (evalPureRuby x sharedBugAst) := by
  simp [sharedBugSpec, evalPureRuby, sharedBugAst]

theorem shared_bug_caught_by_independent_norm :
    ¬ independentNormAt100000 (fun x => evalPureRuby x sharedBugAst) := by
  unfold independentNormAt100000 evalPureRuby sharedBugAst
  decide

end Rails.ImplSpecCorrespondence
