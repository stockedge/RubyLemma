import LeanRuby.Emit.Expr
import LeanRuby.Emit.PrinterSoundness

/-! # Direct kernel theorems for the total expression printer

This module proves direct equational theorems about the production
`LeanRuby.Emit.printExpr` and `LeanRuby.Emit.exprMentionsVar` definitions.
The statements use standard Lean 4 syntax and the real production definitions
(no shadow copies). All theorems are kernel checked without additional
assumptions. -/

namespace LeanRuby.Emit.TotalPrintExpr

open LeanRuby.Emit
open LeanRuby.CoreToRuby

/-- Discriminant text used by `case ... in` printing, including the block wrapper
for block-shaped discriminants. -/
def caseDiscrStr (ctx : PrintCtx) (discr : RExpr) : String :=
  let raw := LeanRuby.Emit.printExpr ctx discr false
  if isBlockExpr discr then s!"begin\n{indentLines 1 raw}\nend" else raw

/-- Non-negative integer literals print exactly as `toString`, and negative
integer literals print parenthesized when parentheses are requested. -/
theorem printExpr_litInt_nonneg_exact (ctx : PrintCtx) (i : Int) (needParens : Bool) :
    ((¬ (i < 0)) -> LeanRuby.Emit.printExpr ctx (.litInt i) needParens = toString i) ∧
    ((i < 0) -> LeanRuby.Emit.printExpr ctx (.litInt i) true = s!"({i})") := by
  constructor
  · intro h
    dsimp only [RExpr.litInt]
    rw [LeanRuby.Emit.printExpr.eq_1]
    simp [h]
  · intro h
    dsimp only [RExpr.litInt]
    rw [LeanRuby.Emit.printExpr.eq_1]
    simp [h]

/-- Boolean literals print as Ruby `true` / `false` regardless of parentheses. -/
theorem printExpr_litBool_exact (ctx : PrintCtx) (b : Bool) (needParens : Bool) :
    LeanRuby.Emit.printExpr ctx (.litBool b) needParens =
      (if b then "true" else "false") := by
  dsimp only [RExpr.litBool]
  rw [LeanRuby.Emit.printExpr.eq_2]

/-- String literals are escaped by `escapeRubyStr` regardless of parentheses. -/
theorem printExpr_litStr_exact (ctx : PrintCtx) (s : String) (needParens : Bool) :
    LeanRuby.Emit.printExpr ctx (.litStr s) needParens = escapeRubyStr s := by
  dsimp only [RExpr.litStr]
  rw [LeanRuby.Emit.printExpr.eq_3]

/-- Variable printing resolves through `lookupLocal`, regardless of parentheses. -/
theorem printExpr_var_exact (ctx : PrintCtx) (x : String) (needParens : Bool) :
    LeanRuby.Emit.printExpr ctx (.var x) needParens = lookupLocal ctx x := by
  rw [LeanRuby.Emit.printExpr.eq_6]

/-- Exact equations for the three binary integer arithmetic primitives: each
operand is printed with parentheses requested and the whole expression is
wrapped iff `needParens` is true. -/
theorem printExpr_prim_binop_exact (ctx : PrintCtx) (a b : RExpr) (needParens : Bool) :
    LeanRuby.Emit.printExpr ctx (.prim .add [a, b]) needParens =
      (if needParens
        then s!"({LeanRuby.Emit.printExpr ctx a true} + {LeanRuby.Emit.printExpr ctx b true})"
        else s!"{LeanRuby.Emit.printExpr ctx a true} + {LeanRuby.Emit.printExpr ctx b true}") ∧
    LeanRuby.Emit.printExpr ctx (.prim .sub [a, b]) needParens =
      (if needParens
        then s!"({LeanRuby.Emit.printExpr ctx a true} - {LeanRuby.Emit.printExpr ctx b true})"
        else s!"{LeanRuby.Emit.printExpr ctx a true} - {LeanRuby.Emit.printExpr ctx b true}") ∧
    LeanRuby.Emit.printExpr ctx (.prim .mul [a, b]) needParens =
      (if needParens
        then s!"({LeanRuby.Emit.printExpr ctx a true} * {LeanRuby.Emit.printExpr ctx b true})"
        else s!"{LeanRuby.Emit.printExpr ctx a true} * {LeanRuby.Emit.printExpr ctx b true}") := by
  have hOperand0 :
      LeanRuby.Emit.printOperand ctx [a, b] 0 true =
        LeanRuby.Emit.printExpr ctx a true := by
    rw [LeanRuby.Emit.printOperand.eq_2]
    simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
  have hOperand1 :
      LeanRuby.Emit.printOperand ctx [a, b] 1 true =
        LeanRuby.Emit.printExpr ctx b true := by
    rw [LeanRuby.Emit.printOperand.eq_3]
    rw [LeanRuby.Emit.printOperand.eq_2]
    simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
  refine ⟨?_, ?_, ?_⟩
  · rw [LeanRuby.Emit.printExpr.eq_11, hOperand0, hOperand1]
    cases needParens
    · rfl
    · dsimp only
      simp only [ite_true, toString, String.append_assoc]
  · rw [LeanRuby.Emit.printExpr.eq_12, hOperand0, hOperand1]
    cases needParens
    · rfl
    · dsimp only
      simp only [ite_true, toString, String.append_assoc]
  · rw [LeanRuby.Emit.printExpr.eq_13, hOperand0, hOperand1]
    cases needParens
    · rfl
    · dsimp only
      simp only [ite_true, toString, String.append_assoc]

/-- Under a matching local environment, `printExpr` with parentheses requested
agrees with `printPureExpr` on pure scalar expressions. -/
theorem printExpr_agrees_printPureExpr (ctx : PrintCtx)
    (hlenv : forall x, lookupLocal ctx x = x) (e : PureExpr) :
    LeanRuby.Emit.printExpr ctx (toRExpr e) true = printPureExpr e := by
  have hOperand0 : forall (a b : RExpr),
      LeanRuby.Emit.printOperand ctx [a, b] 0 true =
        LeanRuby.Emit.printExpr ctx a true := by
    intro a b
    rw [LeanRuby.Emit.printOperand.eq_2]
    simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
  have hOperand1 : forall (a b : RExpr),
      LeanRuby.Emit.printOperand ctx [a, b] 1 true =
        LeanRuby.Emit.printExpr ctx b true := by
    intro a b
    rw [LeanRuby.Emit.printOperand.eq_3]
    rw [LeanRuby.Emit.printOperand.eq_2]
    simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
  induction e with
  | litInt n =>
    dsimp only [toRExpr, RExpr.litInt]
    rw [LeanRuby.Emit.printExpr.eq_1]
    simp only [PureExpr.printPureExpr]
    by_cases h : n < 0 <;> simp [h, toString]
  | litBool b =>
    dsimp only [toRExpr, RExpr.litBool]
    rw [LeanRuby.Emit.printExpr.eq_2]
    cases b <;> simp [PureExpr.printPureExpr]
  | var x =>
    dsimp only [toRExpr]
    rw [LeanRuby.Emit.printExpr.eq_6]
    simp [hlenv x, PureExpr.printPureExpr]
  | add a b iha ihb =>
    dsimp only [toRExpr]
    rw [LeanRuby.Emit.printExpr.eq_11, hOperand0, hOperand1, iha, ihb]
    cases a <;> cases b <;>
      try (rw [String.append_assoc]; rfl)
    all_goals rfl
  | sub a b iha ihb =>
    dsimp only [toRExpr]
    rw [LeanRuby.Emit.printExpr.eq_12, hOperand0, hOperand1, iha, ihb]
    simp only [PureExpr.printPureExpr]
    rw [String.append_assoc]
    rfl
  | mul a b iha ihb =>
    dsimp only [toRExpr]
    rw [LeanRuby.Emit.printExpr.eq_13, hOperand0, hOperand1, iha, ihb]
    simp only [PureExpr.printPureExpr]
    rw [String.append_assoc]
    rfl
  | lt a b iha ihb =>
    dsimp only [toRExpr]
    rw [LeanRuby.Emit.printExpr.eq_26, hOperand0, hOperand1, iha, ihb]
    simp only [PureExpr.printPureExpr]
    rw [String.append_assoc]
    rfl
  | le a b iha ihb =>
    dsimp only [toRExpr]
    rw [LeanRuby.Emit.printExpr.eq_25, hOperand0, hOperand1, iha, ihb]
    simp only [PureExpr.printPureExpr]
    rw [String.append_assoc]
    rfl
  | eq a b iha ihb =>
    dsimp only [toRExpr]
    rw [LeanRuby.Emit.printExpr.eq_27, hOperand0, hOperand1, iha, ihb]
    simp only [PureExpr.printPureExpr]
    rw [String.append_assoc]
    rfl
  | boolNot a iha =>
    dsimp only [toRExpr]
    have hOp :
        LeanRuby.Emit.printOperand ctx [toRExpr a] 0 true =
          LeanRuby.Emit.printExpr ctx (toRExpr a) true := by
      rw [LeanRuby.Emit.printOperand.eq_2]
      simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
    rw [LeanRuby.Emit.printExpr.eq_28, hOp, iha]
    simp only [PureExpr.printPureExpr]
    rw [String.append_assoc]
    rfl

/-- `let x := rhs; x` is eliminated by the printer and prints exactly as `rhs`. -/
theorem printExpr_localAssign_identity_elim (ctx : PrintCtx) (name : String)
    (rhs : RExpr) (needParens : Bool) :
    LeanRuby.Emit.printExpr ctx (.localAssign name rhs (.var name)) needParens =
      LeanRuby.Emit.printExpr ctx rhs needParens := by
  dsimp only [RExpr.localAssign]
  rw [LeanRuby.Emit.printExpr.eq_52]
  simp [isVarNamed]

/-- A `Bool` case with `Bool.true` / `Bool.false` arms and no default prints
as an `if ... else ... end` expression; the requested special case is the
unparenthesized (`false`) equation. -/
theorem printExpr_caseIn_bool_if_else (ctx : PrintCtx)
    (discr tBody fBody : RExpr) (needParens : Bool) :
    (LeanRuby.Emit.printExpr ctx
        (.caseIn discr
          [⟨"Bool.true", [], tBody⟩, ⟨"Bool.false", [], fBody⟩] none) needParens =
      wrapBlockIfNeeded needParens
        (s!"if {caseDiscrStr ctx discr}\n{indentLines 1 (LeanRuby.Emit.printExpr ctx tBody false)}\nelse\n{indentLines 1 (LeanRuby.Emit.printExpr ctx fBody false)}\nend")) ∧
    (LeanRuby.Emit.printExpr ctx
        (.caseIn discr
          [⟨"Bool.true", [], tBody⟩, ⟨"Bool.false", [], fBody⟩] none) false =
      s!"if {caseDiscrStr ctx discr}\n{indentLines 1 (LeanRuby.Emit.printExpr ctx tBody false)}\nelse\n{indentLines 1 (LeanRuby.Emit.printExpr ctx fBody false)}\nend") := by
  have harms :
      LeanRuby.Emit.printBoolCaseBodies ctx
        [{ ctorName := "Bool.true", binders := [], body := tBody },
         { ctorName := "Bool.false", binders := [], body := fBody }] =
        some (LeanRuby.Emit.printExpr ctx tBody false,
          LeanRuby.Emit.printExpr ctx fBody false) := by
    rw [LeanRuby.Emit.printBoolCaseBodies.eq_1]
    simp only [beq_self_eq_true, Bool.true_and, ite_true]
  constructor
  · dsimp only [RExpr.caseIn]
    rw [LeanRuby.Emit.printExpr.eq_53, harms]
    rfl
  · dsimp only [RExpr.caseIn]
    rw [LeanRuby.Emit.printExpr.eq_53, harms]
    rfl

/-- `exprMentionsVar` on a variable is Boolean equality with that variable. -/
theorem exprMentionsVar_var_iff (v x : String) :
    LeanRuby.Emit.exprMentionsVar v (.var x) = (x == v) := by
  rw [LeanRuby.Emit.exprMentionsVar.eq_6]

/-- Binding the same name in `localAssign` shadows occurrences of that name in
the body for `exprMentionsVar`. -/
theorem exprMentionsVar_localAssign_shadow (v : String) (rhs body : RExpr) :
    LeanRuby.Emit.exprMentionsVar v (.localAssign v rhs body) =
      LeanRuby.Emit.exprMentionsVar v rhs := by
  dsimp only [RExpr.localAssign]
  rw [LeanRuby.Emit.exprMentionsVar.eq_11]
  simp [bne]

end LeanRuby.Emit.TotalPrintExpr
