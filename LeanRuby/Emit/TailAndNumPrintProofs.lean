import LeanRuby.Emit.Expr
import LeanRuby.Emit.Tail
import LeanRuby.Emit.TotalPrintExprProofs

/-! # Direct kernel theorems for tail printing and remaining numeric primitives

This module proves direct equational theorems about the production
`LeanRuby.Emit.printExpr` and `LeanRuby.Emit.printExprTail` definitions.
The statements reference the real production definitions, with no shadow
printers and no additional assumptions. -/

namespace LeanRuby.Emit.TailAndNumPrint

open LeanRuby.Emit
open LeanRuby.CoreToRuby

private theorem printOperand_one_zero_true (ctx : PrintCtx) (a : RExpr) :
    printOperand ctx [a] 0 true = printExpr ctx a true := by
  rw [printOperand.eq_2]
  simp

private theorem printOperand_one_zero_false (ctx : PrintCtx) (a : RExpr) :
    printOperand ctx [a] 0 false = wrapBlockArg a (printExpr ctx a false) := by
  rw [printOperand.eq_2]
  simp [wrapBlockArg]

private theorem printOperand_two_zero_true (ctx : PrintCtx) (a b : RExpr) :
    printOperand ctx [a, b] 0 true = printExpr ctx a true := by
  rw [printOperand.eq_2]
  simp

private theorem printOperand_two_one_true (ctx : PrintCtx) (a b : RExpr) :
    printOperand ctx [a, b] 1 true = printExpr ctx b true := by
  rw [printOperand.eq_3, printOperand.eq_2]
  simp

private theorem printOperand_two_zero_false (ctx : PrintCtx) (a b : RExpr) :
    printOperand ctx [a, b] 0 false = wrapBlockArg a (printExpr ctx a false) := by
  rw [printOperand.eq_2]
  simp [wrapBlockArg]

private theorem printOperand_two_one_false (ctx : PrintCtx) (a b : RExpr) :
    printOperand ctx [a, b] 1 false = wrapBlockArg b (printExpr ctx b false) := by
  rw [printOperand.eq_3, printOperand.eq_2]
  simp [wrapBlockArg]

/-- Exact equations for the five Nat arithmetic primitives. -/
theorem printExpr_nat_div_mod_pow_exact (ctx : PrintCtx) (a b : RExpr)
    (needParens : Bool) :
    And
      (LeanRuby.Emit.printExpr ctx (.prim .natDiv [a, b]) needParens =
        s!"LeanRuntime.nat_div({wrapBlockArg a (LeanRuby.Emit.printExpr ctx a false)}, {wrapBlockArg b (LeanRuby.Emit.printExpr ctx b false)})")
      (And
        (LeanRuby.Emit.printExpr ctx (.prim .natMod [a, b]) needParens =
          s!"LeanRuntime.nat_mod({wrapBlockArg a (LeanRuby.Emit.printExpr ctx a false)}, {wrapBlockArg b (LeanRuby.Emit.printExpr ctx b false)})")
        (And
          (LeanRuby.Emit.printExpr ctx (.prim .natPow [a, b]) needParens =
            s!"LeanRuntime.nat_pow({wrapBlockArg a (LeanRuby.Emit.printExpr ctx a false)}, {wrapBlockArg b (LeanRuby.Emit.printExpr ctx b false)})")
          (And
            (LeanRuby.Emit.printExpr ctx (.prim .natShr [a, b]) needParens =
              (if needParens
                then s!"({LeanRuby.Emit.printExpr ctx a true} >> {LeanRuby.Emit.printExpr ctx b true})"
                else s!"{LeanRuby.Emit.printExpr ctx a true} >> {LeanRuby.Emit.printExpr ctx b true}"))
            (LeanRuby.Emit.printExpr ctx (.prim .natShl [a, b]) needParens =
              s!"LeanRuntime.nat_shl({wrapBlockArg a (LeanRuby.Emit.printExpr ctx a false)}, {wrapBlockArg b (LeanRuby.Emit.printExpr ctx b false)})")))) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
  next =>
    rw [LeanRuby.Emit.printExpr.eq_16, printOperand_two_zero_false,
      printOperand_two_one_false]
  next =>
    rw [LeanRuby.Emit.printExpr.eq_17, printOperand_two_zero_false,
      printOperand_two_one_false]
  next =>
    rw [LeanRuby.Emit.printExpr.eq_18, printOperand_two_zero_false,
      printOperand_two_one_false]
  next =>
    rw [LeanRuby.Emit.printExpr.eq_19, printOperand_two_zero_true,
      printOperand_two_one_true]
    cases needParens <;> simp [toString, String.append_assoc]
  next =>
    rw [LeanRuby.Emit.printExpr.eq_20, printOperand_two_zero_false,
      printOperand_two_one_false]

/-- Exact equations for the five remaining Int/max primitives. -/
theorem printExpr_int_ediv_emod_abs_max_exact (ctx : PrintCtx) (a b : RExpr)
    (needParens : Bool) :
    And
      (LeanRuby.Emit.printExpr ctx (.prim .intEdiv [a, b]) needParens =
        s!"LeanRuntime.int_ediv({wrapBlockArg a (LeanRuby.Emit.printExpr ctx a false)}, {wrapBlockArg b (LeanRuby.Emit.printExpr ctx b false)})")
      (And
        (LeanRuby.Emit.printExpr ctx (.prim .intEmod [a, b]) needParens =
          s!"LeanRuntime.int_emod({wrapBlockArg a (LeanRuby.Emit.printExpr ctx a false)}, {wrapBlockArg b (LeanRuby.Emit.printExpr ctx b false)})")
        (And
          (LeanRuby.Emit.printExpr ctx (.prim .intAbs [a]) needParens =
            s!"{LeanRuby.Emit.printExpr ctx a true}.abs")
          (And
            (LeanRuby.Emit.printExpr ctx (.prim .maxZero [a]) needParens =
              s!"[{wrapBlockArg a (LeanRuby.Emit.printExpr ctx a false)}, 0].max")
            (LeanRuby.Emit.printExpr ctx (.prim .maxZeroSub [a, b]) needParens =
              s!"[{LeanRuby.Emit.printExpr ctx a true} - {LeanRuby.Emit.printExpr ctx b true}, 0].max")))) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
  next =>
    rw [LeanRuby.Emit.printExpr.eq_21, printOperand_two_zero_false,
      printOperand_two_one_false]
  next =>
    rw [LeanRuby.Emit.printExpr.eq_22, printOperand_two_zero_false,
      printOperand_two_one_false]
  next =>
    rw [LeanRuby.Emit.printExpr.eq_23, printOperand_one_zero_true]
  next =>
    rw [LeanRuby.Emit.printExpr.eq_24, printOperand_one_zero_false]
  next =>
    rw [LeanRuby.Emit.printExpr.eq_15, printOperand_two_zero_true,
      printOperand_two_one_true]

/-- A self-loop tail call prints the parameter reassignment followed by `next`. -/
theorem printExprTail_selfLoop_call_emits_next (ctx : PrintCtx) (fn : String)
    (params : List String) (args : List RExpr)
    (hlen : args.length = params.length) :
    LeanRuby.Emit.printExprTail ctx (LeanRuby.Emit.selfLoopStrategy fn params)
        (.send fn args) =
      s!"{String.intercalate ", " params} = {String.intercalate ", " (args.map fun a => wrapBlockArg a (LeanRuby.Emit.printExpr ctx a false))}\nnext" := by
  dsimp only [RExpr.send]
  rw [LeanRuby.Emit.printExprTail.eq_1]
  dsimp only [LeanRuby.Emit.selfLoopStrategy]
  simp [hlen, toString, String.append_assoc]

/-- A trampoline tail call prints a `LeanRuntime::TailCall` return. -/
theorem printExprTail_trampoline_call_emits_tailcall (ctx : PrintCtx)
    (cycleMembers : Std.HashSet String) (fn : String) (args : List RExpr)
    (h : cycleMembers.contains fn = true) :
    LeanRuby.Emit.printExprTail ctx (LeanRuby.Emit.trampolineStrategy cycleMembers)
        (.send fn args) =
      s!"return LeanRuntime::TailCall.new(:_step_{ctx.methodNames.getD fn (methodRubyName fn)}, [{String.intercalate ", " (args.map fun a => wrapBlockArg a (LeanRuby.Emit.printExpr ctx a false))}])" := by
  dsimp only [RExpr.send]
  rw [LeanRuby.Emit.printExprTail.eq_1]
  dsimp only [LeanRuby.Emit.trampolineStrategy]
  simp [h, toString, String.append_assoc]
  rw [<- String.append_assoc]
  rfl

/-- A non-tail expression prints as a `return`, and unreachable code raises. -/
theorem printExprTail_non_tail_emits_return (ctx : PrintCtx)
    (strategy : TailStrategy) (i : Int) :
    And
      (LeanRuby.Emit.printExprTail ctx strategy (.litInt i) = "return " ++ toString i)
      (LeanRuby.Emit.printExprTail ctx strategy .raiseUnreach =
        "raise RuntimeError, \"unreachable Lean branch\"") := by
  have hLitNotCall : forall (f : String) (args : List RExpr),
      RExpr.litInt i = RExpr.send f args -> False := by
    intro f args hEq
    cases hEq
  have hLitNotLet : forall (x : String) (rhs body : RExpr),
      RExpr.litInt i = RExpr.localAssign x rhs body -> False := by
    intro x rhs body hEq
    cases hEq
  have hLitNotCase : forall (discr : RExpr) (arms : List (CaseArm RExpr))
      (def? : Option RExpr),
      RExpr.litInt i = RExpr.caseIn discr arms def? -> False := by
    intro discr arms def? hEq
    cases hEq
  have hUnreachNotCall : forall (f : String) (args : List RExpr),
      RExpr.raiseUnreach = RExpr.send f args -> False := by
    intro f args hEq
    cases hEq
  have hUnreachNotLet : forall (x : String) (rhs body : RExpr),
      RExpr.raiseUnreach = RExpr.localAssign x rhs body -> False := by
    intro x rhs body hEq
    cases hEq
  have hUnreachNotCase : forall (discr : RExpr) (arms : List (CaseArm RExpr))
      (def? : Option RExpr),
      RExpr.raiseUnreach = RExpr.caseIn discr arms def? -> False := by
    intro discr arms def? hEq
    cases hEq
  have hLitExpr : LeanRuby.Emit.printExpr ctx (.litInt i) false = toString i := by
    dsimp only [RExpr.litInt]
    rw [LeanRuby.Emit.printExpr.eq_1]
    simp
  refine And.intro ?_ ?_
  next =>
    rw [LeanRuby.Emit.printExprTail.eq_5 ctx strategy (.litInt i)
      hLitNotCall hLitNotLet hLitNotCase]
    dsimp only
    rw [hLitExpr]
    simp [LeanRuby.Emit.isBlockExpr, toString]
  next =>
    rw [LeanRuby.Emit.printExprTail.eq_5 ctx strategy .raiseUnreach
      hUnreachNotCall hUnreachNotLet hUnreachNotCase]

/-- `let name := rhs; name` is eliminated in tail position. -/
theorem printExprTail_localAssign_identity_elim (ctx : PrintCtx)
    (strategy : TailStrategy) (name : String) (rhs : RExpr) :
    LeanRuby.Emit.printExprTail ctx strategy (.localAssign name rhs (.var name)) =
      LeanRuby.Emit.printExprTail ctx strategy rhs := by
  dsimp only [RExpr.localAssign]
  rw [LeanRuby.Emit.printExprTail.eq_2]
  simp [LeanRuby.Emit.isVarNamed]

/-- A two-arm Bool case in tail position prints as `if ... else ... end`. -/
theorem printExprTail_caseIn_bool_if_else (ctx : PrintCtx)
    (strategy : TailStrategy) (discr tBody fBody : RExpr) :
    LeanRuby.Emit.printExprTail ctx strategy
        (.caseIn discr
          [CaseArm.mk "Bool.true" [] tBody, CaseArm.mk "Bool.false" [] fBody] none) =
      s!"if {LeanRuby.Emit.TotalPrintExpr.caseDiscrStr ctx discr}\n{indentLines 1 (LeanRuby.Emit.printExprTail ctx strategy tBody)}\nelse\n{indentLines 1 (LeanRuby.Emit.printExprTail ctx strategy fBody)}\nend" := by
  dsimp only [RExpr.caseIn]
  rw [LeanRuby.Emit.printExprTail.eq_3]
  have hBodies :
      LeanRuby.Emit.printBoolTailBodies ctx strategy
        [CaseArm.mk "Bool.true" [] tBody, CaseArm.mk "Bool.false" [] fBody] =
        some (LeanRuby.Emit.printExprTail ctx strategy tBody,
          LeanRuby.Emit.printExprTail ctx strategy fBody) := by
    rw [LeanRuby.Emit.printBoolTailBodies.eq_1]
    simp only [beq_self_eq_true, Bool.true_and, ite_true]
  rw [hBodies]
  simp [LeanRuby.Emit.TotalPrintExpr.caseDiscrStr, toString, String.append_assoc]

end LeanRuby.Emit.TailAndNumPrint
