import LeanRuby.CoreToRuby.Compile
import LeanRuby.Emit.Expr
import LeanRuby.Emit.Tail
import LeanRuby.Emit.TailAndNumPrintProofs

/-! # Direct kernel theorems for total tail-analysis helpers and Core-to-Ruby tail printing

This module proves direct equational and structural theorems about the production
totalized tail-analysis helpers in `LeanRuby.Emit.Tail` (`hasAnySelfCall`,
`isTailOnlySelfRec`, `tailCallTargets`, `countVar`, `onlyReversed`,
`ownedAccumulatorParams`) and connects `LeanRuby.CoreToRuby.compileExpr` end-to-end
to `LeanRuby.Emit.printExpr` and `LeanRuby.Emit.printExprTail`. -/

namespace LeanRuby.Emit.TailAnalysis

open LeanRuby.Emit
open LeanRuby.CoreToRuby

mutual
/-- Any expression with no self calls to `fn` trivially satisfies `isTailOnlySelfRec fn`. -/
theorem hasAnySelfCall_false_implies_isTailOnlySelfRec (fn : String) (e : RExpr)
    (h : LeanRuby.Emit.hasAnySelfCall fn e = false) :
    LeanRuby.Emit.isTailOnlySelfRec fn e = true := by
  match e with
  | .lit l =>
    cases l <;> simp [LeanRuby.Emit.isTailOnlySelfRec]
  | .unreach =>
    simp [LeanRuby.Emit.isTailOnlySelfRec]
  | .var _ =>
    simp [LeanRuby.Emit.isTailOnlySelfRec]
  | .prim _ args =>
    unfold LeanRuby.Emit.hasAnySelfCall at h
    unfold LeanRuby.Emit.isTailOnlySelfRec
    simp [h]
  | .ctor _ _ args =>
    unfold LeanRuby.Emit.hasAnySelfCall at h
    unfold LeanRuby.Emit.isTailOnlySelfRec
    simp [h]
  | .proj _ recv =>
    unfold LeanRuby.Emit.hasAnySelfCall at h
    unfold LeanRuby.Emit.isTailOnlySelfRec
    simp [h]
  | .letE x rhs body =>
    unfold LeanRuby.Emit.hasAnySelfCall at h
    unfold LeanRuby.Emit.isTailOnlySelfRec
    simp only [Bool.or_eq_false_iff] at h
    split
    next => exact hasAnySelfCall_false_implies_isTailOnlySelfRec fn rhs h.1
    next => simp [h.1, hasAnySelfCall_false_implies_isTailOnlySelfRec fn body h.2]
  | .cases discr arms def? =>
    unfold LeanRuby.Emit.hasAnySelfCall at h
    unfold LeanRuby.Emit.isTailOnlySelfRec
    simp only [Bool.or_eq_false_iff] at h
    have hDiscr : LeanRuby.Emit.hasAnySelfCall fn discr = false := h.1.1
    have hArms : LeanRuby.Emit.hasAnySelfCallArms fn arms = false := h.1.2
    have hArmsOk := hasAnySelfCallArms_false_implies_isTailOnlySelfRecArms fn arms hArms
    cases def? with
    | none =>
      simp [hDiscr, hArmsOk]
    | some d =>
      have hDefOk := hasAnySelfCall_false_implies_isTailOnlySelfRec fn d h.2
      simp [hDiscr, hArmsOk, hDefOk]
  | .call _ args =>
    unfold LeanRuby.Emit.hasAnySelfCall at h
    unfold LeanRuby.Emit.isTailOnlySelfRec
    simp only [Bool.or_eq_false_iff] at h
    simp [h.2]
termination_by sizeOf e

private theorem hasAnySelfCallArms_false_implies_isTailOnlySelfRecArms (fn : String)
    (arms : List (CaseArm RExpr)) (h : LeanRuby.Emit.hasAnySelfCallArms fn arms = false) :
    LeanRuby.Emit.isTailOnlySelfRecArms fn arms = true := by
  match arms with
  | [] =>
    simp [LeanRuby.Emit.isTailOnlySelfRecArms]
  | { body, .. } :: rest =>
    unfold LeanRuby.Emit.hasAnySelfCallArms at h
    unfold LeanRuby.Emit.isTailOnlySelfRecArms
    simp only [Bool.or_eq_false_iff] at h
    simp [hasAnySelfCall_false_implies_isTailOnlySelfRec fn body h.1,
      hasAnySelfCallArms_false_implies_isTailOnlySelfRecArms fn rest h.2]
termination_by sizeOf arms
end

/-- A direct self call `.send fn args` is tail-only iff none of its arguments
contain a self call, and its sole tail-call target is `[fn]`. -/
theorem isTailOnlySelfRec_send_self_tail (fn : String) (args : List RExpr) :
    And
      (LeanRuby.Emit.isTailOnlySelfRec fn (.send fn args) =
        !LeanRuby.Emit.hasAnySelfCallList fn args)
      (And
        (LeanRuby.Emit.hasAnySelfCallList fn args = false ->
          LeanRuby.Emit.isTailOnlySelfRec fn (.send fn args) = true)
        (LeanRuby.Emit.tailCallTargets (.send fn args) = [fn])) := by
  have hTail :
      LeanRuby.Emit.isTailOnlySelfRec fn (.send fn args) =
        !LeanRuby.Emit.hasAnySelfCallList fn args := by
    unfold LeanRuby.Emit.isTailOnlySelfRec
    rfl
  refine And.intro hTail (And.intro ?_ ?_)
  next =>
    intro hNoArgs
    rw [hTail, hNoArgs]
    rfl
  next =>
    unfold LeanRuby.Emit.tailCallTargets
    rfl

/-- Wrapping an accumulator (or any variable) in `arrayReverse` is always safe
for `onlyReversed`, whereas a bare occurrence of `acc` is rejected. -/
theorem onlyReversed_arrayReverse_safe (acc x : String) :
    And
      (LeanRuby.Emit.onlyReversed acc (.prim .arrayReverse [.var x]) = true)
      (And
        (LeanRuby.Emit.onlyReversed acc (.prim .arrayReverse [.var acc]) = true)
        (LeanRuby.Emit.onlyReversed acc (.var acc) = false)) := by
  refine And.intro ?_ (And.intro ?_ ?_)
  next =>
    unfold LeanRuby.Emit.onlyReversed
    rfl
  next =>
    unfold LeanRuby.Emit.onlyReversed
    rfl
  next =>
    unfold LeanRuby.Emit.onlyReversed
    simp

/-- `countVar` returns `0` on every literal or unreachable node and
`if x == v then 1 else 0` on variables. -/
theorem countVar_lit_zero_and_var_exact (v x : String) (i : Int) (b : Bool) (s : String) :
    And
      (LeanRuby.Emit.countVar v (.litInt i) = 0)
      (And
        (LeanRuby.Emit.countVar v (.litBool b) = 0)
        (And
          (LeanRuby.Emit.countVar v (.litStr s) = 0)
          (And
            (LeanRuby.Emit.countVar v .litNil = 0)
            (And
              (LeanRuby.Emit.countVar v .raiseUnreach = 0)
              (LeanRuby.Emit.countVar v (.var x) = (if x == v then 1 else 0)))))) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  next => simp [LeanRuby.Emit.countVar, RExpr.litInt]
  next => simp [LeanRuby.Emit.countVar, RExpr.litBool]
  next => simp [LeanRuby.Emit.countVar, RExpr.litStr]
  next => simp [LeanRuby.Emit.countVar, RExpr.litNil]
  next => simp [LeanRuby.Emit.countVar, RExpr.raiseUnreach]
  next =>
    unfold LeanRuby.Emit.countVar
    rfl

/-- Canonical safe accumulator cons loop: destructures `xs`, returns `acc.reverse`
on `List.nil`, and conses `h` onto `acc` once before tail-calling `fn`. -/
def safeConsLoopMethod (fn xs acc h t consed : String) : RMethod :=
  { name := fn,
    params := [Param.mk xs (.list .int), Param.mk acc (.list .int)],
    retTy := .list .int,
    body := RExpr.caseIn (.var xs)
      [CaseArm.mk "List.nil" [] (.prim .arrayReverse [.var acc]),
       CaseArm.mk "List.cons" [h, t]
         (RExpr.localAssign consed (.prim .arrayCons [.var h, .var acc])
           (RExpr.send fn [.var t, .var consed]))]
      none }

/-- Aliased accumulator loop: passes the original `acc` directly alongside the
consed accumulator, so `acc` escapes and must NOT be treated as loop-owned. -/
def aliasedConsLoopMethod (fn xs acc h t consed : String) : RMethod :=
  { name := fn,
    params := [Param.mk xs (.list .int), Param.mk acc (.list .int)],
    retTy := .list .int,
    body := RExpr.caseIn (.var xs)
      [CaseArm.mk "List.nil" [] (.prim .arrayReverse [.var acc]),
       CaseArm.mk "List.cons" [h, t]
         (RExpr.localAssign consed (.prim .arrayCons [.var h, .var acc])
           (RExpr.send fn [.var acc, .var consed]))]
      none }

private theorem neq_of_bne {a b : String} (h : (a != b) = true) : Not (a = b) := by
  intro hEq
  subst hEq
  simp at h

/-- `ownedAccumulatorParams` detects `acc` as the sole loop-owned accumulator on
`safeConsLoopMethod` whenever parameter/local names are distinct from `acc`, and
rejects `aliasedConsLoopMethod` where `acc` is reused in the body after consing. -/
theorem ownedAccumulatorParams_detects_safe_cons_loop
    (fn xs acc h t consed : String)
    (hXsAcc : xs != acc) (hHAcc : h != acc) (hTAcc : t != acc)
    (hConsedAcc : consed != acc) (hTConsed : t != consed) :
    And
      (LeanRuby.Emit.ownedAccumulatorParams (safeConsLoopMethod fn xs acc h t consed) = [acc])
      (LeanRuby.Emit.ownedAccumulatorParams (aliasedConsLoopMethod fn xs acc h t consed) = []) := by
  have hNeXsAcc : Not (xs = acc) := neq_of_bne hXsAcc
  have hNeHAcc : Not (h = acc) := neq_of_bne hHAcc
  have hNeTAcc : Not (t = acc) := neq_of_bne hTAcc
  have hNeConsedAcc : Not (consed = acc) := neq_of_bne hConsedAcc
  have hNeTConsed : Not (t = consed) := neq_of_bne hTConsed
  have hAccXs : (acc == xs) = false := beq_false_of_ne (Ne.symm hNeXsAcc)
  have hConsedAccEq : (consed == acc) = false := beq_false_of_ne hNeConsedAcc
  have hHAccEq : (h == acc) = false := beq_false_of_ne hNeHAcc
  have hTAccEq : (t == acc) = false := beq_false_of_ne hNeTAcc
  have hTConsedEq : (t == consed) = false := beq_false_of_ne hNeTConsed
  have hAccNeH : Not (acc = h) := Ne.symm hNeHAcc
  have hAccNeT : Not (acc = t) := Ne.symm hNeTAcc
  refine And.intro ?_ ?_
  next =>
    unfold LeanRuby.Emit.ownedAccumulatorParams safeConsLoopMethod
    dsimp only [List.zipIdx, List.length_cons, List.length_nil]
    have hConsesXs :
        LeanRuby.Emit.consesOnto xs
          (RExpr.caseIn (.var xs)
            [CaseArm.mk "List.nil" [] (.prim .arrayReverse [.var acc]),
             CaseArm.mk "List.cons" [h, t]
               (RExpr.localAssign consed (.prim .arrayCons [.var h, .var acc])
                 (RExpr.send fn [.var t, .var consed]))]
            none) = false := by
      simp [LeanRuby.Emit.consesOnto, LeanRuby.Emit.consesOntoArms,
        LeanRuby.Emit.consesOntoList, RExpr.caseIn, RExpr.localAssign, RExpr.send,
        hAccXs]
    have hConsesAcc :
        LeanRuby.Emit.consesOnto acc
          (RExpr.caseIn (.var xs)
            [CaseArm.mk "List.nil" [] (.prim .arrayReverse [.var acc]),
             CaseArm.mk "List.cons" [h, t]
               (RExpr.localAssign consed (.prim .arrayCons [.var h, .var acc])
                 (RExpr.send fn [.var t, .var consed]))]
            none) = true := by
      simp [LeanRuby.Emit.consesOnto, LeanRuby.Emit.consesOntoArms,
        LeanRuby.Emit.consesOntoList, RExpr.caseIn, RExpr.localAssign, RExpr.send]
    have hOwnedAcc :
        LeanRuby.Emit.accumulatorOwned fn acc 1 2
          (RExpr.caseIn (.var xs)
            [CaseArm.mk "List.nil" [] (.prim .arrayReverse [.var acc]),
             CaseArm.mk "List.cons" [h, t]
               (RExpr.localAssign consed (.prim .arrayCons [.var h, .var acc])
                 (RExpr.send fn [.var t, .var consed]))]
            none) = true := by
      simp [LeanRuby.Emit.accumulatorOwned, LeanRuby.Emit.accumulatorOwnedArms,
        LeanRuby.Emit.onlyReversed, LeanRuby.Emit.countVar, LeanRuby.Emit.countVarList,
        LeanRuby.Emit.selfCallsPassOnly, LeanRuby.Emit.isVarNamed,
        RExpr.caseIn, RExpr.localAssign, RExpr.send,
        hXsAcc, hConsedAccEq, hHAccEq, hTAccEq, hTConsedEq, hAccNeH, hAccNeT]
    simp [hConsesXs, hConsesAcc, hOwnedAcc]
  next =>
    unfold LeanRuby.Emit.ownedAccumulatorParams aliasedConsLoopMethod
    dsimp only [List.zipIdx, List.length_cons, List.length_nil]
    have hConsesXs :
        LeanRuby.Emit.consesOnto xs
          (RExpr.caseIn (.var xs)
            [CaseArm.mk "List.nil" [] (.prim .arrayReverse [.var acc]),
             CaseArm.mk "List.cons" [h, t]
               (RExpr.localAssign consed (.prim .arrayCons [.var h, .var acc])
                 (RExpr.send fn [.var acc, .var consed]))]
            none) = false := by
      simp [LeanRuby.Emit.consesOnto, LeanRuby.Emit.consesOntoArms,
        LeanRuby.Emit.consesOntoList, RExpr.caseIn, RExpr.localAssign, RExpr.send,
        hAccXs]
    have hNotOwnedAcc :
        LeanRuby.Emit.accumulatorOwned fn acc 1 2
          (RExpr.caseIn (.var xs)
            [CaseArm.mk "List.nil" [] (.prim .arrayReverse [.var acc]),
             CaseArm.mk "List.cons" [h, t]
               (RExpr.localAssign consed (.prim .arrayCons [.var h, .var acc])
                 (RExpr.send fn [.var acc, .var consed]))]
            none) = false := by
      simp [LeanRuby.Emit.accumulatorOwned, LeanRuby.Emit.accumulatorOwnedArms,
        LeanRuby.Emit.onlyReversed, LeanRuby.Emit.countVar, LeanRuby.Emit.countVarList,
        LeanRuby.Emit.selfCallsPassOnly, LeanRuby.Emit.isVarNamed,
        RExpr.caseIn, RExpr.localAssign, RExpr.send,
        hXsAcc, hConsedAccEq, hHAccEq]
    simp [hConsesXs, hNotOwnedAcc]

/-- Core IR countdown tail loop: if `x == 0` return `acc`, else tail-call
`fn (x - 1) (acc + step)`. -/
def coreTailCountdownExpr (fn x acc : String) (step : Nat) : LeanRuby.CoreToRuby.Expr :=
  .cases (.prim .natEq [.var x, .lit (.nat 0)])
    [CaseArm.mk "Bool.true" [] (.var acc),
     CaseArm.mk "Bool.false" []
       (.call fn
         [.prim .natSub [.var x, .lit (.nat 1)],
          .prim .natAdd [.var acc, .lit (.nat step)]])]
    none

private theorem printOperand_two_zero_true (ctx : PrintCtx) (a b : RExpr) :
    LeanRuby.Emit.printOperand ctx [a, b] 0 true = LeanRuby.Emit.printExpr ctx a true := by
  rw [LeanRuby.Emit.printOperand.eq_2]
  simp

private theorem printOperand_two_one_true (ctx : PrintCtx) (a b : RExpr) :
    LeanRuby.Emit.printOperand ctx [a, b] 1 true = LeanRuby.Emit.printExpr ctx b true := by
  rw [LeanRuby.Emit.printOperand.eq_3, LeanRuby.Emit.printOperand.eq_2]
  simp

private theorem intercalate_two (sep a b : String) :
    String.intercalate sep [a, b] = a ++ sep ++ b := by
  rfl

/-- End-to-end Core-to-Ruby-printer theorem: compiling `coreTailCountdownExpr`
via `LeanRuby.CoreToRuby.compileExpr` yields a tail-only self-recursive `RExpr`,
its `natAdd` step prints via `LeanRuby.Emit.printExpr`, and the full compiled
loop prints via `LeanRuby.Emit.printExprTail` as an `if ... return ... else ... next end`
self-loop step. -/
theorem e2e_core_compile_to_ruby_printer_tail_exact
    (ctx : PrintCtx) (fn x acc rx racc : String) (step : Nat) :
    And
      (LeanRuby.Emit.isTailOnlySelfRec fn
        (LeanRuby.CoreToRuby.compileExpr (coreTailCountdownExpr fn x acc step)) = true)
      (And
        (LeanRuby.Emit.printExpr ctx
          (LeanRuby.CoreToRuby.compileExpr (.prim .natAdd [.var acc, .lit (.nat step)])) false =
            s!"{lookupLocal ctx acc} + {Int.ofNat step}")
        (LeanRuby.Emit.printExprTail ctx (LeanRuby.Emit.selfLoopStrategy fn [rx, racc])
          (LeanRuby.CoreToRuby.compileExpr (coreTailCountdownExpr fn x acc step)) =
            s!"if {lookupLocal ctx x} == 0\n{indentLines 1 s!"return {lookupLocal ctx acc}"}\nelse\n{indentLines 1 s!"{rx}, {racc} = [{lookupLocal ctx x} - 1, 0].max, {lookupLocal ctx acc} + {Int.ofNat step}\nnext"}\nend")) := by
  have hStepNonneg : Not ((step : Int) < 0) := Int.not_lt.mpr (Int.natCast_nonneg step)
  have hPrintVarX : LeanRuby.Emit.printExpr ctx (.var x) true = lookupLocal ctx x := by
    rw [LeanRuby.Emit.printExpr.eq_6]
  have hPrintVarAccTrue : LeanRuby.Emit.printExpr ctx (.var acc) true = lookupLocal ctx acc := by
    rw [LeanRuby.Emit.printExpr.eq_6]
  have hPrintVarAccFalse : LeanRuby.Emit.printExpr ctx (.var acc) false = lookupLocal ctx acc := by
    rw [LeanRuby.Emit.printExpr.eq_6]
  have hPrintZero : LeanRuby.Emit.printExpr ctx (RExpr.litInt 0) true = "0" := by
    dsimp only [RExpr.litInt]
    rw [LeanRuby.Emit.printExpr.eq_1]
    rfl
  have hPrintOne : LeanRuby.Emit.printExpr ctx (RExpr.litInt 1) true = "1" := by
    dsimp only [RExpr.litInt]
    rw [LeanRuby.Emit.printExpr.eq_1]
    rfl
  have hPrintStep :
      LeanRuby.Emit.printExpr ctx (RExpr.litInt (Int.ofNat step)) true = toString (Int.ofNat step) := by
    dsimp only [RExpr.litInt]
    rw [LeanRuby.Emit.printExpr.eq_1]
    simp [hStepNonneg]
  have hPrintAdd :
      LeanRuby.Emit.printExpr ctx (.prim .add [.var acc, RExpr.litInt (Int.ofNat step)]) false =
        s!"{lookupLocal ctx acc} + {Int.ofNat step}" := by
    rw [LeanRuby.Emit.printExpr.eq_11, printOperand_two_zero_true, printOperand_two_one_true,
      hPrintVarAccTrue, hPrintStep]
    rfl
  have hPrintSub :
      LeanRuby.Emit.printExpr ctx (.prim .maxZeroSub [.var x, RExpr.litInt 1]) false =
        s!"[{lookupLocal ctx x} - 1, 0].max" := by
    rw [LeanRuby.Emit.printExpr.eq_15, printOperand_two_zero_true, printOperand_two_one_true,
      hPrintVarX, hPrintOne]
    simp [toString, String.append_assoc]
  have hPrintEq :
      LeanRuby.Emit.printExpr ctx (.prim .eq [.var x, RExpr.litInt 0]) false =
        s!"{lookupLocal ctx x} == 0" := by
    rw [LeanRuby.Emit.printExpr.eq_27, printOperand_two_zero_true, printOperand_two_one_true,
      hPrintVarX, hPrintZero]
    simp [toString, String.append_assoc]
  have hCompileAdd :
      LeanRuby.CoreToRuby.compileExpr (.prim .natAdd [.var acc, .lit (.nat step)]) =
        Term.prim .add [.var acc, RExpr.litInt (Int.ofNat step)] := by
    rfl
  have hCompileLoop :
      LeanRuby.CoreToRuby.compileExpr (coreTailCountdownExpr fn x acc step) =
        RExpr.caseIn (.prim .eq [.var x, RExpr.litInt 0])
          [CaseArm.mk "Bool.true" [] (.var acc),
           CaseArm.mk "Bool.false" []
             (RExpr.send fn
               [.prim .maxZeroSub [.var x, RExpr.litInt 1],
                .prim .add [.var acc, RExpr.litInt (Int.ofNat step)]])]
          none := by
    rfl
  refine And.intro ?_ (And.intro ?_ ?_)
  next =>
    rw [hCompileLoop]
    simp [LeanRuby.Emit.isTailOnlySelfRec, LeanRuby.Emit.isTailOnlySelfRecArms,
      LeanRuby.Emit.hasAnySelfCall, LeanRuby.Emit.hasAnySelfCallList,
      RExpr.caseIn, RExpr.send, RExpr.litInt]
  next =>
    rw [hCompileAdd, hPrintAdd]
  next =>
    rw [hCompileLoop]
    rw [LeanRuby.Emit.TailAndNumPrint.printExprTail_caseIn_bool_if_else]
    have hDiscr :
        LeanRuby.Emit.TotalPrintExpr.caseDiscrStr ctx (.prim .eq [.var x, RExpr.litInt 0]) =
          s!"{lookupLocal ctx x} == 0" := by
      unfold LeanRuby.Emit.TotalPrintExpr.caseDiscrStr
      rw [hPrintEq]
      rfl
    have hTrueBranch :
        LeanRuby.Emit.printExprTail ctx (LeanRuby.Emit.selfLoopStrategy fn [rx, racc]) (.var acc) =
          s!"return {lookupLocal ctx acc}" := by
      have hNotSend : forall (f : String) (args : List RExpr),
          (Term.var acc : RExpr) = RExpr.send f args -> False := by
        intro f args hEq; cases hEq
      have hNotLet : forall (name : String) (rhs body : RExpr),
          (Term.var acc : RExpr) = RExpr.localAssign name rhs body -> False := by
        intro name rhs body hEq; cases hEq
      have hNotCase : forall (discr : RExpr) (arms : List (CaseArm RExpr)) (def? : Option RExpr),
          (Term.var acc : RExpr) = RExpr.caseIn discr arms def? -> False := by
        intro discr arms def? hEq; cases hEq
      rw [LeanRuby.Emit.printExprTail.eq_5 ctx (LeanRuby.Emit.selfLoopStrategy fn [rx, racc])
        (.var acc) hNotSend hNotLet hNotCase]
      dsimp only
      rw [hPrintVarAccFalse]
      rfl
    have hFalseBranch :
        LeanRuby.Emit.printExprTail ctx (LeanRuby.Emit.selfLoopStrategy fn [rx, racc])
          (RExpr.send fn
            [.prim .maxZeroSub [.var x, RExpr.litInt 1],
             .prim .add [.var acc, RExpr.litInt (Int.ofNat step)]]) =
          s!"{rx}, {racc} = [{lookupLocal ctx x} - 1, 0].max, {lookupLocal ctx acc} + {Int.ofNat step}\nnext" := by
      rw [LeanRuby.Emit.TailAndNumPrint.printExprTail_selfLoop_call_emits_next
        ctx fn [rx, racc]
        [.prim .maxZeroSub [.var x, RExpr.litInt 1], .prim .add [.var acc, RExpr.litInt (Int.ofNat step)]]
        rfl]
      simp only [List.map, LeanRuby.Emit.wrapBlockArg, LeanRuby.Emit.isBlockExpr,
        hPrintSub, hPrintAdd]
      rw [intercalate_two, intercalate_two]
      simp [toString, String.append_assoc]
      rw [<- String.append_assoc]
      rfl
    rw [hDiscr, hTrueBranch, hFalseBranch]
    simp [toString, String.append_assoc]

end LeanRuby.Emit.TailAnalysis
