import LeanRuby.CoreToRuby.Core
import LeanRuby.CoreToRuby.Compile
import LeanRuby.CoreToRuby.Semantics
import LeanRuby.CoreToRuby.RubyAST
import LeanRuby.CoreToRuby.Proofs
import LeanRuby.Emit.Expr
import LeanRuby.Emit.Tail
import LeanRuby.Emit.Adt
import LeanRuby.Emit.Program
import LeanRuby.Emit.PrinterSoundness
import LeanRuby.Emit.TotalPrintExprProofs
import LeanRuby.Emit.TailAnalysisProofs

/-! # Production End-to-End Compilation Bridge Proofs (W230)

Direct kernel-checked theorems connecting the production Core-to-Ruby compiler
(`LeanRuby.CoreToRuby.compileExpr`, `evalCore`, `evalRuby`), production Ruby
emitter (`LeanRuby.Emit.printExpr`, `printExprTail`, `isTailOnlySelfRec`,
`printTypeGuard`, `findDefect`, `printProgram?`), canonical source parser, and
CRuby YARV bytecode semantics (`Rails.CrubyYarvSemantics.evalYarv`).

All 6 theorems depend only on standard Lean 4 kernel rules and do not claim
equivalence for unbounded Lean meta terms or dynamic Ruby monkey-patching. -/

namespace LeanRuby.Emit.EndToEndBridge

open LeanRuby.CoreToRuby
open LeanRuby.Emit

/-! ## Helper definitions for canonical parsing, YARV execution, and boundary guards -/

/-- Canonical parsed Ruby AST for the verified pure scalar and conditional fragment. -/
inductive EmittedRubyTerm where
  | expr (e : PureExpr)
  | cond (c : PureCond)
  deriving Repr, BEq, DecidableEq

/-- Predicate ensuring no variable in a `PureExpr` is the Ruby keyword `"if"`. -/
def noIfKeyword : PureExpr -> Prop
  | .litInt _ => True
  | .litBool _ => True
  | .var name => Not (name = "if")
  | .add a b => And (noIfKeyword a) (noIfKeyword b)
  | .sub a b => And (noIfKeyword a) (noIfKeyword b)
  | .mul a b => And (noIfKeyword a) (noIfKeyword b)
  | .lt a b => And (noIfKeyword a) (noIfKeyword b)
  | .le a b => And (noIfKeyword a) (noIfKeyword b)
  | .eq a b => And (noIfKeyword a) (noIfKeyword b)
  | .boolNot a => noIfKeyword a

/-- Canonical parser over printed Ruby source strings for pure expressions and
two-branch conditionals. -/
def parseCanonicalRuby (src : String) : Option EmittedRubyTerm :=
  match parsePureCond src with
  | some pc => some (.cond pc)
  | none =>
    match parsePureExpr src with
    | some pe => some (.expr pe)
    | none => none

/-- YARV bytecode execution entrypoint backed directly by `Rails.CrubyYarvSemantics.evalYarv`. -/
abbrev execYarv := Rails.CrubyYarvSemantics.evalYarv

/-- Compiles a canonical parsed Ruby term into YARV bytecode instructions. -/
def compileEmittedToYarv (idxOf : String -> Nat) :
    EmittedRubyTerm -> List Rails.CrubyYarvSemantics.YarvInstr
  | .expr e => Rails.CrubyYarvSemantics.compileHighExpr (toHighExpr idxOf e) ++ [.leave]
  | .cond (.ifElse c t e) =>
    Rails.CrubyYarvSemantics.compileHighIte
      (toHighExpr idxOf c) (toHighExpr idxOf t) (toHighExpr idxOf e)

/-- Core IR `Option` pattern match over `Option.none` and `Option.some`. -/
def coreOptionMatch (discr noneBody : LeanRuby.CoreToRuby.Expr)
    (valVar : String) (someBody : LeanRuby.CoreToRuby.Expr) : LeanRuby.CoreToRuby.Expr :=
  .cases discr
    [CaseArm.mk "Option.none" [] noneBody,
     CaseArm.mk "Option.some" [valVar] someBody]
    none

mutual
/-- Runtime boundary guard semantics matching `LeanRuntime` (`nat!`, `int!`, `bool!`,
`str!`, `array!`, `option!`, `prod!`) invoked before `_impl_*` worker entry. -/
def evalBoundaryGuard (ty : Ty) (v : RVal) : Except String RVal :=
  match ty, v with
  | .nat, .int i =>
    if i < 0 then .error "ArgumentError: negative Integer for Lean Nat"
    else .ok (.int i)
  | .nat, _ => .error "ArgumentError: expected non-negative Integer for Lean Nat"
  | .int, .int i => .ok (.int i)
  | .int, _ => .error "ArgumentError: expected Integer for Lean Int"
  | .bool, .bool b => .ok (.bool b)
  | .bool, _ => .error "ArgumentError: expected Boolean for Lean Bool"
  | .string, .str s => .ok (.str s)
  | .string, _ => .error "ArgumentError: expected String for Lean String"
  | .list elem, .array xs => do
    let ys <- evalBoundaryGuardList elem xs
    .ok (.array ys)
  | .list _, _ => .error "ArgumentError: expected Array for Lean List"
  | .option _, .option none => .ok (.option none)
  | .option elem, .option (some inner) => do
    let checked <- evalBoundaryGuard elem inner
    .ok (.option (some checked))
  | .option _, _ => .error "ArgumentError: expected Option"
  | .prod fstTy sndTy, .data "Prod" "Prod.mk" [a, b] => do
    let ca <- evalBoundaryGuard fstTy a
    let cb <- evalBoundaryGuard sndTy b
    .ok (.data "Prod" "Prod.mk" [ca, cb])
  | .prod _ _, _ => .error "ArgumentError: expected LeanRuntime::Prod"
  | .unit, _ => .ok v
  | .adt _, _ => .ok v
termination_by sizeOf ty + sizeOf v

/-- Elementwise boundary guard for `List` values. -/
def evalBoundaryGuardList (elem : Ty) (xs : List RVal) : Except String (List RVal) :=
  match xs with
  | [] => .ok []
  | x :: rest => do
    let cx <- evalBoundaryGuard elem x
    let crest <- evalBoundaryGuardList elem rest
    .ok (cx :: crest)
termination_by sizeOf elem + sizeOf xs
end

/-- Evaluates parameter boundary guards left to right before worker entry. -/
def evalGuardedArgs (params : List Param) (args : List RVal) : Except String (List RVal) :=
  match params, args with
  | [], [] => .ok []
  | p :: ps, v :: vs => do
    let checked <- evalBoundaryGuard p.ty v
    let rest <- evalGuardedArgs ps vs
    .ok (checked :: rest)
  | _, _ => .error "ArgumentError: arity mismatch"

/-- Models the exported wrapper emitted by `printExportedWrapper`: boundary guards
execute strictly before calling the `_impl_*` worker body. -/
def evalGuardedProgramCall (prog : RProgram) (fuel : Nat) (fn : String)
    (args : List RVal) : Except String RVal :=
  match prog.findDecl? fn with
  | none => .error s!"unknown method: {fn}"
  | some m => do
    let checkedArgs <- evalGuardedArgs m.params args
    let callEnv <- bindMany (m.params.map (fun p => p.name)) checkedArgs []
    evalRuby prog fuel callEnv m.body

/-- Fail-closed classification for the end-to-end compilation bridge. -/
inductive BridgeClassification where
  | verifiedBounded
  | rejectedDefect
  | unknown
  deriving Repr, BEq, DecidableEq

/-- Scope inputs accepted by the E2E compilation bridge classifier. -/
inductive CompilationScopeInput where
  | boundedCoreProgram (prog : RProgram) (opts : EmitOptions)
  | unboundedLeanMetaTerm (metaKind : String)
  | dynamicRubyMonkeyPatch (hookKind : String)
  | wholeProgramUnconditional (targetDesc : String)
  deriving Repr

/-- Fail-closed classifier: bounded Core programs are validated via production
`LeanRuby.Emit.printProgram?`, while unbounded Lean meta terms, dynamic Ruby
monkey-patching, and whole-program unconditional claims always return `.unknown`. -/
def classifyE2eBridge : CompilationScopeInput -> BridgeClassification
  | .boundedCoreProgram prog opts =>
    match LeanRuby.Emit.printProgram? prog opts with
    | .ok _ => .verifiedBounded
    | .error _ => .rejectedDefect
  | .unboundedLeanMetaTerm _ => .unknown
  | .dynamicRubyMonkeyPatch _ => .unknown
  | .wholeProgramUnconditional _ => .unknown

/-! ## Private helper lemmas -/

private theorem printPureExpr_head_not_if_space (a : PureExpr) (opTail : List Char)
    (hwf : a.wellFormed) (hNoIf : noIfKeyword a)
    (hOpHead : forall ch rest, opTail = ch :: rest -> ch = ' ') :
    forall rest, Not ((printPureExpr a).toList ++ opTail = 'i' :: 'f' :: ' ' :: rest) := by
  intro rest hEq
  cases a with
  | litInt m =>
    by_cases hm : m < 0
    next =>
      have h1 : (printPureExpr (.litInt m)).toList =
          '(' :: '-' :: (Nat.toDigits 10 (-m).toNat ++ [')']) := by
        simp [printPureExpr, PureExpr.printPureExpr, hm, int_repr_toList_of_neg hm]
      rw [h1] at hEq
      simp at hEq
    next =>
      have hmn : 0 <= m := by omega
      cases hd : Nat.toDigits 10 m.toNat with
      | nil => exact absurd hd Nat.toDigits_ne_nil
      | cons c cs =>
        have hcDigit : c.isDigit = true := by
          have hmem : List.Mem c (Nat.toDigits 10 m.toNat) := by
            rw [hd]
            exact List.mem_cons_self ..
          exact Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) hmem
        have h1 : (printPureExpr (.litInt m)).toList = c :: cs := by
          have h2 : (printPureExpr (.litInt m)).toList = Nat.toDigits 10 m.toNat := by
            simp [printPureExpr, PureExpr.printPureExpr, hm, int_repr_toList_of_nonneg hmn]
          rw [h2, hd]
        rw [h1] at hEq
        simp only [List.cons_append] at hEq
        injection hEq with hc _
        subst hc
        have hfalse : ('i' : Char).isDigit = false := by decide
        rw [hfalse] at hcDigit
        contradiction
  | litBool bl =>
    cases bl <;> simp [printPureExpr, PureExpr.printPureExpr] at hEq
  | boolNot _ =>
    simp [printPureExpr, PureExpr.printPureExpr] at hEq
  | add _ _ | sub _ _ | mul _ _ | lt _ _ | le _ _ | eq _ _ =>
    simp [printPureExpr, PureExpr.printPureExpr] at hEq
  | var nm =>
    cases hwf with
    | intro hIdent _ =>
      cases hIdent with
      | intro c0 hRest0 =>
        cases hRest0 with
        | intro cs0 hProps =>
          have hnm : nm.toList = c0 :: cs0 := hProps.1
          have hcont : forall x, List.Mem x cs0 -> isPureIdentCont x = true := hProps.2.2
          have hnmList : (printPureExpr (.var nm)).toList = c0 :: cs0 := by
            simpa [printPureExpr, PureExpr.printPureExpr] using hnm
          rw [hnmList] at hEq
          cases cs0 with
          | nil =>
            cases opTail with
            | nil => simp at hEq
            | cons ch tl =>
              have hch : ch = ' ' := hOpHead ch tl rfl
              subst hch
              simp at hEq
          | cons c1 cs1 =>
            cases cs1 with
            | nil =>
              simp only [List.cons_append] at hEq
              injection hEq with h0 htail
              injection htail with h1 _
              subst h0
              subst h1
              have hnmIf : nm = "if" := by
                have hOf := congrArg String.ofList hnm
                simpa using hOf
              exact hNoIf hnmIf
            | cons c2 cs2 =>
              simp only [List.cons_append] at hEq
              injection hEq with _ htail1
              injection htail1 with _ htail2
              injection htail2 with hc2 _
              subst hc2
              have hc2Cont : isPureIdentCont ' ' = true :=
                hcont ' ' (List.mem_cons_of_mem _ (List.mem_cons_self ..))
              have hfalse : isPureIdentCont ' ' = false := by decide
              rw [hfalse] at hc2Cont
              contradiction

private theorem parsePureCond_of_printPureExpr_none (e : PureExpr)
    (hwf : e.wellFormed) (hNoIf : noIfKeyword e) :
    parsePureCond (printPureExpr e) = none := by
  have hNotIf : forall rest, Not ((printPureExpr e).toList = '(' :: 'i' :: 'f' :: ' ' :: rest) := by
    intro rest hEq
    cases e with
    | litInt n =>
      by_cases hn : n < 0
      next =>
        have h1 : (printPureExpr (.litInt n)).toList =
            '(' :: '-' :: (Nat.toDigits 10 (-n).toNat ++ [')']) := by
          simp [printPureExpr, PureExpr.printPureExpr, hn, int_repr_toList_of_neg hn]
        rw [h1] at hEq
        simp at hEq
      next =>
        have hnn : 0 <= n := by omega
        cases hd : Nat.toDigits 10 n.toNat with
        | nil => exact absurd hd Nat.toDigits_ne_nil
        | cons c cs =>
          have hcDigit : c.isDigit = true := by
            have hmem : List.Mem c (Nat.toDigits 10 n.toNat) := by
              rw [hd]; exact List.mem_cons_self ..
            exact Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) hmem
          have h1 : (printPureExpr (.litInt n)).toList = c :: cs := by
            have h2 : (printPureExpr (.litInt n)).toList = Nat.toDigits 10 n.toNat := by
              simp [printPureExpr, PureExpr.printPureExpr, hn, int_repr_toList_of_nonneg hnn]
            rw [h2, hd]
          rw [h1] at hEq
          injection hEq with hc _
          subst hc
          have hfalse : ('(' : Char).isDigit = false := by decide
          rw [hfalse] at hcDigit
          contradiction
    | litBool b =>
      cases b <;> simp [printPureExpr, PureExpr.printPureExpr] at hEq
    | var name =>
      cases hwf with
      | intro hIdent _ =>
        cases hIdent with
        | intro c hRest =>
          cases hRest with
          | intro cs hProps =>
            have hname : name.toList = c :: cs := hProps.1
            have hstart : isPureIdentStart c = true := hProps.2.1
            have h1 : (printPureExpr (.var name)).toList = c :: cs := by
              simpa [printPureExpr, PureExpr.printPureExpr] using hname
            rw [h1] at hEq
            injection hEq with hc _
            subst hc
            have hfalse : isPureIdentStart '(' = false := by decide
            rw [hfalse] at hstart
            contradiction
    | boolNot a =>
      simp [printPureExpr, PureExpr.printPureExpr] at hEq
    | add a b =>
      have h1 : (printPureExpr (.add a b)).toList =
          '(' :: ((printPureExpr a).toList ++ (' ' :: '+' :: ' ' :: ((printPureExpr b).toList ++ [')']))) := by
        simp [printPureExpr, PureExpr.printPureExpr, String.toList_append, List.append_assoc]
      rw [h1] at hEq
      injection hEq with _ htail
      exact printPureExpr_head_not_if_space a _ hwf.1 hNoIf.1
        (fun ch r hr => by injection hr with h _; exact h.symm) rest htail
    | sub a b =>
      have h1 : (printPureExpr (.sub a b)).toList =
          '(' :: ((printPureExpr a).toList ++ (' ' :: '-' :: ' ' :: ((printPureExpr b).toList ++ [')']))) := by
        simp [printPureExpr, PureExpr.printPureExpr, String.toList_append, List.append_assoc]
      rw [h1] at hEq
      injection hEq with _ htail
      exact printPureExpr_head_not_if_space a _ hwf.1 hNoIf.1
        (fun ch r hr => by injection hr with h _; exact h.symm) rest htail
    | mul a b =>
      have h1 : (printPureExpr (.mul a b)).toList =
          '(' :: ((printPureExpr a).toList ++ (' ' :: '*' :: ' ' :: ((printPureExpr b).toList ++ [')']))) := by
        simp [printPureExpr, PureExpr.printPureExpr, String.toList_append, List.append_assoc]
      rw [h1] at hEq
      injection hEq with _ htail
      exact printPureExpr_head_not_if_space a _ hwf.1 hNoIf.1
        (fun ch r hr => by injection hr with h _; exact h.symm) rest htail
    | lt a b =>
      have h1 : (printPureExpr (.lt a b)).toList =
          '(' :: ((printPureExpr a).toList ++ (' ' :: '<' :: ' ' :: ((printPureExpr b).toList ++ [')']))) := by
        simp [printPureExpr, PureExpr.printPureExpr, String.toList_append, List.append_assoc]
      rw [h1] at hEq
      injection hEq with _ htail
      exact printPureExpr_head_not_if_space a _ hwf.1 hNoIf.1
        (fun ch r hr => by injection hr with h _; exact h.symm) rest htail
    | le a b =>
      have h1 : (printPureExpr (.le a b)).toList =
          '(' :: ((printPureExpr a).toList ++ (' ' :: '<' :: '=' :: ' ' :: ((printPureExpr b).toList ++ [')']))) := by
        simp [printPureExpr, PureExpr.printPureExpr, String.toList_append, List.append_assoc]
      rw [h1] at hEq
      injection hEq with _ htail
      exact printPureExpr_head_not_if_space a _ hwf.1 hNoIf.1
        (fun ch r hr => by injection hr with h _; exact h.symm) rest htail
    | eq a b =>
      have h1 : (printPureExpr (.eq a b)).toList =
          '(' :: ((printPureExpr a).toList ++ (' ' :: '=' :: '=' :: ' ' :: ((printPureExpr b).toList ++ [')']))) := by
        simp [printPureExpr, PureExpr.printPureExpr, String.toList_append, List.append_assoc]
      rw [h1] at hEq
      injection hEq with _ htail
      exact printPureExpr_head_not_if_space a _ hwf.1 hNoIf.1
        (fun ch r hr => by injection hr with h _; exact h.symm) rest htail
  unfold parsePureCond
  split
  next rest hEq => exact absurd hEq (hNotIf rest)
  next => rfl

private theorem evalHighExpr_of_evalPure
    (idxOf : String -> Nat) (yarvEnv : Nat -> Rails.CrubyYarvSemantics.YarvVal)
    (env : String -> Val)
    (hyarvCompat : forall x, valToYarv (env x) = some (yarvEnv (idxOf x)))
    (pe : PureExpr) :
    forall (pv : Val) (pvy : Rails.CrubyYarvSemantics.YarvVal),
      evalPure env pe = some pv -> valToYarv pv = some pvy ->
      Rails.CrubyYarvSemantics.evalHighExpr yarvEnv (toHighExpr idxOf pe) = some pvy := by
  induction pe with
  | litInt n =>
    intro pv pvy hpe hpv
    simp [evalPure] at hpe; subst hpe
    simp [valToYarv] at hpv; subst hpv; rfl
  | litBool bl =>
    intro pv pvy hpe hpv
    simp [evalPure] at hpe; subst hpe
    simp [valToYarv] at hpv; subst hpv; rfl
  | var x =>
    intro pv pvy hpe hpv
    simp [evalPure] at hpe; subst hpe
    have hx := hyarvCompat x
    rw [hpv] at hx
    injection hx with hEq
    simp [toHighExpr, Rails.CrubyYarvSemantics.evalHighExpr, hEq]
  | boolNot a iha =>
    intro pv pvy hpe hpv
    simp only [evalPure] at hpe
    cases ha : evalPure env a with
    | none => simp [ha] at hpe
    | some va =>
      cases va with
      | bool bl =>
        simp only [ha, Option.some.injEq] at hpe; subst hpe
        simp only [valToYarv, Option.some.injEq] at hpv; subst hpv
        have hA := iha (.bool bl) (.bool bl) ha rfl
        cases bl <;> simp [toHighExpr, Rails.CrubyYarvSemantics.evalHighExpr, hA,
          Rails.CrubyYarvSemantics.isTruthy]
      | _ => simp [ha] at hpe
  | add a b iha ihb =>
    intro pv pvy hpe hpv
    simp only [evalPure] at hpe
    cases ha : evalPure env a with
    | none => simp [ha] at hpe
    | some va =>
      cases hb : evalPure env b with
      | none => simp [ha, hb] at hpe
      | some vb =>
        cases va with
        | int x =>
          cases vb with
          | int y =>
            simp only [ha, hb, Option.some.injEq] at hpe; subst hpe
            simp only [valToYarv, Option.some.injEq] at hpv; subst hpv
            simp [toHighExpr, Rails.CrubyYarvSemantics.evalHighExpr,
              iha (.int x) (.int x) ha rfl, ihb (.int y) (.int y) hb rfl]
          | _ => simp [ha, hb] at hpe
        | _ => simp [ha, hb] at hpe
  | sub a b iha ihb =>
    intro pv pvy hpe hpv
    simp only [evalPure] at hpe
    cases ha : evalPure env a with
    | none => simp [ha] at hpe
    | some va =>
      cases hb : evalPure env b with
      | none => simp [ha, hb] at hpe
      | some vb =>
        cases va with
        | int x =>
          cases vb with
          | int y =>
            simp only [ha, hb, Option.some.injEq] at hpe; subst hpe
            simp only [valToYarv, Option.some.injEq] at hpv; subst hpv
            simp [toHighExpr, Rails.CrubyYarvSemantics.evalHighExpr,
              iha (.int x) (.int x) ha rfl, ihb (.int y) (.int y) hb rfl]
          | _ => simp [ha, hb] at hpe
        | _ => simp [ha, hb] at hpe
  | mul a b iha ihb =>
    intro pv pvy hpe hpv
    simp only [evalPure] at hpe
    cases ha : evalPure env a with
    | none => simp [ha] at hpe
    | some va =>
      cases hb : evalPure env b with
      | none => simp [ha, hb] at hpe
      | some vb =>
        cases va with
        | int x =>
          cases vb with
          | int y =>
            simp only [ha, hb, Option.some.injEq] at hpe; subst hpe
            simp only [valToYarv, Option.some.injEq] at hpv; subst hpv
            simp [toHighExpr, Rails.CrubyYarvSemantics.evalHighExpr,
              iha (.int x) (.int x) ha rfl, ihb (.int y) (.int y) hb rfl]
          | _ => simp [ha, hb] at hpe
        | _ => simp [ha, hb] at hpe
  | lt a b iha ihb =>
    intro pv pvy hpe hpv
    simp only [evalPure] at hpe
    cases ha : evalPure env a with
    | none => simp [ha] at hpe
    | some va =>
      cases hb : evalPure env b with
      | none => simp [ha, hb] at hpe
      | some vb =>
        cases va with
        | int x =>
          cases vb with
          | int y =>
            simp only [ha, hb, Option.some.injEq] at hpe; subst hpe
            simp only [valToYarv, Option.some.injEq] at hpv; subst hpv
            simp [toHighExpr, Rails.CrubyYarvSemantics.evalHighExpr,
              iha (.int x) (.int x) ha rfl, ihb (.int y) (.int y) hb rfl]
          | _ => simp [ha, hb] at hpe
        | _ => simp [ha, hb] at hpe
  | le a b iha ihb =>
    intro pv pvy hpe hpv
    simp only [evalPure] at hpe
    cases ha : evalPure env a with
    | none => simp [ha] at hpe
    | some va =>
      cases hb : evalPure env b with
      | none => simp [ha, hb] at hpe
      | some vb =>
        cases va with
        | int x =>
          cases vb with
          | int y =>
            simp only [ha, hb, Option.some.injEq] at hpe; subst hpe
            simp only [valToYarv, Option.some.injEq] at hpv; subst hpv
            simp [toHighExpr, Rails.CrubyYarvSemantics.evalHighExpr,
              iha (.int x) (.int x) ha rfl, ihb (.int y) (.int y) hb rfl]
          | _ => simp [ha, hb] at hpe
        | _ => simp [ha, hb] at hpe
  | eq a b iha ihb =>
    intro pv pvy hpe hpv
    simp only [evalPure] at hpe
    cases ha : evalPure env a with
    | none => simp [ha] at hpe
    | some va =>
      cases hb : evalPure env b with
      | none => simp [ha, hb] at hpe
      | some vb =>
        cases va with
        | int x =>
          cases vb with
          | int y =>
            simp only [ha, hb, Option.some.injEq] at hpe; subst hpe
            simp only [valToYarv, Option.some.injEq] at hpv; subst hpv
            simp [toHighExpr, Rails.CrubyYarvSemantics.evalHighExpr,
              iha (.int x) (.int x) ha rfl, ihb (.int y) (.int y) hb rfl,
              Rails.CrubyYarvSemantics.yarvVal_int_beq]
          | _ => simp [ha, hb] at hpe
        | _ => simp [ha, hb] at hpe

private theorem evalYarv_compileHighExpr_leave
    (idxOf : String -> Nat) (e : PureExpr)
    (yarvEnv : Nat -> Rails.CrubyYarvSemantics.YarvVal)
    (vy : Rails.CrubyYarvSemantics.YarvVal) (fuel : Nat)
    (hfuel : pureHighLen e + 1 <= fuel)
    (hHigh : Rails.CrubyYarvSemantics.evalHighExpr yarvEnv (toHighExpr idxOf e) = some vy) :
    execYarv fuel
      (Rails.CrubyYarvSemantics.compileHighExpr (toHighExpr idxOf e) ++ [.leave])
      yarvEnv = .returned vy := by
  let ce := Rails.CrubyYarvSemantics.compileHighExpr (toHighExpr idxOf e)
  have hlen : ce.length = pureHighLen e := compileHighExpr_toHighExpr_length idxOf e
  have hstraight : forall i, List.Mem i ce -> Rails.CrubyYarvSemantics.instrIsStraight i = true :=
    Rails.CrubyYarvSemantics.compileHighExpr_all_straight (toHighExpr idxOf e)
  have hexec : Rails.CrubyYarvSemantics.execStraight ce [] yarvEnv = some [vy] :=
    Rails.CrubyYarvSemantics.compileHighExpr_refines_evalHighExpr
      (toHighExpr idxOf e) yarvEnv [] vy hHigh
  have hExtraEx : Exists fun n => fuel = ce.length + n :=
    Exists.intro (fuel - ce.length) (by omega)
  cases hExtraEx with
  | intro extra hextra =>
    have hextraPos : 0 < extra := by omega
    unfold execYarv Rails.CrubyYarvSemantics.evalYarv
    rw [hextra]
    have hl := Rails.CrubyYarvSemantics.evalYarvLoop_append_straight
      [] ce [.leave] [] [vy] yarvEnv extra hstraight hexec
    simp only [List.length_nil, List.nil_append, Nat.zero_add] at hl
    change Rails.CrubyYarvSemantics.evalYarvLoop (ce.length + extra)
      (ce ++ [.leave]) 0 [] yarvEnv = .returned vy
    rw [hl]
    have hget : (ce ++ [.leave])[ce.length]? = some .leave := by
      rw [Rails.CrubyYarvSemantics.getElem?_append_length]
      simp
    have hstep : Rails.CrubyYarvSemantics.evalYarvStep .leave ce.length [vy] yarvEnv =
        .inl (.returned vy) := rfl
    exact Rails.CrubyYarvSemantics.evalYarvLoop_step_inl extra (ce ++ [.leave]) ce.length
      [vy] yarvEnv .leave (.returned vy) hextraPos hget hstep

/-! ## Theorem 1: Core -> compileExpr -> production printExpr -> parser -> evalCore/evalRuby -/

/-- Connects `LeanRuby.CoreToRuby.compileExpr` on pure arithmetic/comparison expressions
directly through production `LeanRuby.Emit.printExpr` and `parsePureExpr` back to
`evalCore` / `evalRuby` agreement. -/
theorem core_compile_to_printExpr_pure_roundtrip
    (prog : Prog) (ctx : PrintCtx) (coreEnv : Env) (e : PureExpr)
    (fuel : Nat) (v : Val)
    (hwf : e.wellFormed)
    (hlenv : forall x, lookupLocal ctx x = x)
    (hCore : evalCore prog fuel coreEnv (toCore e) = .ok v) :
    let rubyAst := compileExpr (toCore e)
    let rubySrc := LeanRuby.Emit.printExpr ctx rubyAst true
    And
      (parsePureExpr rubySrc = some e)
      (And
        (evalRuby (compileProg prog) fuel (compileEnv coreEnv) rubyAst = .ok (compileVal v))
        (forall parsed, parsePureExpr rubySrc = some parsed ->
          And
            (evalCore prog fuel coreEnv (toCore parsed) = .ok v)
            (evalRuby (compileProg prog) fuel (compileEnv coreEnv) (compileExpr (toCore parsed)) =
              .ok (compileVal v)))) := by
  dsimp only
  have hAst : compileExpr (toCore e) = toRExpr e := compile_toCore_eq_toRExpr e
  have hPrint : LeanRuby.Emit.printExpr ctx (compileExpr (toCore e)) true = printPureExpr e := by
    rw [hAst]
    exact LeanRuby.Emit.TotalPrintExpr.printExpr_agrees_printPureExpr ctx hlenv e
  have hRound : parsePureExpr (LeanRuby.Emit.printExpr ctx (compileExpr (toCore e)) true) = some e := by
    rw [hPrint]
    exact printPureExpr_roundtrip e hwf
  have hRuby : evalRuby (compileProg prog) fuel (compileEnv coreEnv) (compileExpr (toCore e)) =
      .ok (compileVal v) :=
    compileExpr_sound prog fuel coreEnv (toCore e) v hCore
  refine And.intro hRound (And.intro hRuby ?_)
  intro parsed hParsed
  rw [hRound] at hParsed
  injection hParsed with hEq
  subst hEq
  exact And.intro hCore hRuby

/-! ## Theorem 2: Core -> compileExpr -> production printExprTail (selfLoop) & isTailOnlySelfRec -/

/-- Connects `LeanRuby.CoreToRuby.compileExpr` on tail-recursive worker expressions
to production `LeanRuby.Emit.printExprTail` (`TailMode.selfLoop`),
`LeanRuby.Emit.printWorkerMethod`, `LeanRuby.Emit.isTailOnlySelfRec`, and
Core-to-Ruby base-case evaluation preservation. -/
theorem core_compile_to_printExprTail_selfLoop_exact
    (ctx : PrintCtx) (prog : Prog) (fn x acc rx racc : String)
    (step accVal fuel : Nat)
    (hNeXAcc : Not (x = acc)) :
    let coreBody := LeanRuby.Emit.TailAnalysis.coreTailCountdownExpr fn x acc step
    let rubyBody := compileExpr coreBody
    let workerMethod : RMethod :=
      { name := fn,
        params := [Param.mk x .nat, Param.mk acc .nat],
        retTy := .nat,
        body := rubyBody }
    And
      (LeanRuby.Emit.isTailOnlySelfRec fn rubyBody = true)
      (And
        (LeanRuby.Emit.tailCallTargets rubyBody = [fn])
        (And
          (LeanRuby.Emit.printExprTail ctx (LeanRuby.Emit.selfLoopStrategy fn [rx, racc]) rubyBody =
            s!"if {lookupLocal ctx x} == 0\n{indentLines 1 s!"return {lookupLocal ctx acc}"}\nelse\n{indentLines 1 s!"{rx}, {racc} = [{lookupLocal ctx x} - 1, 0].max, {lookupLocal ctx acc} + {Int.ofNat step}\nnext"}\nend")
          (And
            (LeanRuby.Emit.printWorkerMethod [] {} {} {} {} TailMode.selfLoop workerMethod =
              let initCtx : PrintCtx := { adts := [], adtConsts := {}, ctorConsts := {}, adtGuards := {}, methodNames := {} }
              let p1 := bindLocal initCtx x
              let p2 := bindLocal p1.2 acc
              let loopCtx := { p2.2 with ownedAccs := Std.HashSet.ofList [] }
              let loopBody := LeanRuby.Emit.printExprTail loopCtx
                (LeanRuby.Emit.selfLoopStrategy fn [p1.1, p2.1]) rubyBody
              s!"def _impl_{methodRubyName fn}({p1.1}, {p2.1})\n{indentLines 1 s!"while true\n{indentLines 1 loopBody}\nend"}\nend")
            (And
              (evalCore prog (fuel + 3) [(x, .nat 0), (acc, .nat accVal)] coreBody = .ok (.nat accVal))
              (evalRuby (compileProg prog) (fuel + 3)
                (compileEnv [(x, .nat 0), (acc, .nat accVal)]) rubyBody =
                  .ok (.int (Int.ofNat accVal))))))) := by
  dsimp only
  have hE2e := LeanRuby.Emit.TailAnalysis.e2e_core_compile_to_ruby_printer_tail_exact
    ctx fn x acc rx racc step
  have hTailOnly : LeanRuby.Emit.isTailOnlySelfRec fn
      (compileExpr (LeanRuby.Emit.TailAnalysis.coreTailCountdownExpr fn x acc step)) = true :=
    hE2e.1
  have hPrintTail := hE2e.2.2
  have hTargets : LeanRuby.Emit.tailCallTargets
      (compileExpr (LeanRuby.Emit.TailAnalysis.coreTailCountdownExpr fn x acc step)) = [fn] := by
    simp [LeanRuby.Emit.TailAnalysis.coreTailCountdownExpr, compileExpr, Term.map, Term.mapList,
      Term.mapArms, Term.mapOpt, compileLit, compilePrimOp,
      LeanRuby.Emit.tailCallTargets, LeanRuby.Emit.tailCallTargetsArms]
  have hOwnedEmpty :
      LeanRuby.Emit.ownedAccumulatorParams
        { name := fn,
          params := [Param.mk x .nat, Param.mk acc .nat],
          retTy := .nat,
          body := compileExpr (LeanRuby.Emit.TailAnalysis.coreTailCountdownExpr fn x acc step) } = [] := by
    unfold LeanRuby.Emit.ownedAccumulatorParams
    simp [LeanRuby.Emit.TailAnalysis.coreTailCountdownExpr, compileExpr, Term.map, Term.mapList,
      Term.mapArms, Term.mapOpt, compileLit, compilePrimOp,
      LeanRuby.Emit.consesOnto, LeanRuby.Emit.consesOntoArms, LeanRuby.Emit.consesOntoList,
      List.zipIdx]
  have hWorker :
      LeanRuby.Emit.printWorkerMethod [] {} {} {} {} TailMode.selfLoop
        { name := fn,
          params := [Param.mk x .nat, Param.mk acc .nat],
          retTy := .nat,
          body := compileExpr (LeanRuby.Emit.TailAnalysis.coreTailCountdownExpr fn x acc step) } =
        let initCtx : PrintCtx := { adts := [], adtConsts := {}, ctorConsts := {}, adtGuards := {}, methodNames := {} }
        let p1 := bindLocal initCtx x
        let p2 := bindLocal p1.2 acc
        let loopCtx := { p2.2 with ownedAccs := Std.HashSet.ofList [] }
        let loopBody := LeanRuby.Emit.printExprTail loopCtx
          (LeanRuby.Emit.selfLoopStrategy fn [p1.1, p2.1])
          (compileExpr (LeanRuby.Emit.TailAnalysis.coreTailCountdownExpr fn x acc step))
        s!"def _impl_{methodRubyName fn}({p1.1}, {p2.1})\n{indentLines 1 s!"while true\n{indentLines 1 loopBody}\nend"}\nend" := by
    unfold LeanRuby.Emit.printWorkerMethod
    dsimp only
    cases h1 : bindLocal
        ({ adts := [], adtConsts := {}, ctorConsts := {}, adtGuards := {}, methodNames := {} } : PrintCtx) x with
    | mk rbX ctx1 =>
      cases h2 : bindLocal ctx1 acc with
      | mk rbAcc bodyCtx =>
        simp only [hOwnedEmpty, List.foldl, h1, h2, List.nil_append, List.cons_append,
          List.zip, List.zipWith, List.contains_nil, Bool.false_eq_true, ite_false]
        have hGetD : (({} : Std.HashMap String String).getD fn (methodRubyName fn)) = methodRubyName fn := by
          simp
        have hFM : List.filterMap (fun (_ : Prod Param String) => (none : Option String))
            [(Param.mk x .nat, rbX), (Param.mk acc .nat, rbAcc)] = [] := rfl
        have hIC2 : String.intercalate ", " [rbX, rbAcc] = rbX ++ ", " ++ rbAcc := rfl
        have hIC1 : forall s : String, String.intercalate "\n" [s] = s := fun _ => rfl
        simp only [hGetD, hFM, List.nil_append, hIC2, hIC1, toString, String.append_assoc]
  have hXNeAccBeq : (x == acc) = false := beq_false_of_ne hNeXAcc
  have hCoreBase :
      evalCore prog (fuel + 3) [(x, .nat 0), (acc, .nat accVal)]
        (LeanRuby.Emit.TailAnalysis.coreTailCountdownExpr fn x acc step) = .ok (.nat accVal) := by
    simp [LeanRuby.Emit.TailAnalysis.coreTailCountdownExpr, evalCore, coreSemantics,
      Semantics.eval, Semantics.evalList, Semantics.evalCases, lookupEnv, evalLit, evalPrim,
      Val.view, ValueView.ctorFields?, bindMany, bind, Except.bind, hXNeAccBeq]
  have hRubyBase :
      evalRuby (compileProg prog) (fuel + 3)
        (compileEnv [(x, .nat 0), (acc, .nat accVal)])
        (compileExpr (LeanRuby.Emit.TailAnalysis.coreTailCountdownExpr fn x acc step)) =
        .ok (.int (Int.ofNat accVal)) := by
    have hSound := compileExpr_sound prog (fuel + 3) [(x, .nat 0), (acc, .nat accVal)]
      (LeanRuby.Emit.TailAnalysis.coreTailCountdownExpr fn x acc step) (.nat accVal) hCoreBase
    simpa [compileVal] using hSound
  exact And.intro hTailOnly
    (And.intro hTargets
      (And.intro hPrintTail
        (And.intro hWorker (And.intro hCoreBase hRubyBase))))

/-! ## Theorem 3: Printed Ruby string -> canonical parser -> YARV exec -> evalCore -/

/-- Connects printed Ruby source string -> canonical parser (`parseCanonicalRuby`) ->
straight-line and conditional YARV bytecode model (`execYarv`) directly back to
`LeanRuby.CoreToRuby.evalCore` and `evalRuby` for all integer and boolean inputs. -/
theorem emitted_ruby_string_to_yarv_exec_refines_evalCore
    (prog : Prog) (ctx : PrintCtx) (coreEnv : Env)
    (idxOf : String -> Nat) (yarvEnv : Nat -> Rails.CrubyYarvSemantics.YarvVal)
    (env : String -> Val) (coreFuel yarvFuel : Nat)
    (hlenv : forall x, lookupLocal ctx x = x)
    (hcoreEnv : forall x, lookupEnv coreEnv x = .ok (env x))
    (hyarvEnv : envMatches coreEnv idxOf yarvEnv) :
    And
      (forall (e : PureExpr) (v : Val) (vy : Rails.CrubyYarvSemantics.YarvVal),
        e.wellFormed ->
        noIfKeyword e ->
        e.depth + 1 <= coreFuel ->
        pureHighLen e + 1 <= yarvFuel ->
        evalPure env e = some v ->
        valToYarv v = some vy ->
        let rubySrc := LeanRuby.Emit.printExpr ctx (compileExpr (toCore e)) true
        Exists fun parsed =>
          And
            (parseCanonicalRuby rubySrc = some parsed)
            (And
              (execYarv yarvFuel (compileEmittedToYarv idxOf parsed) yarvEnv = .returned vy)
              (And
                (evalCore prog coreFuel coreEnv (toCore e) = .ok v)
                (evalRuby (compileProg prog) coreFuel (compileEnv coreEnv) (compileExpr (toCore e)) =
                  .ok (compileVal v)))))
      (forall (c t e : PureExpr) (b : Bool) (v : Val) (vy : Rails.CrubyYarvSemantics.YarvVal),
        (PureCond.ifElse c t e).wellFormed ->
        max c.depth (max t.depth e.depth) + 2 <= coreFuel ->
        pureHighLen c + 1 + max (pureHighLen t) (pureHighLen e) + 2 <= yarvFuel ->
        evalPure env c = some (.bool b) ->
        evalPure env (if b then t else e) = some v ->
        valToYarv v = some vy ->
        let condSrc := printPureCond (.ifElse c t e)
        Exists fun parsed =>
          And
            (parseCanonicalRuby condSrc = some parsed)
            (And
              (execYarv yarvFuel (compileEmittedToYarv idxOf parsed) yarvEnv = .returned vy)
              (And
                (evalCore prog coreFuel coreEnv (toCoreCond (.ifElse c t e)) = .ok v)
                (evalRuby (compileProg prog) coreFuel (compileEnv coreEnv)
                  (compileExpr (toCoreCond (.ifElse c t e))) = .ok (compileVal v))))) := by
  have hyarvCompat : forall x, valToYarv (env x) = some (yarvEnv (idxOf x)) :=
    fun x => hyarvEnv x (env x) (hcoreEnv x)
  refine And.intro ?_ ?_
  next =>
    intro e v vy hwf hNoIf hCoreFuel hYarvFuel heval hval
    have hAst : compileExpr (toCore e) = toRExpr e := compile_toCore_eq_toRExpr e
    have hPrint : LeanRuby.Emit.printExpr ctx (compileExpr (toCore e)) true = printPureExpr e := by
      rw [hAst]
      exact LeanRuby.Emit.TotalPrintExpr.printExpr_agrees_printPureExpr ctx hlenv e
    have hNoCond : parsePureCond (printPureExpr e) = none :=
      parsePureCond_of_printPureExpr_none e hwf hNoIf
    have hParse : parseCanonicalRuby (LeanRuby.Emit.printExpr ctx (compileExpr (toCore e)) true) =
        some (.expr e) := by
      rw [hPrint]
      simp [parseCanonicalRuby, hNoCond, printPureExpr_roundtrip e hwf]
    have hBridge := core_to_yarv_scalar_sound prog e coreEnv idxOf yarvEnv [] coreFuel env
      hcoreEnv hyarvEnv hCoreFuel heval hval
    have hHigh := evalHighExpr_of_evalPure idxOf yarvEnv env hyarvCompat e v vy heval hval
    have hYarv := evalYarv_compileHighExpr_leave idxOf e yarvEnv vy yarvFuel hYarvFuel hHigh
    exact Exists.intro (.expr e)
      (And.intro hParse (And.intro hYarv (And.intro hBridge.1 hBridge.2.1)))
  next =>
    intro c t e b v vy hwf hCoreFuel hYarvFuel hcond hbranch hval
    have hParse : parseCanonicalRuby (printPureCond (.ifElse c t e)) =
        some (.cond (.ifElse c t e)) := by
      simp [parseCanonicalRuby, printPureCond_roundtrip (.ifElse c t e) hwf]
    have hCoreAtFuel : evalCore prog coreFuel coreEnv (toCoreCond (.ifElse c t e)) = .ok v := by
      cases coreFuel with
      | zero => omega
      | succ cf =>
        have hC := (core_to_yarv_scalar_sound prog c coreEnv idxOf yarvEnv [] cf env
          hcoreEnv hyarvEnv (by have := Nat.le_max_left c.depth (max t.depth e.depth); omega)
          hcond rfl).1
        cases b with
        | true =>
          have hT := (core_to_yarv_scalar_sound prog t coreEnv idxOf yarvEnv [] cf env
            hcoreEnv hyarvEnv
            (by
              have h1 := Nat.le_max_left t.depth e.depth
              have h2 := Nat.le_max_right c.depth (max t.depth e.depth)
              omega)
            hbranch hval).1
          simp only [toCoreCond, evalCore, Semantics.eval, Semantics.evalCases,
            bind, Except.bind, hC]
          simpa [coreSemantics, Val.view, ValueView.ctorFields?, bindMany, evalCore] using hT
        | false =>
          have hE := (core_to_yarv_scalar_sound prog e coreEnv idxOf yarvEnv [] cf env
            hcoreEnv hyarvEnv
            (by
              have h1 := Nat.le_max_right t.depth e.depth
              have h2 := Nat.le_max_right c.depth (max t.depth e.depth)
              omega)
            hbranch hval).1
          simp only [toCoreCond, evalCore, Semantics.eval, Semantics.evalCases,
            bind, Except.bind, hC]
          simpa [coreSemantics, Val.view, ValueView.ctorFields?, bindMany, evalCore] using hE
    have hRubyAtFuel := compileExpr_sound prog coreFuel coreEnv (toCoreCond (.ifElse c t e)) v hCoreAtFuel
    have hHighC := evalHighExpr_of_evalPure idxOf yarvEnv env hyarvCompat c (.bool b) (.bool b) hcond rfl
    have hlenC := compileHighExpr_toHighExpr_length idxOf c
    have hlenT := compileHighExpr_toHighExpr_length idxOf t
    have hlenE := compileHighExpr_toHighExpr_length idxOf e
    have hYarvAtFuel :
        execYarv yarvFuel (compileEmittedToYarv idxOf (.cond (.ifElse c t e))) yarvEnv =
          .returned vy := by
      cases b with
      | true =>
        have hHighT := evalHighExpr_of_evalPure idxOf yarvEnv env hyarvCompat t v vy hbranch hval
        exact Rails.CrubyYarvSemantics.compileHighIte_refines_evalHighExpr_true
          (toHighExpr idxOf c) (toHighExpr idxOf t) (toHighExpr idxOf e)
          yarvEnv (.bool true) vy yarvFuel hHighC rfl hHighT
          (by
            rw [hlenC, hlenT]
            have := Nat.le_max_left (pureHighLen t) (pureHighLen e)
            omega)
      | false =>
        have hHighE := evalHighExpr_of_evalPure idxOf yarvEnv env hyarvCompat e v vy hbranch hval
        exact Rails.CrubyYarvSemantics.compileHighIte_refines_evalHighExpr_false
          (toHighExpr idxOf c) (toHighExpr idxOf t) (toHighExpr idxOf e)
          yarvEnv (.bool false) vy yarvFuel hHighC rfl hHighE
          (by
            rw [hlenC, hlenE]
            have := Nat.le_max_right (pureHighLen t) (pureHighLen e)
            omega)
    exact Exists.intro (.cond (.ifElse c t e))
      (And.intro hParse (And.intro hYarvAtFuel (And.intro hCoreAtFuel hRubyAtFuel)))

/-! ## Theorem 4: E2E preservation for `let` shadowing and `Option` pattern matching -/

/-- E2E preservation across `let`-binding shadowing (including canonical source
round-trip, `evalCore`, `evalRuby`, and YARV `setlocal` execution) and `Option`
(`none`/`some`) pattern matching (from `evalCore` through `compileExpr` and
production `LeanRuby.Emit.printExpr` to `evalRuby`). -/
theorem compiled_let_and_option_cases_e2e_preserves
    (prog : Prog) (ctx : PrintCtx)
    (varName : String) (rhs body : PureExpr)
    (coreEnv : Env) (idxOf : String -> Nat)
    (yarvEnv : Nat -> Rails.CrubyYarvSemantics.YarvVal)
    (fuel yarvFuel : Nat) (env : String -> Val)
    (hLetWf : (PureLet.letIn varName rhs body).wellFormed)
    (hcoreEnv : forall x, lookupEnv coreEnv x = .ok (env x))
    (hyarvEnv : envMatches coreEnv idxOf yarvEnv)
    (hidx : forall x y, idxOf x = idxOf y -> x = y)
    (hfuelCore : max rhs.depth body.depth + 2 <= fuel)
    (hfuelYarv :
      (Rails.CrubyYarvSemantics.compileHighExpr (toHighExpr idxOf rhs)).length + 1 +
        (Rails.CrubyYarvSemantics.compileHighExpr (toHighExpr idxOf body)).length + 2 <=
        yarvFuel)
    (rhsVal bodyVal : Val)
    (rhsYarv bodyYarv : Rails.CrubyYarvSemantics.YarvVal)
    (hrhs : evalPure env rhs = some rhsVal)
    (hvalRhs : valToYarv rhsVal = some rhsYarv)
    (hbody : evalPure (fun k => if k == varName then rhsVal else env k) body = some bodyVal)
    (hvalBody : valToYarv bodyVal = some bodyYarv)
    (discr noneBody someBody : LeanRuby.CoreToRuby.Expr)
    (optVar : String) :
    And
      (And
        (parsePureLet (printPureLet (.letIn varName rhs body)) = some (.letIn varName rhs body))
        (And
          (evalCore prog fuel coreEnv (toCoreLet (.letIn varName rhs body)) = .ok bodyVal)
          (And
            (evalRuby (compileProg prog) fuel (compileEnv coreEnv)
              (compileExpr (toCoreLet (.letIn varName rhs body))) = .ok (compileVal bodyVal))
            (execYarv yarvFuel
              (compileHighLet (idxOf varName) (toHighExpr idxOf rhs) (toHighExpr idxOf body))
              yarvEnv = .returned bodyYarv))))
      (And
        (LeanRuby.Emit.printExpr ctx
            (compileExpr (coreOptionMatch discr noneBody optVar someBody)) false =
          let pSome := LeanRuby.Emit.printPattern ctx "Option.some" [optVar] (compileExpr someBody)
          s!"case {LeanRuby.Emit.TotalPrintExpr.caseDiscrStr ctx (compileExpr discr)}\n" ++
            String.intercalate "\n"
              [s!"in LeanRuntime::Option::None\n{indentLines 1 (LeanRuby.Emit.printExpr ctx (compileExpr noneBody) false)}",
               s!"in {pSome.1}\n{indentLines 1 (LeanRuby.Emit.printExpr pSome.2 (compileExpr someBody) false)}"] ++
            "\nend")
        (And
          (forall (optFuel : Nat) (res : Val),
            evalCore prog optFuel coreEnv discr = .ok (.option none) ->
            evalCore prog optFuel coreEnv noneBody = .ok res ->
            And
              (evalCore prog (optFuel + 1) coreEnv
                (coreOptionMatch discr noneBody optVar someBody) = .ok res)
              (evalRuby (compileProg prog) (optFuel + 1) (compileEnv coreEnv)
                (compileExpr (coreOptionMatch discr noneBody optVar someBody)) =
                  .ok (compileVal res)))
          (forall (optFuel : Nat) (x res : Val),
            evalCore prog optFuel coreEnv discr = .ok (.option (some x)) ->
            evalCore prog optFuel ((optVar, x) :: coreEnv) someBody = .ok res ->
            And
              (evalCore prog (optFuel + 1) coreEnv
                (coreOptionMatch discr noneBody optVar someBody) = .ok res)
              (evalRuby (compileProg prog) (optFuel + 1) (compileEnv coreEnv)
                (compileExpr (coreOptionMatch discr noneBody optVar someBody)) =
                  .ok (compileVal res))))) := by
  have hLetRound := printPureLet_roundtrip (.letIn varName rhs body) hLetWf
  have hLetSound := core_to_yarv_let_sound prog varName rhs body coreEnv idxOf yarvEnv
    fuel yarvFuel env hcoreEnv hyarvEnv hidx hfuelCore hfuelYarv hrhs hvalRhs hbody hvalBody
  have hOptPrint :
      LeanRuby.Emit.printExpr ctx
        (compileExpr (coreOptionMatch discr noneBody optVar someBody)) false =
      let pSome := LeanRuby.Emit.printPattern ctx "Option.some" [optVar] (compileExpr someBody)
      s!"case {LeanRuby.Emit.TotalPrintExpr.caseDiscrStr ctx (compileExpr discr)}\n" ++
        String.intercalate "\n"
          [s!"in LeanRuntime::Option::None\n{indentLines 1 (LeanRuby.Emit.printExpr ctx (compileExpr noneBody) false)}",
           s!"in {pSome.1}\n{indentLines 1 (LeanRuby.Emit.printExpr pSome.2 (compileExpr someBody) false)}"] ++
        "\nend" := by
    have hCompileOpt :
        compileExpr (coreOptionMatch discr noneBody optVar someBody) =
          RExpr.caseIn (compileExpr discr)
            [CaseArm.mk "Option.none" [] (compileExpr noneBody),
             CaseArm.mk "Option.some" [optVar] (compileExpr someBody)]
            none := rfl
    rw [hCompileOpt]
    dsimp only [RExpr.caseIn]
    rw [LeanRuby.Emit.printExpr.eq_53]
    have hNotBool :
        LeanRuby.Emit.printBoolCaseBodies ctx
          [CaseArm.mk "Option.none" [] (compileExpr noneBody),
           CaseArm.mk "Option.some" [optVar] (compileExpr someBody)] = none := by
      rw [LeanRuby.Emit.printBoolCaseBodies.eq_1]
      rfl
    have hPatNone :
        LeanRuby.Emit.printPattern ctx "Option.none" [] (compileExpr noneBody) =
          ("LeanRuntime::Option::None", ctx) := rfl
    have hBlocks :
        LeanRuby.Emit.printCaseArmBlocks ctx
          [CaseArm.mk "Option.none" [] (compileExpr noneBody),
           CaseArm.mk "Option.some" [optVar] (compileExpr someBody)] =
        let pSome := LeanRuby.Emit.printPattern ctx "Option.some" [optVar] (compileExpr someBody)
        [s!"in LeanRuntime::Option::None\n{indentLines 1 (LeanRuby.Emit.printExpr ctx (compileExpr noneBody) false)}",
         s!"in {pSome.1}\n{indentLines 1 (LeanRuby.Emit.printExpr pSome.2 (compileExpr someBody) false)}"] := by
      rw [LeanRuby.Emit.printCaseArmBlocks.eq_2, LeanRuby.Emit.printCaseArmBlocks.eq_2,
        LeanRuby.Emit.printCaseArmBlocks.eq_1]
      rw [hPatNone]
      rfl
    rw [hNotBool]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, wrapBlockIfNeeded, hBlocks,
      LeanRuby.Emit.TotalPrintExpr.caseDiscrStr, toString, String.append_assoc]
  refine And.intro
    (And.intro hLetRound (And.intro hLetSound.1 (And.intro hLetSound.2.1 hLetSound.2.2)))
    (And.intro hOptPrint (And.intro ?_ ?_))
  next =>
    intro optFuel res hDiscr hNone
    have hCoreNone :
        evalCore prog (optFuel + 1) coreEnv
          (coreOptionMatch discr noneBody optVar someBody) = .ok res := by
      simp only [coreOptionMatch, evalCore, Semantics.eval, Semantics.evalCases,
        bind, Except.bind, hDiscr]
      simpa [coreSemantics, Val.view, ValueView.ctorFields?, bindMany, evalCore] using hNone
    exact And.intro hCoreNone
      (compileExpr_sound prog (optFuel + 1) coreEnv
        (coreOptionMatch discr noneBody optVar someBody) res hCoreNone)
  next =>
    intro optFuel x res hDiscr hSome
    have hCoreSome :
        evalCore prog (optFuel + 1) coreEnv
          (coreOptionMatch discr noneBody optVar someBody) = .ok res := by
      simp only [coreOptionMatch, evalCore, Semantics.eval, Semantics.evalCases,
        bind, Except.bind, hDiscr]
      simpa [coreSemantics, Val.view, ValueView.ctorFields?, bindMany, bind, Except.bind,
        evalCore] using hSome
    exact And.intro hCoreSome
      (compileExpr_sound prog (optFuel + 1) coreEnv
        (coreOptionMatch discr noneBody optVar someBody) res hCoreSome)

/-! ## Theorem 5: Production printTypeGuard + findDefect / printProgram? -> boundary rejection -/

/-- Valid guarded program taking a `Nat` parameter and returning `x + 1`. -/
def guardedNatIncProg : RProgram :=
  { adts := [],
    decls :=
      [{ name := "inc_nat",
         params := [Param.mk "x" .nat],
         retTy := .nat,
         body := .prim .add [.var "x", RExpr.litInt 1] }] }

/-- Defective program containing an unbound variable `"ghost"`. -/
def defectiveUnboundProg : RProgram :=
  { adts := [],
    decls :=
      [{ name := "bad_fn",
         params := [Param.mk "x" .nat],
         retTy := .nat,
         body := .var "ghost" }] }

/-- Connects production `LeanRuby.Emit.printTypeGuard` + `LeanRuby.Emit.findDefect` /
`LeanRuby.Emit.printProgram?` to runtime boundary input rejection: negative `Nat`
values, wrong scalar types, and malformed `List`/`Prod` inputs are rejected before
worker entry (even at `fuel = 0`), while valid compiled `Val.nat` values pass. -/
theorem compiled_program_with_guards_rejects_bad_boundary_input
    (adtGuards : Std.HashMap String String) (negInt : Int) (badStr : String)
    (goodNat : Nat) (fuel : Nat)
    (hNeg : negInt < 0) :
    And
      (LeanRuby.Emit.printTypeGuard adtGuards "x" "x" .nat 0 {} =
        some "LeanRuntime.nat!(x, \"x\")")
      (And
        (And
          (LeanRuby.Emit.findDefect {} {} (.var "ghost") =
            some "unbound variable `ghost`")
          (LeanRuby.Emit.printProgram? defectiveUnboundProg {} =
            .error "bad_fn: unbound variable `ghost`"))
        (And
          (LeanRuby.Emit.printProgram? guardedNatIncProg
              { moduleName := some "GuardedNat", preserveModuleName := true } =
            .ok (LeanRuby.Emit.printProgramUnchecked guardedNatIncProg
              { moduleName := some "GuardedNat", preserveModuleName := true }))
          (And
            (And
              (evalGuardedProgramCall guardedNatIncProg 0 "inc_nat" [.int negInt] =
                .error "ArgumentError: negative Integer for Lean Nat")
              (evalGuardedProgramCall guardedNatIncProg 0 "inc_nat" [.str badStr] =
                .error "ArgumentError: expected non-negative Integer for Lean Nat"))
            (And
              (And
                (evalBoundaryGuard (.list .nat) (.array [.int (Int.ofNat goodNat), .int negInt]) =
                  .error "ArgumentError: negative Integer for Lean Nat")
                (evalBoundaryGuard (.prod .nat .bool)
                  (.data "Prod" "Prod.mk" [.int (Int.ofNat goodNat), .str badStr]) =
                  .error "ArgumentError: expected Boolean for Lean Bool"))
              (And
                (evalBoundaryGuard .nat (compileVal (.nat goodNat)) = .ok (.int (Int.ofNat goodNat)))
                (evalGuardedProgramCall guardedNatIncProg (fuel + 2) "inc_nat"
                  [compileVal (.nat goodNat)] = .ok (.int (Int.ofNat goodNat + 1)))))))) := by
  have hGuardNat :
      LeanRuby.Emit.printTypeGuard adtGuards "x" "x" .nat 0 {} =
        some "LeanRuntime.nat!(x, \"x\")" := by
    simp only [LeanRuby.Emit.printTypeGuard, Option.some.injEq, toString, String.append_assoc]
    rfl
  have hDefect : LeanRuby.Emit.findDefect {} {} (.var "ghost") =
      some "unbound variable `ghost`" := by
    unfold LeanRuby.Emit.findDefect
    simp [toString]
  have hProgErr : LeanRuby.Emit.printProgram? defectiveUnboundProg {} =
      .error "bad_fn: unbound variable `ghost`" := by
    simp only [LeanRuby.Emit.printProgram?, LeanRuby.Emit.validateProgram,
      LeanRuby.Emit.firstDuplicateMethodName?, defectiveUnboundProg, RProgram.methods, toString]
    simp [bind, Except.bind, LeanRuby.Emit.findDefect, toString]
  have hValidMod : LeanRuby.Emit.isValidRubyModulePath "GuardedNat" = true := by decide
  have hProgOk :
      LeanRuby.Emit.printProgram? guardedNatIncProg
        { moduleName := some "GuardedNat", preserveModuleName := true } =
      .ok (LeanRuby.Emit.printProgramUnchecked guardedNatIncProg
        { moduleName := some "GuardedNat", preserveModuleName := true }) := by
    simp only [LeanRuby.Emit.printProgram?, hValidMod, LeanRuby.Emit.validateProgram,
      LeanRuby.Emit.firstDuplicateMethodName?, guardedNatIncProg, RProgram.methods, RExpr.litInt]
    simp [bind, Except.bind, pure, Except.pure, LeanRuby.Emit.findDefect,
      LeanRuby.Emit.findDefectList, LeanRuby.Emit.primArity]
  have hRejectNeg :
      evalGuardedProgramCall guardedNatIncProg 0 "inc_nat" [.int negInt] =
        .error "ArgumentError: negative Integer for Lean Nat" := by
    simp [evalGuardedProgramCall, guardedNatIncProg, Program.findDecl?,
      evalGuardedArgs, evalBoundaryGuard, hNeg, bind, Except.bind]
  have hRejectStr :
      evalGuardedProgramCall guardedNatIncProg 0 "inc_nat" [.str badStr] =
        .error "ArgumentError: expected non-negative Integer for Lean Nat" := by
    simp [evalGuardedProgramCall, guardedNatIncProg, Program.findDecl?,
      evalGuardedArgs, evalBoundaryGuard, bind, Except.bind]
  have hGoodPass :
      evalBoundaryGuard .nat (.int (Int.ofNat goodNat)) = .ok (.int (Int.ofNat goodNat)) := by
    unfold evalBoundaryGuard
    simp
  have hRejectList :
      evalBoundaryGuard (.list .nat) (.array [.int (Int.ofNat goodNat), .int negInt]) =
        .error "ArgumentError: negative Integer for Lean Nat" := by
    have hNegFail : evalBoundaryGuard .nat (.int negInt) =
        .error "ArgumentError: negative Integer for Lean Nat" := by
      unfold evalBoundaryGuard
      simp [hNeg]
    unfold evalBoundaryGuard
    simp only [evalBoundaryGuardList, hGoodPass, hNegFail, bind, Except.bind]
  have hRejectProd :
      evalBoundaryGuard (.prod .nat .bool)
        (.data "Prod" "Prod.mk" [.int (Int.ofNat goodNat), .str badStr]) =
        .error "ArgumentError: expected Boolean for Lean Bool" := by
    have hBoolFail : evalBoundaryGuard .bool (.str badStr) =
        .error "ArgumentError: expected Boolean for Lean Bool" := by
      unfold evalBoundaryGuard
      rfl
    unfold evalBoundaryGuard
    simp only [hGoodPass, hBoolFail, bind, Except.bind]
  have hPassNat :
      evalBoundaryGuard .nat (compileVal (.nat goodNat)) = .ok (.int (Int.ofNat goodNat)) := by
    simpa [compileVal] using hGoodPass
  have hPassArgs :
      evalGuardedArgs [Param.mk "x" .nat] [compileVal (.nat goodNat)] =
        .ok [.int (Int.ofNat goodNat)] := by
    unfold evalGuardedArgs
    rw [hPassNat]
    rfl
  have hPassCall :
      evalGuardedProgramCall guardedNatIncProg (fuel + 2) "inc_nat"
        [compileVal (.nat goodNat)] = .ok (.int (Int.ofNat goodNat + 1)) := by
    unfold evalGuardedProgramCall
    have hFind : guardedNatIncProg.findDecl? "inc_nat" =
        some { name := "inc_nat",
               params := [Param.mk "x" .nat],
               retTy := .nat,
               body := .prim .add [.var "x", RExpr.litInt 1] } := rfl
    rw [hFind]
    dsimp only [bind, Except.bind]
    rw [hPassArgs]
    simp [bindMany, evalRuby, rubySemantics, Semantics.eval, Semantics.evalList,
      lookupEnv, evalRLit, evalRPrim, RExpr.litInt, bind, Except.bind]
  exact And.intro hGuardNat
    (And.intro (And.intro hDefect hProgErr)
      (And.intro hProgOk
        (And.intro (And.intro hRejectNeg hRejectStr)
          (And.intro (And.intro hRejectList hRejectProd)
            (And.intro hPassNat hPassCall)))))

/-! ## Theorem 6: Fail-closed unknown classification for unbounded Lean / dynamic Ruby -/

/-- Proves fail-closed `.unknown` classification for unbounded Lean meta terms,
dynamic Ruby monkey-patching, and unconditional whole-program claims, and
`.rejectedDefect` whenever `printProgram?` rejects a defective program. -/
theorem unbounded_arbitrary_lean_or_dynamic_ruby_fails_closed
    (metaKind hookKind targetDesc : String)
    (prog : RProgram) (opts : EmitOptions) :
    And
      (And
        (classifyE2eBridge (.unboundedLeanMetaTerm metaKind) = .unknown)
        (Not (classifyE2eBridge (.unboundedLeanMetaTerm metaKind) = .verifiedBounded)))
      (And
        (And
          (classifyE2eBridge (.dynamicRubyMonkeyPatch hookKind) = .unknown)
          (Not (classifyE2eBridge (.dynamicRubyMonkeyPatch hookKind) = .verifiedBounded)))
        (And
          (And
            (classifyE2eBridge (.wholeProgramUnconditional targetDesc) = .unknown)
            (Not (classifyE2eBridge (.wholeProgramUnconditional targetDesc) = .verifiedBounded)))
          (forall errMsg, LeanRuby.Emit.printProgram? prog opts = .error errMsg ->
            And
              (classifyE2eBridge (.boundedCoreProgram prog opts) = .rejectedDefect)
              (Not (classifyE2eBridge (.boundedCoreProgram prog opts) = .verifiedBounded))))) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  next => exact And.intro rfl (fun h => by cases h)
  next => exact And.intro rfl (fun h => by cases h)
  next => exact And.intro rfl (fun h => by cases h)
  next =>
    intro errMsg hErr
    simp [classifyE2eBridge, hErr]

end LeanRuby.Emit.EndToEndBridge
