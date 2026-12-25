import Lean
import Std.Data.HashMap
import Std.Data.HashSet
import LeanRuby.CoreToRuby.Core
import LeanRuby.CoreToRuby.Compile
import LeanRuby.Frontend.Collect
import LeanRuby.Frontend.AdtExtract
import LeanRuby.Frontend.Lower

/-!
Entry point: scans the requested modules, drains the lowering queue, checks call arities and
assembles the `CoreToRuby.Prog` together with the `TranspileReport`.
-/

namespace LeanRuby.Frontend

open Lean
open Lean.Compiler.LCNF
open LeanRuby.CoreToRuby

structure TranspileReport where
  modules : List String
  exportedDecls : List String
  helperDecls : List String
  /-- Exact declaration-name sequence in the returned Core program. -/
  programDecls : List String
  /-- Theorems whose axioms are all in `standardAxioms`. -/
  erasedTheorems : List String
  /-- Theorems depending on `sorry`, user axioms or native-code axioms; must not be presented as verified. -/
  unverifiedTheorems : List String := []
  /-- For each unverified theorem, the non-standard axioms it depends on. -/
  unverifiedTheoremAxioms : List (String × List String) := []
  /-- Module declarations that were scanned but not transpiled, with the reason. -/
  skippedDecls : List SkippedDecl := []
  /-- Structures whose `Prop` fields are dropped; the Ruby boundary guards cannot enforce those invariants. -/
  unenforcedPropInvariantTypes : List String := []
  /-- Semantic proof obligations that must remain visible in generated acceptance evidence. -/
  unprovedSemanticObligations : List String := [
    "LCNF evaluation refines Core evaluation",
    "Ruby printer output refines Ruby-AST evaluation",
    "MRI execution refines Ruby-AST evaluation"]
  deriving Repr

/-- A Core program and its report, carrying the declaration-name binding as a kernel proof. -/
structure BoundTranspileArtifact where
  program : CoreToRuby.Prog
  report : TranspileReport
  programDeclBinding : report.programDecls = program.decls.map (·.name)

mutual
  /-- Check that every call in `e` names a lowered function and passes exactly its arity. Kept as
  structural mutual recursion (not `partial`) so the acceptance path stays total and auditable;
  the report-level acceptance predicate is in `Acceptance.lean`. -/
  def checkExprCallsArity (caller : String) (arityMap : Std.HashMap String Nat) :
      CoreToRuby.Expr → Except String Unit
    | .lit _ | .var _ | .unreach => .ok ()
    | .prim _ args | .ctor _ _ args => checkExprCallsArityList caller arityMap args
    | .proj _ structExpr => checkExprCallsArity caller arityMap structExpr
    | .letE _ rhs body =>
      match checkExprCallsArity caller arityMap rhs with
      | .ok () => checkExprCallsArity caller arityMap body
      | .error message => .error message
    | .cases discr arms defaultArm? =>
      match checkExprCallsArity caller arityMap discr with
      | .error message => .error message
      | .ok () =>
        match checkExprCallsArityArms caller arityMap arms with
        | .error message => .error message
        | .ok () =>
          match defaultArm? with
          | none => .ok ()
          | some defaultExpr => checkExprCallsArity caller arityMap defaultExpr
    | .call fn args =>
      match checkExprCallsArityList caller arityMap args with
      | .error message => .error message
      | .ok () =>
        match arityMap[fn]? with
        | none => .error s!"`{caller}` calls `{fn}`, which was not lowered"
        | some expected =>
          if args.length != expected then
            .error s!"arity mismatch calling `{fn}` from `{caller}`: got {args.length}, expected {expected} (partial application is unsupported)"
          else .ok ()

  def checkExprCallsArityList (caller : String) (arityMap : Std.HashMap String Nat) :
      List CoreToRuby.Expr → Except String Unit
    | [] => .ok ()
    | expression :: rest =>
      match checkExprCallsArity caller arityMap expression with
      | .error message => .error message
      | .ok () => checkExprCallsArityList caller arityMap rest

  def checkExprCallsArityArms (caller : String) (arityMap : Std.HashMap String Nat) :
      List (CoreToRuby.CaseArm CoreToRuby.Expr) → Except String Unit
    | [] => .ok ()
    | arm :: rest =>
      match checkExprCallsArity caller arityMap arm.body with
      | .error message => .error message
      | .ok () => checkExprCallsArityArms caller arityMap rest
end

/-- A successful check of a call node certifies both that its target is in the lowered arity map
and that the call supplies exactly the declared number of arguments. The recursive checker applies
this local fact to every nested call before a program can be assembled. -/
theorem checkExprCallsArity_call_target_and_arity
    (caller : String) (arityMap : Std.HashMap String Nat) (fn : String)
    (args : List CoreToRuby.Expr)
    (hCheck : checkExprCallsArity caller arityMap (.call fn args) = .ok ()) :
    ∃ expected, arityMap[fn]? = some expected ∧ args.length = expected := by
  change ((match checkExprCallsArityList caller arityMap args with
    | .error message => .error message
    | .ok () =>
      match arityMap[fn]? with
      | none => .error s!"`{caller}` calls `{fn}`, which was not lowered"
      | some expected =>
        if args.length != expected then
          .error s!"arity mismatch calling `{fn}` from `{caller}`: got {args.length}, expected {expected} (partial application is unsupported)"
        else .ok ()) : Except String Unit) = .ok () at hCheck
  cases hArgs : checkExprCallsArityList caller arityMap args with
  | error err => simp [hArgs] at hCheck
  | ok result =>
    cases result
    cases hTarget : arityMap[fn]? with
    | none => simp [hArgs, hTarget] at hCheck
    | some expected =>
      by_cases hArity : args.length = expected
      · exact ⟨expected, by simp, hArity⟩
      · simp [hArgs, hTarget, hArity] at hCheck

/-- A call to a target absent from the lowered arity map cannot pass the checker. -/
theorem checkExprCallsArity_rejects_missing_target
    (caller : String) (arityMap : Std.HashMap String Nat) (fn : String)
    (args : List CoreToRuby.Expr) (hMissing : arityMap[fn]? = none) :
    checkExprCallsArity caller arityMap (.call fn args) ≠ .ok () := by
  intro hCheck
  obtain ⟨expected, hTarget, _hArity⟩ :=
    checkExprCallsArity_call_target_and_arity caller arityMap fn args hCheck
  rw [hMissing] at hTarget
  contradiction

mutual
  /-- Structural validity predicate for Core expressions: every call names a lowered target and
  supplies exactly its declared arity. -/
  inductive ExprCallsValid (arityMap : Std.HashMap String Nat) : CoreToRuby.Expr → Prop where
    | lit (l : Lit) : ExprCallsValid arityMap (.lit l)
    | var (x : String) : ExprCallsValid arityMap (.var x)
    | unreach : ExprCallsValid arityMap .unreach
    | prim (op : PrimOp) (args : List CoreToRuby.Expr)
        (hargs : ExprListCallsValid arityMap args) : ExprCallsValid arityMap (.prim op args)
    | ctor (tn cn : String) (args : List CoreToRuby.Expr)
        (hargs : ExprListCallsValid arityMap args) : ExprCallsValid arityMap (.ctor tn cn args)
    | proj (idx : Nat) (se : CoreToRuby.Expr)
        (hse : ExprCallsValid arityMap se) : ExprCallsValid arityMap (.proj idx se)
    | letE (x : String) (rhs body : CoreToRuby.Expr)
        (hrhs : ExprCallsValid arityMap rhs) (hbody : ExprCallsValid arityMap body) :
        ExprCallsValid arityMap (.letE x rhs body)
    | cases (discr : CoreToRuby.Expr) (arms : List (CoreToRuby.CaseArm CoreToRuby.Expr))
        (default? : Option CoreToRuby.Expr)
        (hdiscr : ExprCallsValid arityMap discr)
        (harms : CaseArmsCallsValid arityMap arms)
        (hdef : ∀ e, default? = some e → ExprCallsValid arityMap e) :
        ExprCallsValid arityMap (.cases discr arms default?)
    | call (fn : String) (args : List CoreToRuby.Expr) (expected : Nat)
        (hargs : ExprListCallsValid arityMap args)
        (htarget : arityMap[fn]? = some expected) (harity : args.length = expected) :
        ExprCallsValid arityMap (.call fn args)

  inductive ExprListCallsValid (arityMap : Std.HashMap String Nat) : List CoreToRuby.Expr → Prop where
    | nil : ExprListCallsValid arityMap []
    | cons (e : CoreToRuby.Expr) (es : List CoreToRuby.Expr)
        (he : ExprCallsValid arityMap e) (hes : ExprListCallsValid arityMap es) :
        ExprListCallsValid arityMap (e :: es)

  inductive CaseArmsCallsValid (arityMap : Std.HashMap String Nat) :
      List (CoreToRuby.CaseArm CoreToRuby.Expr) → Prop where
    | nil : CaseArmsCallsValid arityMap []
    | cons (a : CoreToRuby.CaseArm CoreToRuby.Expr)
        (rest : List (CoreToRuby.CaseArm CoreToRuby.Expr))
        (ha : ExprCallsValid arityMap a.body) (hrest : CaseArmsCallsValid arityMap rest) :
        CaseArmsCallsValid arityMap (a :: rest)
end

theorem checkExprCallsArity_lit_eq (caller : String) (arityMap : Std.HashMap String Nat)
    (l : Lit) : checkExprCallsArity caller arityMap (.lit l) = .ok () := by rfl

theorem checkExprCallsArity_var_eq (caller : String) (arityMap : Std.HashMap String Nat)
    (x : String) : checkExprCallsArity caller arityMap (.var x) = .ok () := by rfl

theorem checkExprCallsArity_unreach_eq (caller : String) (arityMap : Std.HashMap String Nat) :
    checkExprCallsArity caller arityMap .unreach = .ok () := by rfl

theorem checkExprCallsArity_prim_eq (caller : String) (arityMap : Std.HashMap String Nat)
    (op : PrimOp) (args : List CoreToRuby.Expr) :
    checkExprCallsArity caller arityMap (.prim op args) =
      checkExprCallsArityList caller arityMap args := by rfl

theorem checkExprCallsArity_ctor_eq (caller : String) (arityMap : Std.HashMap String Nat)
    (tn cn : String) (args : List CoreToRuby.Expr) :
    checkExprCallsArity caller arityMap (.ctor tn cn args) =
      checkExprCallsArityList caller arityMap args := by rfl

theorem checkExprCallsArity_proj_eq (caller : String) (arityMap : Std.HashMap String Nat)
    (idx : Nat) (se : CoreToRuby.Expr) :
    checkExprCallsArity caller arityMap (.proj idx se) =
      checkExprCallsArity caller arityMap se := by rfl

theorem checkExprCallsArity_letE_eq (caller : String) (arityMap : Std.HashMap String Nat)
    (x : String) (rhs body : CoreToRuby.Expr) :
    checkExprCallsArity caller arityMap (.letE x rhs body) =
      (match checkExprCallsArity caller arityMap rhs with
      | .ok () => checkExprCallsArity caller arityMap body
      | .error message => .error message) := by rfl

/-- Explicit unfolding equation for the `.cases` branch of the structural mutual checker. The
checker compiles to `Term.brecOn`; unfolding both recursive call sites and splitting on the optional
default exposes the definitional reduction. -/
theorem checkExprCallsArity_cases_eq (caller : String) (arityMap : Std.HashMap String Nat)
    (discr : CoreToRuby.Expr) (arms : List (CoreToRuby.CaseArm CoreToRuby.Expr))
    (default? : Option CoreToRuby.Expr) :
    checkExprCallsArity caller arityMap (.cases discr arms default?) =
      (match checkExprCallsArity caller arityMap discr with
      | .error message => .error message
      | .ok () =>
        match checkExprCallsArityArms caller arityMap arms with
        | .error message => .error message
        | .ok () =>
          match default? with
          | none => .ok ()
          | some defaultExpr => checkExprCallsArity caller arityMap defaultExpr) := by
  delta checkExprCallsArity checkExprCallsArityList checkExprCallsArityArms
  simp only [Term.brecOn_2.go, Term.brecOn.go, checkExprCallsArity._f,
    checkExprCallsArityList._f, checkExprCallsArityArms._f]
  cases default? with
  | none => rfl
  | some d => rfl

theorem checkExprCallsArity_call_eq (caller : String) (arityMap : Std.HashMap String Nat)
    (fn : String) (args : List CoreToRuby.Expr) :
    checkExprCallsArity caller arityMap (.call fn args) =
      (match checkExprCallsArityList caller arityMap args with
      | .error message => .error message
      | .ok () =>
        match arityMap[fn]? with
        | none => .error s!"`{caller}` calls `{fn}`, which was not lowered"
        | some expected =>
          if args.length != expected then
            .error s!"arity mismatch calling `{fn}` from `{caller}`: got {args.length}, expected {expected} (partial application is unsupported)"
          else .ok ()) := by rfl

theorem checkExprCallsArityList_nil_eq (caller : String) (arityMap : Std.HashMap String Nat) :
    checkExprCallsArityList caller arityMap [] = .ok () := by rfl

theorem checkExprCallsArityList_cons_eq (caller : String) (arityMap : Std.HashMap String Nat)
    (e : CoreToRuby.Expr) (es : List CoreToRuby.Expr) :
    checkExprCallsArityList caller arityMap (e :: es) =
      (match checkExprCallsArity caller arityMap e with
      | .error message => .error message
      | .ok () => checkExprCallsArityList caller arityMap es) := by rfl

theorem checkExprCallsArityArms_nil_eq (caller : String) (arityMap : Std.HashMap String Nat) :
    checkExprCallsArityArms caller arityMap [] = .ok () := by rfl

theorem checkExprCallsArityArms_cons_eq (caller : String) (arityMap : Std.HashMap String Nat)
    (arm : CoreToRuby.CaseArm CoreToRuby.Expr)
    (rest : List (CoreToRuby.CaseArm CoreToRuby.Expr)) :
    checkExprCallsArityArms caller arityMap (arm :: rest) =
      (match checkExprCallsArity caller arityMap arm.body with
      | .error message => .error message
      | .ok () => checkExprCallsArityArms caller arityMap rest) := by rfl

/-- Recursive soundness of the expression call-arity checker, proved by induction on the nested
`CoreToRuby.Expr` syntax through `Term.rec`. -/
theorem checkExprCallsArity_sound (caller : String) (arityMap : Std.HashMap String Nat)
    (e : CoreToRuby.Expr) :
    checkExprCallsArity caller arityMap e = .ok () → ExprCallsValid arityMap e := by
  refine Term.rec
    (motive_1 := fun e => checkExprCallsArity caller arityMap e = .ok () → ExprCallsValid arityMap e)
    (motive_2 := fun es => checkExprCallsArityList caller arityMap es = .ok () → ExprListCallsValid arityMap es)
    (motive_3 := fun arms => checkExprCallsArityArms caller arityMap arms = .ok () → CaseArmsCallsValid arityMap arms)
    (motive_4 := fun opt => ∀ e, opt = some e → checkExprCallsArity caller arityMap e = .ok () → ExprCallsValid arityMap e)
    (motive_5 := fun arm => checkExprCallsArity caller arityMap arm.body = .ok () → ExprCallsValid arityMap arm.body)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ e
  case refine_1 =>
    intro l hCheck
    exact ExprCallsValid.lit l
  case refine_2 =>
    intro name hCheck
    exact ExprCallsValid.var name
  case refine_3 =>
    intro hCheck
    exact ExprCallsValid.unreach
  case refine_4 =>
    intro op args ih hCheck
    rw [checkExprCallsArity_prim_eq] at hCheck
    exact ExprCallsValid.prim op args (ih hCheck)
  case refine_5 =>
    intro tn cn args ih hCheck
    rw [checkExprCallsArity_ctor_eq] at hCheck
    exact ExprCallsValid.ctor tn cn args (ih hCheck)
  case refine_6 =>
    intro idx se ih hCheck
    rw [checkExprCallsArity_proj_eq] at hCheck
    exact ExprCallsValid.proj idx se (ih hCheck)
  case refine_7 =>
    intro x rhs body ihRhs ihBody hCheck
    rw [checkExprCallsArity_letE_eq] at hCheck
    cases hRhs : checkExprCallsArity caller arityMap rhs with
    | error m => simp [hRhs] at hCheck
    | ok u =>
      cases u
      simp only [hRhs] at hCheck
      exact ExprCallsValid.letE x rhs body (ihRhs hRhs) (ihBody hCheck)
  case refine_8 =>
    intro discr arms default? ihDiscr ihArms ihDefault hCheck
    rw [checkExprCallsArity_cases_eq] at hCheck
    cases hDiscr : checkExprCallsArity caller arityMap discr with
    | error m => simp [hDiscr] at hCheck
    | ok ud =>
      cases ud
      cases hArms : checkExprCallsArityArms caller arityMap arms with
      | error m => simp [hDiscr, hArms] at hCheck
      | ok ua =>
        cases ua
        simp only [hDiscr, hArms] at hCheck
        refine ExprCallsValid.cases discr arms default? (ihDiscr hDiscr) (ihArms hArms) ?_
        intro e hEq
        have hE : checkExprCallsArity caller arityMap e = .ok () := by
          cases hEq
          simpa using hCheck
        exact ihDefault e hEq hE
  case refine_9 =>
    intro fn args ihArgs hCheck
    obtain ⟨expected, hTarget, hArity⟩ :=
      checkExprCallsArity_call_target_and_arity caller arityMap fn args hCheck
    rw [checkExprCallsArity_call_eq] at hCheck
    cases hArgs : checkExprCallsArityList caller arityMap args with
    | error m => simp [hArgs] at hCheck
    | ok u =>
      cases u
      exact ExprCallsValid.call fn args expected (ihArgs hArgs) hTarget hArity
  case refine_10 =>
    intro hCheck
    exact ExprListCallsValid.nil
  case refine_11 =>
    intro head tail ihHead ihTail hCheck
    rw [checkExprCallsArityList_cons_eq] at hCheck
    cases hHead : checkExprCallsArity caller arityMap head with
    | error m => simp [hHead] at hCheck
    | ok u =>
      cases u
      simp only [hHead] at hCheck
      exact ExprListCallsValid.cons head tail (ihHead hHead) (ihTail hCheck)
  case refine_12 =>
    intro hCheck
    exact CaseArmsCallsValid.nil
  case refine_13 =>
    intro head tail ihHead ihTail hCheck
    rw [checkExprCallsArityArms_cons_eq] at hCheck
    cases hBody : checkExprCallsArity caller arityMap head.body with
    | error m => simp [hBody] at hCheck
    | ok u =>
      cases u
      simp only [hBody] at hCheck
      exact CaseArmsCallsValid.cons head tail (ihHead hBody) (ihTail hCheck)
  case refine_14 =>
    intro e hEq hCheck
    cases hEq
  case refine_15 =>
    intro val ih e hEq hCheck
    cases hEq
    exact ih hCheck
  case refine_16 =>
    intro ctorName binders body ih
    exact ih

/-- Soundness of the list checker obtained by wrapping the list in a primitive expression. -/
theorem checkExprCallsArityList_sound (caller : String) (arityMap : Std.HashMap String Nat)
    (es : List CoreToRuby.Expr) :
    checkExprCallsArityList caller arityMap es = .ok () → ExprListCallsValid arityMap es := by
  intro hList
  have hPrim : checkExprCallsArity caller arityMap (.prim .natAdd es) = .ok () := by
    rw [checkExprCallsArity_prim_eq]
    exact hList
  have hValid := checkExprCallsArity_sound caller arityMap (.prim .natAdd es) hPrim
  cases hValid with
  | prim _ _ hargs => exact hargs

/-- Soundness of the case-arm list checker obtained by wrapping the arms in a cases expression. -/
theorem checkExprCallsArityArms_sound (caller : String) (arityMap : Std.HashMap String Nat)
    (arms : List (CoreToRuby.CaseArm CoreToRuby.Expr)) :
    checkExprCallsArityArms caller arityMap arms = .ok () → CaseArmsCallsValid arityMap arms := by
  intro hArms
  have hCases : checkExprCallsArity caller arityMap (.cases (.lit .unit) arms none) = .ok () := by
    rw [checkExprCallsArity_cases_eq]
    simp [checkExprCallsArity_lit_eq, hArms]
  have hValid := checkExprCallsArity_sound caller arityMap (.cases (.lit .unit) arms none) hCases
  cases hValid with
  | cases _ _ _ _ harms _ => exact harms

/-- Check that a Core program has no duplicate declaration names, that every declaration body passes
the recursive call-arity checker under the program-wide arity map. -/
private def buildProgramArityMap (decls : List CoreToRuby.Decl) (arityMap : Std.HashMap String Nat) :
    Except String (Std.HashMap String Nat) :=
  match decls with
  | [] => .ok arityMap
  | decl :: rest =>
    if arityMap.contains decl.name then
      .error s!"duplicate lowered declaration `{decl.name}`"
    else
      buildProgramArityMap rest (arityMap.insert decl.name decl.params.length)

private def checkProgramDeclBodies (decls : List CoreToRuby.Decl)
    (arityMap : Std.HashMap String Nat) : Except String Unit :=
  match decls with
  | [] => .ok ()
  | decl :: rest =>
    match checkExprCallsArity decl.name arityMap decl.body with
    | .error message => .error message
    | .ok () => checkProgramDeclBodies rest arityMap

def checkProgCallsArity (prog : CoreToRuby.Prog) : Except String Unit :=
  match buildProgramArityMap prog.decls {} with
  | .error message => .error message
  | .ok arityMap => checkProgramDeclBodies prog.decls arityMap

/-- A `.letE` whose body contains a call to an unlowered target is rejected. -/
theorem checkExprCallsArity_rejects_missing_in_let_body
    (caller : String) (arityMap : Std.HashMap String Nat)
    (x : String) (rhs : CoreToRuby.Expr) (missing : String)
    (args : List CoreToRuby.Expr) (hMissing : arityMap[missing]? = none) :
    checkExprCallsArity caller arityMap (.letE x rhs (.call missing args)) ≠ .ok () := by
  intro hCheck
  rw [checkExprCallsArity_letE_eq] at hCheck
  cases hRhs : checkExprCallsArity caller arityMap rhs with
  | error m => simp [hRhs] at hCheck
  | ok u =>
    cases u
    simp only [hRhs] at hCheck
    exact checkExprCallsArity_rejects_missing_target caller arityMap missing args hMissing hCheck

/-- A `.cases` whose arm body contains a call to an unlowered target is rejected. -/
theorem checkExprCallsArity_rejects_missing_in_case_arm
    (caller : String) (arityMap : Std.HashMap String Nat)
    (discr : CoreToRuby.Expr) (cn : String) (bs : List String)
    (rest : List (CoreToRuby.CaseArm CoreToRuby.Expr))
    (default? : Option CoreToRuby.Expr) (missing : String)
    (args : List CoreToRuby.Expr) (hMissing : arityMap[missing]? = none) :
    checkExprCallsArity caller arityMap
      (.cases discr ({ ctorName := cn, binders := bs, body := .call missing args } :: rest) default?)
      ≠ .ok () := by
  intro hCheck
  rw [checkExprCallsArity_cases_eq] at hCheck
  cases hDiscr : checkExprCallsArity caller arityMap discr with
  | error m => simp [hDiscr] at hCheck
  | ok u =>
    cases u
    simp only [hDiscr] at hCheck
    rw [checkExprCallsArityArms_cons_eq] at hCheck
    cases hBody : checkExprCallsArity caller arityMap
        ({ ctorName := cn, binders := bs, body := .call missing args } :
          CoreToRuby.CaseArm CoreToRuby.Expr).body with
    | error m => simp [hBody] at hCheck
    | ok u =>
      exact checkExprCallsArity_rejects_missing_target caller arityMap missing args hMissing hBody

mutual
  /-- Structural validity predicate for the Ruby AST mirror of `CoreToRuby.Expr`. -/
  inductive RExprCallsValid (arityMap : Std.HashMap String Nat) : CoreToRuby.RExpr → Prop where
    | lit (l : RLit) : RExprCallsValid arityMap (.lit l)
    | var (x : String) : RExprCallsValid arityMap (.var x)
    | unreach : RExprCallsValid arityMap .unreach
    | prim (op : RPrim) (args : List CoreToRuby.RExpr)
        (hargs : RExprListCallsValid arityMap args) : RExprCallsValid arityMap (.prim op args)
    | ctor (tn cn : String) (args : List CoreToRuby.RExpr)
        (hargs : RExprListCallsValid arityMap args) : RExprCallsValid arityMap (.ctor tn cn args)
    | proj (idx : Nat) (se : CoreToRuby.RExpr)
        (hse : RExprCallsValid arityMap se) : RExprCallsValid arityMap (.proj idx se)
    | letE (x : String) (rhs body : CoreToRuby.RExpr)
        (hrhs : RExprCallsValid arityMap rhs) (hbody : RExprCallsValid arityMap body) :
        RExprCallsValid arityMap (.letE x rhs body)
    | cases (discr : CoreToRuby.RExpr) (arms : List (CoreToRuby.CaseArm CoreToRuby.RExpr))
        (default? : Option CoreToRuby.RExpr)
        (hdiscr : RExprCallsValid arityMap discr)
        (harms : RCaseArmsCallsValid arityMap arms)
        (hdef : ∀ e, default? = some e → RExprCallsValid arityMap e) :
        RExprCallsValid arityMap (.cases discr arms default?)
    | send (fn : String) (args : List CoreToRuby.RExpr) (expected : Nat)
        (hargs : RExprListCallsValid arityMap args)
        (htarget : arityMap[fn]? = some expected) (harity : args.length = expected) :
        RExprCallsValid arityMap (.send fn args)

  inductive RExprListCallsValid (arityMap : Std.HashMap String Nat) : List CoreToRuby.RExpr → Prop where
    | nil : RExprListCallsValid arityMap []
    | cons (e : CoreToRuby.RExpr) (es : List CoreToRuby.RExpr)
        (he : RExprCallsValid arityMap e) (hes : RExprListCallsValid arityMap es) :
        RExprListCallsValid arityMap (e :: es)

  inductive RCaseArmsCallsValid (arityMap : Std.HashMap String Nat) :
      List (CoreToRuby.CaseArm CoreToRuby.RExpr) → Prop where
    | nil : RCaseArmsCallsValid arityMap []
    | cons (a : CoreToRuby.CaseArm CoreToRuby.RExpr)
        (rest : List (CoreToRuby.CaseArm CoreToRuby.RExpr))
        (ha : RExprCallsValid arityMap a.body) (hrest : RCaseArmsCallsValid arityMap rest) :
        RCaseArmsCallsValid arityMap (a :: rest)
end

theorem compileExprList_length (es : List CoreToRuby.Expr) :
    (CoreToRuby.compileExprList es).length = es.length := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    change (CoreToRuby.compileExpr e :: CoreToRuby.compileExprList rest).length = (e :: rest).length
    simp [ih]

theorem compileExpr_preserves_callsValid (arityMap : Std.HashMap String Nat)
    (e : CoreToRuby.Expr) (hValid : ExprCallsValid arityMap e) :
    RExprCallsValid arityMap (CoreToRuby.compileExpr e) := by
  refine ExprCallsValid.rec
    (motive_1 := fun e _ => RExprCallsValid arityMap (CoreToRuby.compileExpr e))
    (motive_2 := fun es _ => RExprListCallsValid arityMap (CoreToRuby.compileExprList es))
    (motive_3 := fun arms _ => RCaseArmsCallsValid arityMap (CoreToRuby.compileArms arms))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hValid
  · intro l
    exact RExprCallsValid.lit (CoreToRuby.compileLit l)
  · intro x
    exact RExprCallsValid.var x
  · exact RExprCallsValid.unreach
  · intro op args hargs ih
    rw [show CoreToRuby.compileExpr (.prim op args) =
        .prim (CoreToRuby.compilePrimOp op) (CoreToRuby.compileExprList args) from rfl]
    exact RExprCallsValid.prim _ _ ih
  · intro tn cn args hargs ih
    rw [show CoreToRuby.compileExpr (.ctor tn cn args) =
        .ctor tn cn (CoreToRuby.compileExprList args) from rfl]
    exact RExprCallsValid.ctor tn cn _ ih
  · intro idx se hse ih
    rw [show CoreToRuby.compileExpr (.proj idx se) =
        .proj idx (CoreToRuby.compileExpr se) from rfl]
    exact RExprCallsValid.proj idx _ ih
  · intro x rhs body hrhs hbody ihRhs ihBody
    rw [show CoreToRuby.compileExpr (.letE x rhs body) =
        .letE x (CoreToRuby.compileExpr rhs) (CoreToRuby.compileExpr body) from rfl]
    exact RExprCallsValid.letE x _ _ ihRhs ihBody
  · intro discr arms default? hdiscr harms hdef ihDiscr ihArms ihDefault
    rw [show CoreToRuby.compileExpr (.cases discr arms default?) =
        .cases (CoreToRuby.compileExpr discr) (CoreToRuby.compileArms arms)
          (CoreToRuby.compileOptExpr default?) from rfl]
    refine RExprCallsValid.cases _ _ _ ihDiscr ihArms ?_
    intro er hSome
    cases default? with
    | none =>
      rw [show CoreToRuby.compileOptExpr none = none from rfl] at hSome
      cases hSome
    | some e =>
      rw [show CoreToRuby.compileOptExpr (some e) = some (CoreToRuby.compileExpr e) from rfl] at hSome
      cases hSome
      exact ihDefault e rfl
  · intro fn args expected hargs htarget harity ihArgs
    rw [show CoreToRuby.compileExpr (.call fn args) =
        .call fn (CoreToRuby.compileExprList args) from rfl]
    exact RExprCallsValid.send fn _ expected ihArgs htarget (by
      rw [compileExprList_length]
      exact harity)
  · exact RExprListCallsValid.nil
  · intro e es he hes ihE ihEs
    rw [show CoreToRuby.compileExprList (e :: es) =
        CoreToRuby.compileExpr e :: CoreToRuby.compileExprList es from rfl]
    exact RExprListCallsValid.cons _ _ ihE ihEs
  · exact RCaseArmsCallsValid.nil
  · intro a rest ha hrest ihA ihRest
    rw [show CoreToRuby.compileArms (a :: rest) =
        (CoreToRuby.CaseArm.mk a.ctorName a.binders (CoreToRuby.compileExpr a.body)) ::
          CoreToRuby.compileArms rest from rfl]
    exact RCaseArmsCallsValid.cons _ _ ihA ihRest

theorem compileExprList_preserves_callsValid (arityMap : Std.HashMap String Nat)
    (es : List CoreToRuby.Expr) (hValid : ExprListCallsValid arityMap es) :
    RExprListCallsValid arityMap (CoreToRuby.compileExprList es) := by
  have hPrim : RExprCallsValid arityMap
      (CoreToRuby.compileExpr (.prim .natAdd es)) :=
    compileExpr_preserves_callsValid arityMap (.prim .natAdd es)
      (ExprCallsValid.prim .natAdd es hValid)
  rw [show CoreToRuby.compileExpr (.prim .natAdd es) =
      .prim (CoreToRuby.compilePrimOp .natAdd) (CoreToRuby.compileExprList es) from rfl] at hPrim
  cases hPrim with
  | prim _ _ hargs => exact hargs

theorem compileArms_preserves_callsValid (arityMap : Std.HashMap String Nat)
    (arms : List (CoreToRuby.CaseArm CoreToRuby.Expr))
    (hValid : CaseArmsCallsValid arityMap arms) :
    RCaseArmsCallsValid arityMap (CoreToRuby.compileArms arms) := by
  have hCases : RExprCallsValid arityMap
      (CoreToRuby.compileExpr (.cases (.lit .unit) arms none)) :=
    compileExpr_preserves_callsValid arityMap (.cases (.lit .unit) arms none)
      (ExprCallsValid.cases (.lit .unit) arms none (ExprCallsValid.lit .unit) hValid
        (fun e hEq => by cases hEq))
  rw [show CoreToRuby.compileExpr (.cases (.lit .unit) arms none) =
      .cases (CoreToRuby.compileExpr (.lit .unit)) (CoreToRuby.compileArms arms)
        (CoreToRuby.compileOptExpr none) from rfl] at hCases
  cases hCases with
  | cases _ _ _ _ harms _ => exact harms

#print axioms checkExprCallsArity_sound
#print axioms checkExprCallsArityList_sound
#print axioms checkExprCallsArityArms_sound
#print axioms compileExpr_preserves_callsValid
#print axioms compileExprList_preserves_callsValid
#print axioms compileArms_preserves_callsValid
#print axioms checkExprCallsArity_rejects_missing_in_let_body
#print axioms checkExprCallsArity_rejects_missing_in_case_arm

def transpileModulesBound (modules : List Name) (explicitDecls : List Name := []) :
    CoreM BoundTranspileArtifact := do
  let env ← getEnv
  let mut targetDefs : Array Name := explicitDecls.toArray
  let mut certified : Array Name := #[]
  let mut uncertified : Array UncertifiedTheorem := #[]
  let mut skipped : Array SkippedDecl := #[]
  for modName in modules do
    let scan ← collectModuleDeclsAndTheorems env modName
    if explicitDecls.isEmpty then
      targetDefs := targetDefs ++ scan.defs
      skipped := skipped ++ scan.skippedDecls
    certified := certified ++ scan.certifiedTheorems
    uncertified := uncertified ++ scan.uncertifiedTheorems
  for declName in explicitDecls do
    match env.find? declName with
    | some (.defnInfo _) => pure ()
    | some (.thmInfo _) => throwError s!"`{declName}` is a theorem (Prop proof) and cannot be transpiled to runtime Ruby"
    | some _ => throwError s!"`{declName}` is not a computable Lean definition"
    | none => throwError s!"declaration `{declName}` not found in imported modules"

  let mut unenforcedPropTypes : Array Name := #[]
  for declName in targetDefs do
    unenforcedPropTypes := unenforcedPropTypes ++ (← Meta.MetaM.run' (inspectExportedSignature declName))

  let initialQueue : Array QueuedFn := Id.run do
    let mut seen : Std.HashSet Name := {}
    let mut queue : Array QueuedFn := #[]
    for declName in targetDefs do
      if !seen.contains declName then
        seen := seen.insert declName
        queue := queue.push ⟨declName, none⟩
    return queue
  let initState : LowerState :=
    { queuedFns := initialQueue
      queuedFnNames := Std.HashSet.ofList (initialQueue.toList.map (·.name)) }
  let (decls, loweredState) ← (do
    let mut lowered : Array CoreToRuby.Decl := #[]
    let mut idx := 0
    -- The queue grows while lowering (callees are appended), so re-read its size each iteration.
    while true do
      let queueState : LowerState ← get
      let some queued := queueState.queuedFns[idx]? | break
      let fnName := queued.name
      modify fun (state : LowerState) => { state with currentFnIdx := some idx }
      idx := idx + 1
      lowered := lowered.push (← lowerOneDecl fnName)
    let finalState : LowerState ← get
    return lowered ++ finalState.extraDecls
  ).run initState

  let mut arityMap : Std.HashMap String Nat := {}
  for decl in decls do
    -- Why: two lowered declarations with one Ruby-visible name would overwrite each other's arity.
    if arityMap.contains decl.name then
      throwError s!"duplicate lowered declaration `{decl.name}`"
    arityMap := arityMap.insert decl.name decl.params.length
  for decl in decls do
    match checkExprCallsArity decl.name arityMap decl.body with
    | .ok () => pure ()
    | .error msg => throwError msg

  -- Transitive closure of used ADTs across signatures and ADT fields
  let mut pendingAdts := loweredState.usedAdts
  for decl in decls do
    for param in decl.params do
      pendingAdts := collectAdtsFromTy pendingAdts param.ty
    pendingAdts := collectAdtsFromTy pendingAdts decl.retTy

  let (adtInfos, adtPropTypes) ← Meta.MetaM.run' do
    let mut pending := pendingAdts
    let mut infos : Array AdtInfo := #[]
    let mut propTypes : Array Name := #[]
    let mut idx := 0
    while idx < pending.order.size do
      let indName := pending.order[idx]!
      idx := idx + 1
      if isBuiltinAdtName indName then
        continue
      let (info, propWrappers) ← extractAdtInfo env indName
      infos := infos.push info
      propTypes := propTypes ++ propWrappers
      for ctor in info.ctors do
        for field in ctor.fields do
          pending := collectAdtsFromTy pending field.ty
    return (infos, propTypes)

  let exportedNames := targetDefs.toList.map (fun (n : Name) => n.toString)
  let exportedNameSet : Std.HashSet String := Std.HashSet.ofList exportedNames
  let loweredNames : Std.HashSet String := Std.HashSet.ofList (decls.toList.map (·.name))
  let helperNames := (decls.toList.map (fun (decl : CoreToRuby.Decl) => decl.name)).filter (!exportedNameSet.contains ·)
  let unenforcedNames := (unenforcedPropTypes ++ adtPropTypes).foldl (init := (#[] : Array String))
    fun acc n => if acc.contains n.toString then acc else acc.push n.toString
  let report : TranspileReport :=
    { modules := modules.map (fun (n : Name) => n.toString)
      exportedDecls := exportedNames
      helperDecls := helperNames
      programDecls := decls.toList.map (·.name)
      erasedTheorems := certified.toList.map (fun (n : Name) => n.toString)
      unverifiedTheorems := uncertified.toList.map (·.name.toString)
      unverifiedTheoremAxioms :=
        uncertified.toList.map fun uncertifiedTheorem => (uncertifiedTheorem.name.toString, uncertifiedTheorem.nonStandardAxioms.map (·.toString))
      -- A private definition that an exported function calls was lowered as a helper, not skipped.
      skippedDecls := skipped.toList.filter fun skippedDecl => !loweredNames.contains skippedDecl.internalName
      unenforcedPropInvariantTypes := unenforcedNames.toList }
  let program : CoreToRuby.Prog := { adts := adtInfos.toList, decls := decls.toList }
  return {
    program := program
    report := report
    programDeclBinding := by rfl
  }

/-- Compatibility API for consumers that do not need the proof-carrying report/program pair. -/
def transpileModules (modules : List Name) (explicitDecls : List Name := []) :
    CoreM (CoreToRuby.Prog × TranspileReport) := do
  let artifact ← transpileModulesBound modules explicitDecls
  return (artifact.program, artifact.report)

end LeanRuby.Frontend
