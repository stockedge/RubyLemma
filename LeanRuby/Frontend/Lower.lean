import Lean
import Std.Data.HashMap
import Std.Data.HashSet
import LeanRuby.CoreToRuby.Core
import LeanRuby.Frontend.Naming
import LeanRuby.Frontend.TypeLower
import LeanRuby.Frontend.PrimMap
import LeanRuby.Frontend.AdtExtract

/-!
Lowering of one LCNF mono-phase declaration (`Code`) to a Core `CoreToRuby.Decl`, including join
points / local functions lifted to helper declarations, and the lowering queue state that records
which declarations call which (for error call chains).
-/

namespace LeanRuby.Frontend

open Lean
open Lean.Compiler.LCNF
open LeanRuby.CoreToRuby

/-- Lean's compiler rewrites unused runtime parameters to `lcVoid`. Those binders are not Ruby arguments. -/
def voidOrErased (ty : Lean.Expr) : Bool :=
  ty.isErased || ty.getAppFn.constName? == some ``lcVoid

/-- Case parameters retained as Core/Ruby runtime binders, in their original constructor order. -/
def runtimeCaseParams (params : Array (Param .pure)) : Array (Param .pure) :=
  params.filter fun param => !voidOrErased param.type

/-- The case binder filter retains exactly the original non-erased parameters. -/
theorem runtimeCaseParams_spec (params : Array (Param .pure)) (param : Param .pure) :
    param ∈ runtimeCaseParams params ↔ param ∈ params ∧ !voidOrErased param.type := by
  simp [runtimeCaseParams]

#print axioms runtimeCaseParams_spec

/-- Fail-closed check that retained LCNF case binders match constructor runtime fields. -/
def checkCaseBinderArity (ctorName : Name) (binderCount fieldCount : Nat) : Except String Unit :=
  if binderCount = fieldCount then .ok ()
  else .error s!"constructor case `{ctorName}` has {binderCount} retained LCNF binders but {fieldCount} runtime fields"

/-- A successful constructor case arity check guarantees exact runtime binder/field equality. -/
theorem checkCaseBinderArity_ok_iff (ctorName : Name) (binderCount fieldCount : Nat) :
    checkCaseBinderArity ctorName binderCount fieldCount = .ok () ↔ binderCount = fieldCount := by
  simp [checkCaseBinderArity]

#print axioms checkCaseBinderArity_ok_iff

structure LoweredFun where
  helperName : String
  capturedVars : List (String × Ty)
  capturedFVars : List FVarId
  deriving Repr

/-- A function awaiting lowering and the queue slot of the function whose body first referenced it. -/
structure QueuedFn where
  name : Name
  requestedByIdx : Option Nat

structure LowerState where
  varNames : Std.HashMap FVarId String := {}
  varOrder : Array (FVarId × String) := #[]
  varTypes : Std.HashMap FVarId Lean.Expr := {}
  erasedVars : Std.HashSet FVarId := {}
  usedNames : Std.HashSet String := {}
  fvarInducts : Std.HashMap FVarId Name := {}
  localFuns : Std.HashMap FVarId LoweredFun := {}
  extraDecls : Array Decl := #[]
  usedAdts : OrderedNameSet := {}
  queuedFns : Array QueuedFn := #[]
  queuedFnNames : Std.HashSet Name := {}
  currentFnIdx : Option Nat := none
  localCounter : Nat := 0

abbrev LowerM := StateT LowerState CoreM

def allocVar (fvarId : FVarId) (hint : Name) (ty : Lean.Expr) : LowerM String := do
  let lowerState : LowerState ← get
  if let some existing := lowerState.varNames[fvarId]? then
    return existing
  let finalName := freshNameIn lowerState.usedNames (cleanIdentBase hint)
  modify fun (state : LowerState) =>
    { state with
      varNames := state.varNames.insert fvarId finalName
      varOrder := state.varOrder.push (fvarId, finalName)
      varTypes := state.varTypes.insert fvarId ty
      usedNames := state.usedNames.insert finalName }
  return finalName

def markErased (fvarId : FVarId) : LowerM Unit :=
  modify fun (state : LowerState) => { state with erasedVars := state.erasedVars.insert fvarId }

def recordAdt (indName : Name) : LowerM Unit := do
  if isBuiltinAdtName indName then
    return ()
  modify fun (state : LowerState) => { state with usedAdts := state.usedAdts.insert indName }

/-- Callees are lowered on demand, so only the library functions an exported function reaches are emitted. -/
def enqueueFn (fnName : Name) : LowerM Unit :=
  modify fun (state : LowerState) =>
    if state.queuedFnNames.contains fnName then state
    else
      { state with
        queuedFnNames := state.queuedFnNames.insert fnName
        queuedFns := state.queuedFns.push ⟨fnName, state.currentFnIdx⟩ }

/-- Names from the exported root down to the function at `idx`, following who first referenced whom. -/
private def requestChain (queuedFns : Array QueuedFn) (idx? : Option Nat) : List Name := Id.run do
  let mut chain : List Name := []
  let mut cursor := idx?
  while true do
    let some idx := cursor | break
    let some queued := queuedFns[idx]? | break
    chain := queued.name :: chain
    cursor := queued.requestedByIdx
  return chain

private def recordFVarInduct (fvarId : FVarId) (tyExpr : Lean.Expr) : LowerM Unit := do
  let env ← getEnv
  if let .const indNm _ := tyExpr.getAppFn then
    if let some (.inductInfo _) := env.find? indNm then
      modify fun (state : LowerState) => { state with fvarInducts := state.fvarInducts.insert fvarId indNm }

private def lowerTyOrThrow (env : Environment) (e : Lean.Expr) : LowerM Ty := do
  match lowerTyChecked env e with
  | .ok t => return t
  | .error msg => throwError msg

private def lowerArgExpr (arg : Arg .pure) : LowerM (Option CoreToRuby.Expr) := do
  match arg with
  | .erased | .type _ => return none
  | .fvar fvarId =>
    let lowerState : LowerState ← get
    if lowerState.erasedVars.contains fvarId then
      return none
    match lowerState.varNames[fvarId]? with
    | some v => return some (.var v)
    | none =>
      if let some localFun := lowerState.localFuns[fvarId]? then
        throwError s!"higher-order local function `{localFun.helperName}` passed as value is not supported in first-order verified Ruby subset"
      throwError s!"unbound LCNF fvar `{fvarId.name}`"

private def lowerArgs (args : Array (Arg .pure)) : LowerM (List CoreToRuby.Expr) := do
  let mut lowered : Array CoreToRuby.Expr := #[]
  for arg in args do
    if let some e ← lowerArgExpr arg then
      lowered := lowered.push e
  return lowered.toList

/-- Core variable reference emitted for an LCNF free-variable reference. -/
def lowerVarExpr (name : String) : CoreToRuby.Expr := .var name

/-- Core boolean literal emitted for `Bool.true` / `Bool.false`. -/
def lowerBoolExpr (b : Bool) : CoreToRuby.Expr := .lit (.bool b)

/-- Core unit literal emitted for `Unit.unit` / `PUnit.unit`. -/
def lowerUnitExpr : CoreToRuby.Expr := .lit .unit

/-- Core zero literal emitted for `Nat.zero`. -/
def lowerNatZeroExpr : CoreToRuby.Expr := .lit (.nat 0)

/-- Core successor operation emitted for `Nat.succ`. -/
def lowerNatSuccExpr (x : CoreToRuby.Expr) : CoreToRuby.Expr :=
  .prim .natAdd [x, .lit (.nat 1)]

/-- Core negative-successor operation emitted for `Int.negSucc`. -/
def lowerIntNegSuccExpr (x : CoreToRuby.Expr) : CoreToRuby.Expr :=
  .prim .intNeg [.prim .intAdd [.prim .intOfNat [x], .lit (.int 1)]]

/-- Core empty-list operation emitted for `List.nil`. -/
def lowerListNilExpr : CoreToRuby.Expr := .prim .listNil []

/-- Core cons operation emitted for `List.cons`. -/
def lowerListConsExpr (hd tl : CoreToRuby.Expr) : CoreToRuby.Expr :=
  .prim .listCons [hd, tl]

/-- Core absent-option operation emitted for `Option.none`. -/
def lowerOptNoneExpr : CoreToRuby.Expr := .prim .optNone []

/-- Core present-option operation emitted for `Option.some`. -/
def lowerOptSomeExpr (v : CoreToRuby.Expr) : CoreToRuby.Expr :=
  .prim .optSome [v]

/-- Core structure projection emitted for a lowered LCNF `.proj`. -/
def lowerProjExpr (idx : Nat) (recv : CoreToRuby.Expr) : CoreToRuby.Expr := .proj idx recv

/-- Core constructor application emitted for a lowered LCNF constructor value. -/
def lowerCtorExpr (typeName ctorName : String) (args : List CoreToRuby.Expr) : CoreToRuby.Expr :=
  .ctor typeName ctorName args

/-- Core named call emitted for a lowered LCNF function call. -/
def lowerCallExpr (fnName : String) (args : List CoreToRuby.Expr) : CoreToRuby.Expr :=
  .call fnName args

/-- Core boolean case expression with `Bool.true` / `Bool.false` arms and no default. -/
def lowerCasesBoolExpr (discr tExpr eExpr : CoreToRuby.Expr) : CoreToRuby.Expr :=
  .cases discr [⟨"Bool.true", [], tExpr⟩, ⟨"Bool.false", [], eExpr⟩] none

/-- Evaluating the exact Core constructor expression emitted by `lowerCtorExpr`.

This is a Core-expression theorem: the premise says the argument list evaluates to `vs` at `fuel`,
and the conclusion says the emitted constructor expression evaluates to the constructor value at
one extra unit of fuel. It does not by itself identify arbitrary LCNF lowering or Lean kernel
evaluation with `evalCore`. -/
theorem lowerCtorExpr_semantics (prog : CoreToRuby.Prog) (env : CoreToRuby.Env)
    (fuel : Nat) (typeName ctorName : String) (args : List CoreToRuby.Expr)
    (vs : List CoreToRuby.Val)
    (hargs : CoreToRuby.evalList prog fuel env args = .ok vs) :
    CoreToRuby.evalCore prog (fuel + 1) env (lowerCtorExpr typeName ctorName args) =
      .ok (.ctor typeName ctorName vs) := by
  change Semantics.eval CoreToRuby.coreSemantics prog (fuel + 1) env
    (lowerCtorExpr typeName ctorName args) = .ok (.ctor typeName ctorName vs)
  have hargs' : Semantics.evalList CoreToRuby.coreSemantics prog fuel env args = .ok vs := hargs
  simp only [lowerCtorExpr, Semantics.eval, hargs']
  rfl

#print axioms lowerCtorExpr_semantics

/-- Evaluating the exact Core call expression emitted by `lowerCallExpr`.

The premises explicitly supply successful evaluation of the argument list, lookup of the callee
declaration, parameter binding, and the callee body at `fuel`. The conclusion is the one-step Core
call rule at `fuel + 1`. This relates only the emitted Core expression to `evalCore`; it does not
prove termination of arbitrary recursive programs or identify LCNF evaluation with `evalCore`. -/
theorem lowerCallExpr_semantics (prog : CoreToRuby.Prog) (env : CoreToRuby.Env)
    (fuel : Nat) (fnName : String) (args : List CoreToRuby.Expr)
    (vs : List CoreToRuby.Val) (decl : CoreToRuby.Decl)
    (callEnv : CoreToRuby.Env) (result : CoreToRuby.Val)
    (hargs : CoreToRuby.evalList prog fuel env args = .ok vs)
    (hdecl : prog.findDecl? fnName = some decl)
    (hbind : CoreToRuby.bindMany (decl.params.map (·.name)) vs [] = .ok callEnv)
    (hbody : CoreToRuby.evalCore prog fuel callEnv decl.body = .ok result) :
    CoreToRuby.evalCore prog (fuel + 1) env (lowerCallExpr fnName args) = .ok result := by
  change Semantics.eval CoreToRuby.coreSemantics prog (fuel + 1) env
    (lowerCallExpr fnName args) = .ok result
  have hargs' : Semantics.evalList CoreToRuby.coreSemantics prog fuel env args = .ok vs := hargs
  have hbody' : Semantics.eval CoreToRuby.coreSemantics prog fuel callEnv decl.body = .ok result := hbody
  simp only [lowerCallExpr, Semantics.eval, hargs']
  rw [hdecl]
  simp only [bind, Except.bind, hbind, hbody']

#print axioms lowerCallExpr_semantics

/-- Evaluating the exact Core boolean case expression emitted by `lowerCasesBoolExpr`.

The discriminant must evaluate to `(.bool b)` at `fuel`, and the selected arm must evaluate to its
corresponding result at `fuel`; the conclusion is the `cases` rule at `fuel + 1`. This is a
Core-expression theorem only and assumes the selected arm's success explicitly. -/
theorem lowerCasesBoolExpr_semantics (prog : CoreToRuby.Prog) (env : CoreToRuby.Env)
    (fuel : Nat) (discr tExpr eExpr : CoreToRuby.Expr) (b : Bool)
    (resultT resultE : CoreToRuby.Val)
    (hdiscr : CoreToRuby.evalCore prog fuel env discr = .ok (.bool b))
    (ht : CoreToRuby.evalCore prog fuel env tExpr = .ok resultT)
    (he : CoreToRuby.evalCore prog fuel env eExpr = .ok resultE) :
    CoreToRuby.evalCore prog (fuel + 1) env (lowerCasesBoolExpr discr tExpr eExpr) =
      .ok (if b then resultT else resultE) := by
  change Semantics.eval CoreToRuby.coreSemantics prog (fuel + 1) env
    (lowerCasesBoolExpr discr tExpr eExpr) = .ok (if b then resultT else resultE)
  have hdiscr' : Semantics.eval CoreToRuby.coreSemantics prog fuel env discr = .ok (.bool b) := hdiscr
  have ht' : Semantics.eval CoreToRuby.coreSemantics prog fuel env tExpr = .ok resultT := ht
  have he' : Semantics.eval CoreToRuby.coreSemantics prog fuel env eExpr = .ok resultE := he
  cases b
  · simp only [lowerCasesBoolExpr, Semantics.eval, hdiscr', bind, Except.bind]
    simp [Semantics.evalCases, bind, Except.bind, CoreToRuby.bindMany,
      CoreToRuby.coreSemantics, CoreToRuby.Val.view, ValueView.ctorFields?]
    change Semantics.eval CoreToRuby.coreSemantics prog fuel env eExpr = .ok resultE
    exact he'
  · simp only [lowerCasesBoolExpr, Semantics.eval, hdiscr', bind, Except.bind]
    simp [Semantics.evalCases, bind, Except.bind, CoreToRuby.bindMany,
      CoreToRuby.coreSemantics, CoreToRuby.Val.view, ValueView.ctorFields?]
    change Semantics.eval CoreToRuby.coreSemantics prog fuel env tExpr = .ok resultT
    exact ht'

#print axioms lowerCasesBoolExpr_semantics

/-- Core option case expression with `Option.none` / `Option.some` arms and no default. -/
def lowerCasesOptionExpr (discr noneExpr : CoreToRuby.Expr) (someParam : String)
    (someExpr : CoreToRuby.Expr) : CoreToRuby.Expr :=
  .cases discr
    [⟨"Option.none", [], noneExpr⟩, ⟨"Option.some", [someParam], someExpr⟩] none

/-- Core list case expression with `List.nil` / `List.cons` arms and no default. -/
def lowerCasesListExpr (discr nilExpr : CoreToRuby.Expr) (hdParam tlParam : String)
    (consExpr : CoreToRuby.Expr) : CoreToRuby.Expr :=
  .cases discr
    [⟨"List.nil", [], nilExpr⟩, ⟨"List.cons", [hdParam, tlParam], consExpr⟩] none

/-- Evaluating the exact Core option case expression emitted by `lowerCasesOptionExpr`.

The discriminant must evaluate at `fuel` to `(.option none)` or `(.option (some v))`; the
matching arm must then evaluate to its result at `fuel`. The `some` arm binds `v` to
`someParam` in the environment. This is a Core-expression theorem only and assumes the selected
arm's success explicitly. -/
theorem lowerCasesOptionExpr_semantics (prog : CoreToRuby.Prog) (env : CoreToRuby.Env)
    (fuel : Nat) (discr noneExpr someExpr : CoreToRuby.Expr) (someParam : String)
    (noneResult someResult : CoreToRuby.Val)
    (hnone : CoreToRuby.evalCore prog fuel env discr = .ok (.option none) →
      CoreToRuby.evalCore prog fuel env noneExpr = .ok noneResult)
    (hsome : ∀ v,
      CoreToRuby.evalCore prog fuel env discr = .ok (.option (some v)) →
      CoreToRuby.evalCore prog fuel ((someParam, v) :: env) someExpr = .ok someResult) :
    (CoreToRuby.evalCore prog fuel env discr = .ok (.option none) →
      CoreToRuby.evalCore prog (fuel + 1) env
        (lowerCasesOptionExpr discr noneExpr someParam someExpr) = .ok noneResult) ∧
    (∀ v,
      CoreToRuby.evalCore prog fuel env discr = .ok (.option (some v)) →
      CoreToRuby.evalCore prog (fuel + 1) env
        (lowerCasesOptionExpr discr noneExpr someParam someExpr) = .ok someResult) := by
  constructor
  · intro hdiscr
    have hbody := hnone hdiscr
    change Semantics.eval CoreToRuby.coreSemantics prog (fuel + 1) env
      (lowerCasesOptionExpr discr noneExpr someParam someExpr) = .ok noneResult
    have hdiscr' : Semantics.eval CoreToRuby.coreSemantics prog fuel env discr =
        .ok (.option none) := hdiscr
    have hbody' : Semantics.eval CoreToRuby.coreSemantics prog fuel env noneExpr =
        .ok noneResult := hbody
    simp only [lowerCasesOptionExpr, Semantics.eval, hdiscr', bind, Except.bind]
    simp [Semantics.evalCases, bind, Except.bind, CoreToRuby.bindMany,
      CoreToRuby.coreSemantics, CoreToRuby.Val.view, ValueView.ctorFields?]
    exact hbody'
  · intro v hdiscr
    have hbody := hsome v hdiscr
    change Semantics.eval CoreToRuby.coreSemantics prog (fuel + 1) env
      (lowerCasesOptionExpr discr noneExpr someParam someExpr) = .ok someResult
    have hdiscr' : Semantics.eval CoreToRuby.coreSemantics prog fuel env discr =
        .ok (.option (some v)) := hdiscr
    have hbody' : Semantics.eval CoreToRuby.coreSemantics prog fuel
        ((someParam, v) :: env) someExpr = .ok someResult := hbody
    simp only [lowerCasesOptionExpr, Semantics.eval, hdiscr', bind, Except.bind]
    simp [Semantics.evalCases, bind, Except.bind, CoreToRuby.bindMany,
      CoreToRuby.coreSemantics, CoreToRuby.Val.view, ValueView.ctorFields?]
    exact hbody'

#print axioms lowerCasesOptionExpr_semantics

/-- Evaluating the exact Core list case expression emitted by `lowerCasesListExpr`.

The discriminant must evaluate at `fuel` to `(.list [])` or `(.list (hd :: tl))`; the matching
arm must then evaluate to its result at `fuel`. The `cons` arm binds `hdParam` and `tlParam` to
the head and the tail list in the environment. This is a Core-expression theorem only and
assumes the selected arm's success explicitly. -/
theorem lowerCasesListExpr_semantics (prog : CoreToRuby.Prog) (env : CoreToRuby.Env)
    (fuel : Nat) (discr nilExpr consExpr : CoreToRuby.Expr) (hdParam tlParam : String)
    (nilResult consResult : CoreToRuby.Val)
    (hnil : CoreToRuby.evalCore prog fuel env discr = .ok (.list []) →
      CoreToRuby.evalCore prog fuel env nilExpr = .ok nilResult)
    (hcons : ∀ hd tl,
      CoreToRuby.evalCore prog fuel env discr = .ok (.list (hd :: tl)) →
      CoreToRuby.evalCore prog fuel
        ((hdParam, hd) :: (tlParam, .list tl) :: env) consExpr = .ok consResult) :
    (CoreToRuby.evalCore prog fuel env discr = .ok (.list []) →
      CoreToRuby.evalCore prog (fuel + 1) env
        (lowerCasesListExpr discr nilExpr hdParam tlParam consExpr) = .ok nilResult) ∧
    (∀ hd tl,
      CoreToRuby.evalCore prog fuel env discr = .ok (.list (hd :: tl)) →
      CoreToRuby.evalCore prog (fuel + 1) env
        (lowerCasesListExpr discr nilExpr hdParam tlParam consExpr) = .ok consResult) := by
  constructor
  · intro hdiscr
    have hbody := hnil hdiscr
    change Semantics.eval CoreToRuby.coreSemantics prog (fuel + 1) env
      (lowerCasesListExpr discr nilExpr hdParam tlParam consExpr) = .ok nilResult
    have hdiscr' : Semantics.eval CoreToRuby.coreSemantics prog fuel env discr =
        .ok (.list []) := hdiscr
    have hbody' : Semantics.eval CoreToRuby.coreSemantics prog fuel env nilExpr =
        .ok nilResult := hbody
    simp only [lowerCasesListExpr, Semantics.eval, hdiscr', bind, Except.bind]
    simp [Semantics.evalCases, bind, Except.bind, CoreToRuby.bindMany,
      CoreToRuby.coreSemantics, CoreToRuby.Val.view, ValueView.ctorFields?]
    exact hbody'
  · intro hd tl hdiscr
    have hbody := hcons hd tl hdiscr
    change Semantics.eval CoreToRuby.coreSemantics prog (fuel + 1) env
      (lowerCasesListExpr discr nilExpr hdParam tlParam consExpr) = .ok consResult
    have hdiscr' : Semantics.eval CoreToRuby.coreSemantics prog fuel env discr =
        .ok (.list (hd :: tl)) := hdiscr
    have hbody' : Semantics.eval CoreToRuby.coreSemantics prog fuel
        ((hdParam, hd) :: (tlParam, .list tl) :: env) consExpr = .ok consResult := hbody
    simp only [lowerCasesListExpr, Semantics.eval, hdiscr', bind, Except.bind]
    simp [Semantics.evalCases, bind, Except.bind, CoreToRuby.bindMany,
      CoreToRuby.coreSemantics, CoreToRuby.Val.view, ValueView.ctorFields?]
    exact hbody'

#print axioms lowerCasesListExpr_semantics

private def lowerFVarRef (fvarId : FVarId) : LowerM CoreToRuby.Expr := do
  let lowerState : LowerState ← get
  if lowerState.erasedVars.contains fvarId then
    return .erased
  match lowerState.varNames[fvarId]? with
  | some v => return lowerVarExpr v
  | none => throwError s!"unbound LCNF variable `{fvarId.name}`"

private def collectFreeFVarsInCode
    (bound : Std.HashSet FVarId) (localFuns : Std.HashMap FVarId LoweredFun)
    (code : Code .pure) (maxDepth : Nat := 4096) : Std.HashSet FVarId :=
  match maxDepth with
  | 0 => {}
  | depth + 1 =>
    let addArg (boundVars : Std.HashSet FVarId) (acc : Std.HashSet FVarId) (a : Arg .pure) : Std.HashSet FVarId :=
      match a with
      | .fvar fvarId =>
        if boundVars.contains fvarId then acc
        else if localFuns.contains fvarId then acc
        else acc.insert fvarId
      | _ => acc
    let addArgs (boundVars : Std.HashSet FVarId) (acc : Std.HashSet FVarId) (args : Array (Arg .pure)) : Std.HashSet FVarId :=
      args.foldl (addArg boundVars) acc
    match code with
    | .return fvarId =>
      if bound.contains fvarId then {} else ({} : Std.HashSet FVarId).insert fvarId
    | .unreach _ => {}
    | .jmp fvarId args =>
      let acc := addArgs bound {} args
      match localFuns[fvarId]? with
      | some localFun =>
        localFun.capturedFVars.foldl (fun fvars capturedFVar => if bound.contains capturedFVar then fvars else fvars.insert capturedFVar) acc
      | none => if bound.contains fvarId then acc else acc.insert fvarId
    | .let decl continuation =>
      let boundAfterLet := bound.insert decl.fvarId
      let rhsFvs : Std.HashSet FVarId :=
        match decl.value with
        | .lit _ | .erased => {}
        | .proj _ _ fvarId => if bound.contains fvarId then {} else ({} : Std.HashSet FVarId).insert fvarId
        | .const _ _ args => addArgs bound {} args
        | .fvar fvarId args =>
          let fvars := addArgs bound {} args
          match localFuns[fvarId]? with
          | some localFun =>
            localFun.capturedFVars.foldl (fun acc capturedFVar => if bound.contains capturedFVar then acc else acc.insert capturedFVar) fvars
          | none => if bound.contains fvarId then fvars else fvars.insert fvarId
      let contFvs := collectFreeFVarsInCode boundAfterLet localFuns continuation depth
      rhsFvs.fold (fun acc x => acc.insert x) contFvs
    | .fun funDecl continuation | .jp funDecl continuation =>
      let bInner := funDecl.params.foldl (fun (fvars : Std.HashSet FVarId) (param : Param .pure) => fvars.insert param.fvarId) bound
      let innerFvs := collectFreeFVarsInCode bInner localFuns funDecl.value depth
      let bOuter := bound.insert funDecl.fvarId
      let outerFvs := collectFreeFVarsInCode bOuter localFuns continuation depth
      innerFvs.fold (fun (acc : Std.HashSet FVarId) x => acc.insert x) outerFvs
    | .cases casesNode =>
      let init := if bound.contains casesNode.discr then {} else ({} : Std.HashSet FVarId).insert casesNode.discr
      casesNode.alts.foldl (init := init) fun (acc : Std.HashSet FVarId) alt =>
        let fvs :=
          match alt with
          | .alt _ params altBody =>
            let boundWithAltParams := params.foldl (fun (fvars : Std.HashSet FVarId) (param : Param .pure) => fvars.insert param.fvarId) bound
            collectFreeFVarsInCode boundWithAltParams localFuns altBody depth
          | .default altBody => collectFreeFVarsInCode bound localFuns altBody depth
        fvs.fold (fun (fvars : Std.HashSet FVarId) x => fvars.insert x) acc

def lowerLit (literal : LitValue) : CoreToRuby.Lit :=
  match literal with
  | .nat n => .nat n
  | .str text => .string text
  | .uint8 v => .nat v.toNat
  | .uint16 v => .nat v.toNat
  | .uint32 v => .nat v.toNat
  | .uint64 v => .nat v.toNat
  | .usize v => .nat v.toNat

/-- The executable LCNF literal conversion preserves the value observed by the Core evaluator.

This proves only the literal leaf mapping. It does not establish that LCNF evaluation or the rest
of `lowerCode` refines Core evaluation. -/
theorem lowerLit_semantics (literal : LitValue) :
    CoreToRuby.evalLit (lowerLit literal) =
      match literal with
      | .nat n => .nat n
      | .str text => .string text
      | .uint8 value => .nat value.toNat
      | .uint16 value => .nat value.toNat
      | .uint32 value => .nat value.toNat
      | .uint64 value => .nat value.toNat
      | .usize value => .nat value.toNat := by
  cases literal <;> rfl

-- This theorem is intentionally available to the independent proof audit.
#print axioms lowerLit_semantics

/-- Core literal expression emitted by `lowerLetValue` for an LCNF literal. -/
def lowerLitExpr (literal : LitValue) : CoreToRuby.Expr :=
  .lit (lowerLit literal)

/-- Evaluating the exact expression emitted for an LCNF literal yields its mapped value. -/
theorem lowerLitExpr_semantics (prog : CoreToRuby.Prog) (env : CoreToRuby.Env)
    (fuel : Nat) (literal : LitValue) :
    CoreToRuby.evalCore prog (fuel + 1) env (lowerLitExpr literal) =
    .ok (CoreToRuby.evalLit (lowerLit literal)) := by
  simp [CoreToRuby.evalCore, CoreToRuby.coreSemantics, Semantics.eval, lowerLitExpr]

#print axioms lowerLitExpr_semantics

/-- Core expression emitted by the non-erased LCNF `.let` branch. -/
def lowerLetExpr (name : String) (rhs body : CoreToRuby.Expr) : CoreToRuby.Expr :=
  .letE name rhs body

/-- Core evaluator rule for the let expression emitted by the non-erased LCNF let branch.

The premises explicitly describe successful evaluation of the lowered RHS and continuation.
This is a Core expression theorem; it does not identify an arbitrary LCNF execution with those
premises. -/
theorem lowerLetExpr_semantics
    (prog : CoreToRuby.Prog) (fuel : Nat) (env : CoreToRuby.Env)
    (name : String) (rhs body : CoreToRuby.Expr) (rhsValue result : CoreToRuby.Val)
    (rhsEval : CoreToRuby.evalCore prog fuel env rhs = .ok rhsValue)
    (bodyEval : CoreToRuby.evalCore prog fuel ((name, rhsValue) :: env) body = .ok result) :
    CoreToRuby.evalCore prog (fuel + 1) env (lowerLetExpr name rhs body) = .ok result := by
  change CoreToRuby.coreSemantics.eval prog fuel env rhs = .ok rhsValue at rhsEval
  change CoreToRuby.coreSemantics.eval prog fuel ((name, rhsValue) :: env) body = .ok result at bodyEval
  change CoreToRuby.coreSemantics.eval prog (fuel + 1) env (.letE name rhs body) = .ok result
  simp only [Semantics.eval]
  simp only [rhsEval]
  exact bodyEval

#print axioms lowerLetExpr_semantics

/-- Core evaluation of `lowerVarExpr` is ordinary environment lookup.
This is a Core-expression theorem, not a full Lean-kernel-to-LCNF equivalence. -/
theorem lowerVarExpr_semantics (prog : CoreToRuby.Prog) (fuel : Nat)
    (env : CoreToRuby.Env) (name : String) :
    CoreToRuby.evalCore prog (fuel + 1) env (lowerVarExpr name) =
      CoreToRuby.lookupEnv env name := by
  change Semantics.eval CoreToRuby.coreSemantics prog (fuel + 1) env (lowerVarExpr name) =
    CoreToRuby.lookupEnv env name
  simp [lowerVarExpr, Semantics.eval]

#print axioms lowerVarExpr_semantics

/-- Core evaluation of `lowerBoolExpr`. -/
theorem lowerBoolExpr_semantics (prog : CoreToRuby.Prog) (fuel : Nat)
    (env : CoreToRuby.Env) (b : Bool) :
    CoreToRuby.evalCore prog (fuel + 1) env (lowerBoolExpr b) = .ok (.bool b) := by
  change Semantics.eval CoreToRuby.coreSemantics prog (fuel + 1) env (lowerBoolExpr b) =
    .ok (.bool b)
  simp only [lowerBoolExpr, Semantics.eval]
  rfl

#print axioms lowerBoolExpr_semantics

/-- Core evaluation of `lowerUnitExpr`. -/
theorem lowerUnitExpr_semantics (prog : CoreToRuby.Prog) (fuel : Nat)
    (env : CoreToRuby.Env) :
    CoreToRuby.evalCore prog (fuel + 1) env lowerUnitExpr = .ok .unit := by
  change Semantics.eval CoreToRuby.coreSemantics prog (fuel + 1) env lowerUnitExpr = .ok .unit
  simp only [lowerUnitExpr, Semantics.eval]
  rfl

#print axioms lowerUnitExpr_semantics

/-- Core evaluation of `lowerNatZeroExpr`. -/
theorem lowerNatZeroExpr_semantics (prog : CoreToRuby.Prog) (fuel : Nat)
    (env : CoreToRuby.Env) :
    CoreToRuby.evalCore prog (fuel + 1) env lowerNatZeroExpr = .ok (.nat 0) := by
  change Semantics.eval CoreToRuby.coreSemantics prog (fuel + 1) env lowerNatZeroExpr =
    .ok (.nat 0)
  simp only [lowerNatZeroExpr, Semantics.eval]
  rfl

#print axioms lowerNatZeroExpr_semantics

/-- Core evaluation of `lowerNatSuccExpr`: adding one to the evaluated Nat argument. -/
theorem lowerNatSuccExpr_semantics (prog : CoreToRuby.Prog) (env : CoreToRuby.Env)
    (fuel : Nat) (x : CoreToRuby.Expr) (n : Nat)
    (hx : CoreToRuby.evalCore prog (fuel + 1) env x = .ok (.nat n)) :
    CoreToRuby.evalCore prog (fuel + 2) env (lowerNatSuccExpr x) =
      .ok (.nat (n + 1)) := by
  change Semantics.eval CoreToRuby.coreSemantics prog (fuel + 2) env (lowerNatSuccExpr x) =
    .ok (.nat (n + 1))
  have hx' : Semantics.eval CoreToRuby.coreSemantics prog (fuel + 1) env x = .ok (.nat n) := hx
  simp only [lowerNatSuccExpr, Semantics.eval, Semantics.evalList]
  rw [hx']
  simp only [CoreToRuby.coreSemantics, CoreToRuby.evalPrim, CoreToRuby.evalLit]
  rfl

#print axioms lowerNatSuccExpr_semantics

/-- Core evaluation of `lowerIntNegSuccExpr`: negating the incremented integer conversion
of the evaluated Nat argument. -/
theorem lowerIntNegSuccExpr_semantics (prog : CoreToRuby.Prog) (env : CoreToRuby.Env)
    (fuel : Nat) (x : CoreToRuby.Expr) (n : Nat)
    (hx : CoreToRuby.evalCore prog (fuel + 1) env x = .ok (.nat n)) :
    CoreToRuby.evalCore prog (fuel + 4) env (lowerIntNegSuccExpr x) =
      .ok (.int (-(Int.ofNat n + 1))) := by
  change Semantics.eval CoreToRuby.coreSemantics prog (fuel + 4) env (lowerIntNegSuccExpr x) =
    .ok (.int (-(Int.ofNat n + 1)))
  have hx' : Semantics.eval CoreToRuby.coreSemantics prog (fuel + 1) env x = .ok (.nat n) := hx
  simp only [lowerIntNegSuccExpr, Semantics.eval, Semantics.evalList]
  rw [hx']
  simp only [CoreToRuby.coreSemantics, CoreToRuby.evalPrim, CoreToRuby.evalLit]
  rfl

#print axioms lowerIntNegSuccExpr_semantics

/-- Core evaluation of `lowerListNilExpr`. -/
theorem lowerListNilExpr_semantics (prog : CoreToRuby.Prog) (fuel : Nat)
    (env : CoreToRuby.Env) :
    CoreToRuby.evalCore prog (fuel + 1) env lowerListNilExpr = .ok (.list []) := by
  change Semantics.eval CoreToRuby.coreSemantics prog (fuel + 1) env lowerListNilExpr =
    .ok (.list [])
  simp only [lowerListNilExpr, Semantics.eval, Semantics.evalList, CoreToRuby.coreSemantics,
    CoreToRuby.evalPrim]
  rfl

#print axioms lowerListNilExpr_semantics

/-- Core evaluation of `lowerListConsExpr`: consing the evaluated head onto the evaluated tail. -/
theorem lowerListConsExpr_semantics (prog : CoreToRuby.Prog) (env : CoreToRuby.Env)
    (fuel : Nat) (hd tl : CoreToRuby.Expr) (v : CoreToRuby.Val) (ts : List CoreToRuby.Val)
    (hhd : CoreToRuby.evalCore prog (fuel + 1) env hd = .ok v)
    (htl : CoreToRuby.evalCore prog (fuel + 1) env tl = .ok (.list ts)) :
    CoreToRuby.evalCore prog (fuel + 2) env (lowerListConsExpr hd tl) =
      .ok (.list (v :: ts)) := by
  change Semantics.eval CoreToRuby.coreSemantics prog (fuel + 2) env (lowerListConsExpr hd tl) =
    .ok (.list (v :: ts))
  have hhd' : Semantics.eval CoreToRuby.coreSemantics prog (fuel + 1) env hd = .ok v := hhd
  have htl' : Semantics.eval CoreToRuby.coreSemantics prog (fuel + 1) env tl =
    .ok (.list ts) := htl
  simp only [lowerListConsExpr, Semantics.eval, Semantics.evalList]
  rw [hhd', htl']
  simp only [CoreToRuby.coreSemantics, CoreToRuby.evalPrim]
  rfl

#print axioms lowerListConsExpr_semantics

/-- Core evaluation of `lowerOptNoneExpr`. -/
theorem lowerOptNoneExpr_semantics (prog : CoreToRuby.Prog) (fuel : Nat)
    (env : CoreToRuby.Env) :
    CoreToRuby.evalCore prog (fuel + 1) env lowerOptNoneExpr = .ok (.option none) := by
  change Semantics.eval CoreToRuby.coreSemantics prog (fuel + 1) env lowerOptNoneExpr =
    .ok (.option none)
  simp only [lowerOptNoneExpr, Semantics.eval, Semantics.evalList, CoreToRuby.coreSemantics,
    CoreToRuby.evalPrim]
  rfl

#print axioms lowerOptNoneExpr_semantics

/-- Core evaluation of `lowerOptSomeExpr`: wrapping the evaluated value in `some`. -/
theorem lowerOptSomeExpr_semantics (prog : CoreToRuby.Prog) (env : CoreToRuby.Env)
    (fuel : Nat) (v : CoreToRuby.Expr) (x : CoreToRuby.Val)
    (hv : CoreToRuby.evalCore prog (fuel + 1) env v = .ok x) :
    CoreToRuby.evalCore prog (fuel + 2) env (lowerOptSomeExpr v) =
      .ok (.option (some x)) := by
  change Semantics.eval CoreToRuby.coreSemantics prog (fuel + 2) env (lowerOptSomeExpr v) =
    .ok (.option (some x))
  have hv' : Semantics.eval CoreToRuby.coreSemantics prog (fuel + 1) env v = .ok x := hv
  simp only [lowerOptSomeExpr, Semantics.eval, Semantics.evalList]
  rw [hv']
  simp only [CoreToRuby.coreSemantics, CoreToRuby.evalPrim]
  rfl

#print axioms lowerOptSomeExpr_semantics

/-- Core evaluation of `lowerProjExpr`: projecting the selected field from a constructor value. -/
theorem lowerProjExpr_semantics (prog : CoreToRuby.Prog) (env : CoreToRuby.Env)
    (fuel : Nat) (idx : Nat) (recv : CoreToRuby.Expr)
    (sv v : CoreToRuby.Val) (tn : String) (fs : List CoreToRuby.Val)
    (hrecv : CoreToRuby.evalCore prog fuel env recv = .ok sv)
    (hview : CoreToRuby.Val.view sv = .adt tn fs)
    (hget : fs[idx]? = some v) :
    CoreToRuby.evalCore prog (fuel + 1) env (lowerProjExpr idx recv) = .ok v := by
  change Semantics.eval CoreToRuby.coreSemantics prog (fuel + 1) env (lowerProjExpr idx recv) =
    .ok v
  have hrecv' : Semantics.eval CoreToRuby.coreSemantics prog fuel env recv = .ok sv := hrecv
  simp only [lowerProjExpr, Semantics.eval]
  rw [hrecv']
  simp only [bind, Except.bind, CoreToRuby.coreSemantics]
  rw [hview]
  simp [hget]

#print axioms lowerProjExpr_semantics

private def lowerGetObjTagNat (args : Array (Arg .pure)) : LowerM CoreToRuby.Expr := do
  -- Why: derived `BEq`/`Ord`/`DecidableEq` on enums and multi-constructor types compare
  -- constructor indices through `getObjTagNat`. Core has no tag primitive, so the tag is
  -- expressed as a `cases` returning each constructor's index.
  let env ← getEnv
  let lowerState : LowerState ← get
  let some discrArg := args[1]?
    | throwError "unexpected arity for getObjTagNat"
  let .fvar discrFv := discrArg
    | throwError "getObjTagNat requires an fvar argument"
  let discrExpr ← lowerFVarRef discrFv
  let inductiveFromFVar : LowerM Name :=
    match lowerState.fvarInducts[discrFv]? with
    | some nm => pure nm
    | none => throwError s!"cannot resolve inductive type for getObjTagNat on `{discrFv.name}`"
  let indName ←
    match (args[0]? : Option (Arg .pure)) with
    | some (.type te) =>
      match te.getAppFn with
      | .const nm _ => pure nm
      | _ => inductiveFromFVar
    | _ => inductiveFromFVar
  let some (.inductInfo indVal) := env.find? indName
    | throwError s!"expected inductive type `{indName}` for getObjTagNat"
  recordAdt indName
  let arms ← Meta.MetaM.run' do
    let mut out : Array (CaseArm CoreToRuby.Expr) := #[]
    for (ctorName, idx) in indVal.ctors.zipIdx do
      let nFields ← ctorRuntimeFieldCount env ctorName
      let binders := (List.range nFields).map fun fieldIdx => s!"_tag_f_{idx}_{fieldIdx}"
      out := out.push ⟨ctorName.toString, binders, .lit (.nat idx)⟩
    return out.toList
  return .cases discrExpr arms none

private def lowerLetValue (letValue : LetValue .pure) : LowerM CoreToRuby.Expr := do
  let env ← getEnv
  match letValue with
  | .lit l => return lowerLitExpr l
  | .erased => return .erased
  | .proj typeName idx structFv =>
    recordAdt typeName
    let recv ← lowerFVarRef structFv
    let mappedIdx ← Meta.MetaM.run' (remapStructProjIdx env typeName idx)
    return lowerProjExpr mappedIdx recv
  | .fvar fnFv args =>
    let lowerState : LowerState ← get
    match lowerState.localFuns[fnFv]? with
    | some localFun =>
      let argExprs ← lowerArgs args
      let capExprs := localFun.capturedVars.map (fun (nm, _) => .var nm)
      return lowerCallExpr localFun.helperName (capExprs ++ argExprs)
    | none =>
      if args.isEmpty then
        lowerFVarRef fnFv
      else
        throwError s!"unsupported dynamic function-variable call `{fnFv.name}`"
  | .const declName _ args =>
    if declName == `getObjTagNat then
      return ← lowerGetObjTagNat args
    let argExprs ← lowerArgs args
    if declName == ``Bool.true then return lowerBoolExpr true
    if declName == ``Bool.false then return lowerBoolExpr false
    -- Why: `Unit.unit` and `PUnit.unit` are both reachable in mono code depending on the universe level.
    if declName == ``Unit.unit || declName == ``PUnit.unit then return lowerUnitExpr
    if declName == ``Nat.zero then return lowerNatZeroExpr
    if declName == ``Nat.succ then
      match argExprs with
      | [x] => return lowerNatSuccExpr x
      | _ => throwError "unexpected arity for Nat.succ"
    if declName == ``Int.negSucc then
      match argExprs with
      | [x] => return lowerIntNegSuccExpr x
      | _ => throwError "unexpected arity for Int.negSucc"
    if declName == ``List.nil then return lowerListNilExpr
    if declName == ``List.cons then
      match argExprs with
      | [hd, tl] => return lowerListConsExpr hd tl
      | _ => throwError s!"unexpected arity {argExprs.length} for List.cons"
    if declName == ``Option.none then return lowerOptNoneExpr
    if declName == ``Option.some then
      match argExprs with
      | [v] => return lowerOptSomeExpr v
      | _ => throwError s!"unexpected arity {argExprs.length} for Option.some"
    if let some (op, expectedArity) := mapPrimOp? declName then
      if argExprs.length != expectedArity then
        throwError s!"unexpected arity {argExprs.length} (expected {expectedArity}) for primitive {declName}"
      return .prim op argExprs
    if let some (.ctorInfo ctorVal) := env.find? declName then
      recordAdt ctorVal.induct
      return lowerCtorExpr ctorVal.induct.toString declName.toString argExprs
    enqueueFn declName
    return lowerCallExpr declName.toString argExprs

/-- Next free helper name for a lifted join point / local function of `parent`.
Why: a user definition may already be called `<parent>__local_<n>`; reusing that name would
silently merge two different declarations. -/
private def nextLocalName (env : Environment) (parent : Name) (index : Nat)
    (fuel : Nat := 10000) : Except String (Nat × String) :=
  match fuel with
  | 0 => .error s!"failed to allocate fresh local helper name for `{parent}` after exhausting search budget"
  | rem + 1 =>
    let suffix := s!"__local_{index}"
    let candidate := match parent with
      | .str namespacePrefix stem => Name.str namespacePrefix (stem ++ suffix)
      | _ => Name.str parent suffix
    if (env.find? candidate).isSome then nextLocalName env parent (index + 1) rem
    else .ok (index, candidate.toString)

def lowerCode (parentFn : Name) (code : Code .pure) (maxDepth : Nat := 4096) :
    LowerM CoreToRuby.Expr := do
  match maxDepth with
  | 0 => throwError s!"LCNF lowering depth limit exceeded while lowering `{parentFn}`"
  | depth + 1 =>
    match code with
    | .return fvarId => lowerFVarRef fvarId
    | .unreach _ => return .unreach
    | .let decl continuation =>
      if voidOrErased decl.type then
        markErased decl.fvarId
        lowerCode parentFn continuation depth
      else
        recordFVarInduct decl.fvarId decl.type
        let rhs ← lowerLetValue decl.value
        let vname ← allocVar decl.fvarId decl.binderName decl.type
        let body ← lowerCode parentFn continuation depth
        return lowerLetExpr vname rhs body
    | .jp funDecl continuation | .fun funDecl continuation =>
      -- Why: Core has no closures or join points. Each one becomes a top-level helper that takes
      -- the variables it captures as leading parameters, and every call site passes them explicitly.
      let lowerState : LowerState ← get
      let env ← getEnv
      let boundInit := funDecl.params.foldl (fun fvars param => fvars.insert param.fvarId) {}
      let freeSet := collectFreeFVarsInCode boundInit lowerState.localFuns funDecl.value
      let mut capVars : Array (String × Ty) := #[]
      let mut capFVars : Array FVarId := #[]
      for (fvarId, nm) in lowerState.varOrder do
        if freeSet.contains fvarId && !lowerState.erasedVars.contains fvarId then
          let some capturedType := lowerState.varTypes[fvarId]?
            | throwError s!"captured variable `{nm}` has no recorded type"
          capVars := capVars.push (nm, ← lowerTyOrThrow env capturedType)
          capFVars := capFVars.push fvarId
      let (idx, helperName) ←
        match nextLocalName env parentFn (lowerState.localCounter + 1) with
        | .ok res => pure res
        | .error msg => throwError msg
      modify fun (state : LowerState) =>
        { state with
          localCounter := idx
          localFuns := state.localFuns.insert funDecl.fvarId
            { helperName, capturedVars := capVars.toList, capturedFVars := capFVars.toList } }
      let mut funParams : Array CoreToRuby.Param := capVars.map (fun (nm, ty) => ⟨nm, ty⟩)
      for param in funDecl.params do
        if voidOrErased param.type then
          markErased param.fvarId
        else
          recordFVarInduct param.fvarId param.type
          let pName ← allocVar param.fvarId param.binderName param.type
          funParams := funParams.push ⟨pName, ← lowerTyOrThrow env param.type⟩
      let funBody ← lowerCode parentFn funDecl.value depth
      let rTy ← lowerTyOrThrow env (peelArrowN funDecl.type funDecl.params.size)
      let helperDecl : CoreToRuby.Decl :=
        { name := helperName
          params := funParams.toList
          retTy := rTy
          body := funBody }
      modify fun (state : LowerState) => { state with extraDecls := state.extraDecls.push helperDecl }
      lowerCode parentFn continuation depth
    | .jmp fnFv args =>
      let lowerState : LowerState ← get
      match lowerState.localFuns[fnFv]? with
      | some localFun =>
        let argExprs ← lowerArgs args
        let capExprs := localFun.capturedVars.map (fun (nm, _) => .var nm)
        return .call localFun.helperName (capExprs ++ argExprs)
      | none => throwError s!"unknown join point `{fnFv.name}`"
    | .cases casesNode =>
      recordAdt casesNode.typeName
      let discr ← lowerFVarRef casesNode.discr
      let mut arms : Array (CaseArm CoreToRuby.Expr) := #[]
      let mut defaultArm? : Option CoreToRuby.Expr := none
      for alt in casesNode.alts do
        match alt with
        | .alt ctorName params altBody =>
          let env ← getEnv
          let runtimeFieldCount ← Meta.MetaM.run' (ctorRuntimeFieldCount env ctorName)
          let runtimeBinderCount := (runtimeCaseParams params).size
          if let .error message := checkCaseBinderArity ctorName runtimeBinderCount runtimeFieldCount then
            throwError message
          let mut binders : Array String := #[]
          for param in params do
            if voidOrErased param.type then
              markErased param.fvarId
            else
              recordFVarInduct param.fvarId param.type
          for param in runtimeCaseParams params do
            binders := binders.push (← allocVar param.fvarId param.binderName param.type)
          let armBody ← lowerCode parentFn altBody depth
          arms := arms.push ⟨ctorName.toString, binders.toList, armBody⟩
        | .default altBody =>
          defaultArm? := some (← lowerCode parentFn altBody depth)
      return .cases discr arms.toList defaultArm?

/-- Rejects everything the lowering queue can reach that is not an ordinary computable definition. -/
private def checkLowerable (env : Environment) (fnName : Name) : CoreM Unit := do
  match env.find? fnName with
  | some (.defnInfo definitionVal) =>
    if definitionVal.safety == .unsafe then
      throwError s!"unsafe declaration `{fnName}` cannot be lowered to verified pure Ruby"
    -- Why: whole-module collection skips these, but `--decl` and callees reach them here, and
    -- lowering would transpile the Lean body that the compiler never runs.
    if (Lean.Compiler.getImplementedBy? env fnName).isSome then
      throwError s!"`{fnName}` has @[implemented_by]: its runtime behaviour is not its Lean definition and cannot be lowered"
  | some (.opaqueInfo _) => throwError s!"opaque / partial declaration `{fnName}` cannot be lowered to verified pure Ruby"
  | some (.axiomInfo _) => throwError s!"axiom `{fnName}` cannot be lowered to runtime Ruby"
  | some (.thmInfo _) => throwError s!"theorem `{fnName}` is referenced from runtime code, but proofs are erased"
  | some (.inductInfo _) | some (.ctorInfo _) | some (.recInfo _) | some (.quotInfo _) =>
    throwError s!"`{fnName}` is a type former, constructor or primitive recursor and cannot be called as a function"
  | none =>
    -- Why: auxiliary declarations that LCNF generates (`_lam_N`, `_spec_N`, `_redArg`) exist only in
    -- the LCNF extension, not as kernel constants; `lowerOneDecl` fails if no LCNF body exists either.
    pure ()

def lowerOneDecl (declName : Name) : LowerM CoreToRuby.Decl := do
  try
    checkLowerable (← getEnv) declName
    let monoOpt ← CompilerM.run (phase := .mono) (getDecl? declName)
    let monoDecl ←
      match monoOpt with
      | some ⟨.pure, d⟩ => pure d
      | some ⟨.impure, _⟩ => throwError s!"impure LCNF declaration `{declName}` is unsupported"
      | none =>
        CompilerM.run (phase := .base) do
          let baseD ← toDecl declName
          baseD.toMono
    let code ←
      match monoDecl.value with
      | .code lcnfCode => pure lcnfCode
      | .extern _ => throwError s!"extern declaration `{declName}` cannot be lowered to pure Ruby"
    modify fun (state : LowerState) =>
      { state with
        varNames := {}
        varOrder := #[]
        varTypes := {}
        erasedVars := {}
        usedNames := {}
        fvarInducts := {}
        localFuns := {}
        localCounter := 0 }
    let env ← getEnv
    let mut params : Array CoreToRuby.Param := #[]
    for param in monoDecl.params do
      if voidOrErased param.type then
        markErased param.fvarId
      else
        recordFVarInduct param.fvarId param.type
        let pName ← allocVar param.fvarId param.binderName param.type
        params := params.push ⟨pName, ← lowerTyOrThrow env param.type⟩
    let rTy ← lowerTyOrThrow env (peelArrowN monoDecl.type monoDecl.params.size)
    let body ← lowerCode declName code
    return {
      name := declName.toString
      params := params.toList
      retTy := rTy
      body := body
    }
  catch e =>
    let lowerState : LowerState ← get
    let chain := requestChain lowerState.queuedFns lowerState.currentFnIdx
    let chainNote :=
      if chain.length > 1 then
        m!"\n  call chain: {String.intercalate " -> " (chain.map (·.toString))}"
      else m!""
    throwError m!"while lowering `{declName}`: {e.toMessageData}{chainNote}"

end LeanRuby.Frontend
