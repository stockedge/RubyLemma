import LeanRuby.Emit.Naming

/-! # Expression printing

Prints a Core-derived `RExpr` as Ruby source: `PrintCtx` (Lean variable name -> Ruby local name,
ADT constant tables), `case ... in` patterns for constructor matches, and `printExpr` for every
`RPrim`/`dataNew`/`send`. Tail-position printing lives in `LeanRuby.Emit.Tail`; the Ruby runtime
functions the output calls are listed in `LeanRuby.Emit.Runtime`. -/

namespace LeanRuby.Emit

open LeanRuby.CoreToRuby

structure PrintCtx where
  adts : List AdtInfo
  adtConsts : Std.HashMap String String
  ctorConsts : Std.HashMap String String
  adtGuards : Std.HashMap String String
  methodNames : Std.HashMap String String
  locals : Std.HashMap String String := {}
  usedLocals : Std.HashSet String := {}
  /-- Core names of accumulator parameters the current loop owns exclusively (see
  `ownedAccumulatorParams`); consing onto them may mutate in place. -/
  ownedAccs : Std.HashSet String := {}

def bindLocal (ctx : PrintCtx) (coreVar : String) : (String × PrintCtx) :=
  let final := freshName ctx.usedLocals (sanitizeLocal coreVar)
  let ctx' :=
    { ctx with
      locals := ctx.locals.insert coreVar final
      usedLocals := ctx.usedLocals.insert final }
  (final, ctx')

/-- `printProgram?` rejects programs with unbound variables before printing, so a miss here is a
printer bug; report it instead of guessing a Ruby name that might capture another variable. -/
private def lookupLocal (ctx : PrintCtx) (coreVar : String) : String :=
  match ctx.locals[coreVar]? with
  | some rubyName => rubyName
  | none => panic! s!"lean_ruby printer: unbound variable `{coreVar}`"

private def findCtorAdt? (adts : List AdtInfo) (ctorName : String) : Option AdtInfo :=
  adts.find? (fun a => a.ctors.any (·.name == ctorName))

def isBoolCase (arms : List (CaseArm RExpr)) : Bool :=
  arms.length == 2 &&
  arms.any (·.ctorName == "Bool.true") &&
  arms.any (·.ctorName == "Bool.false")

def isBlockExpr : RExpr → Bool
  | .localAssign .. => true
  | .caseIn .. => true
  | .raiseUnreach => true
  | _ => false

private partial def exprMentionsVar (v : String) : RExpr → Bool
  | .litInt _ | .litBool _ | .litStr _ | .litNil | .raiseUnreach => false
  | .var x => x == v
  | .prim _ args | .dataNew _ _ args | .send _ args => args.any (exprMentionsVar v)
  | .dataField _ recv => exprMentionsVar v recv
  | .localAssign x rhs body =>
    exprMentionsVar v rhs || (x != v && exprMentionsVar v body)
  | .caseIn discr arms default? =>
    exprMentionsVar v discr ||
    arms.any (fun a => !a.binders.contains v && exprMentionsVar v a.body) ||
    (default?.map (exprMentionsVar v) |>.getD false)

private def bindAllLocals (c : PrintCtx) (body : RExpr) : List String → (List String × PrintCtx)
  | [] => ([], c)
  | b :: bs =>
    if !exprMentionsVar b body then
      let (rest, c'') := bindAllLocals c body bs
      ("_" :: rest, c'')
    else
      let (rb, c') := bindLocal c b
      let (rest, c'') := bindAllLocals c' body bs
      (rb :: rest, c'')

private def lookupCtorRubyConst (ctx : PrintCtx) (typeFull ctorFull : String) : String :=
  if typeFull == "Prod" then "LeanRuntime::Prod"
  else ctx.ctorConsts.getD ctorFull s!"{toConstPart (shortLeanName typeFull)}::{toConstPart (shortLeanName ctorFull)}"

def printPattern (ctx : PrintCtx) (ctorName : String) (binders : List String) (armBody : RExpr) :
    (String × PrintCtx) :=
  let (rbBinders, ctx') := bindAllLocals ctx armBody binders
  if ctorName == "Bool.true" then ("true", ctx')
  else if ctorName == "Bool.false" then ("false", ctx')
  else if ctorName == "List.nil" then ("[]", ctx')
  else if ctorName == "List.cons" then
    match rbBinders with
    | [h, t] => (s!"[{h}, *{t}]", ctx')
    | _ => ("[*]", ctx')
  else if ctorName == "Option.none" then ("LeanRuntime::Option::None", ctx')
  else if ctorName == "Option.some" then
    match rbBinders with
    | [v] => (s!"LeanRuntime::Option::Some(value: {v})", ctx')
    | _ => ("LeanRuntime::Option::Some", ctx')
  else if ctorName == "Unit.unit" || ctorName == "PUnit.unit" then ("nil", ctx')
  else if ctorName == "Prod.mk" then
    (s!"LeanRuntime::Prod[{String.intercalate ", " rbBinders}]", ctx')
  else
    let patConst :=
      if let some adt := findCtorAdt? ctx.adts ctorName then
        if adt.isStruct then
          ctx.adtConsts.getD adt.name (toConstPart (shortLeanName adt.name))
        else
          lookupCtorRubyConst ctx adt.name ctorName
      else
        toConstPart (shortLeanName ctorName)
    if rbBinders.isEmpty then
      (patConst, ctx')
    else
      (s!"{patConst}[{String.intercalate ", " rbBinders}]", ctx')

private def wrapBlockIfNeeded (needParens : Bool) (s : String) : String :=
  if needParens then s!"begin\n{indentLines 1 s}\nend" else s

/-- Block-shaped expressions span several lines and must not appear bare inside an argument list
or array literal; `printed` is the already printed form of `e`. -/
def wrapBlockArg (e : RExpr) (printed : String) : String :=
  if isBlockExpr e then s!"begin\n{indentLines 1 printed}\nend" else printed

partial def printExpr (ctx : PrintCtx) (e : RExpr) (needParens : Bool := false) : String :=
  let wrap (s : String) : String := if needParens then s!"({s})" else s
  let printCallArg (a : RExpr) : String := wrapBlockArg a (printExpr ctx a false)
  match e with
  | .litInt i =>
    if i < 0 && needParens then s!"({i})" else toString i
  | .litBool b => if b then "true" else "false"
  | .litStr s => escapeRubyStr s
  | .litNil => "nil"
  | .raiseUnreach => wrapBlockIfNeeded needParens "raise RuntimeError, \"unreachable Lean branch\""
  | .var x => lookupLocal ctx x
  | .prim op args =>
    let operand (idx : Nat) (par : Bool := true) :=
      match args[idx]? with
      | some a =>
        let s := printExpr ctx a par
        if isBlockExpr a && !par then s!"begin\n{indentLines 1 s}\nend" else s
      | none => "nil"
    match op with
    | .intLit i => if i < 0 && needParens then s!"({i})" else toString i
    | .boolLit b => if b then "true" else "false"
    | .strLit s => escapeRubyStr s
    | .nilLit => "nil"
    | .add => wrap s!"{operand 0} + {operand 1}"
    | .sub => wrap s!"{operand 0} - {operand 1}"
    | .mul => wrap s!"{operand 0} * {operand 1}"
    | .neg => wrap s!"-{operand 0}"
    | .maxZeroSub => s!"[{operand 0} - {operand 1}, 0].max"
    | .natDiv => s!"LeanRuntime.nat_div({operand 0 false}, {operand 1 false})"
    | .natMod => s!"LeanRuntime.nat_mod({operand 0 false}, {operand 1 false})"
    | .natPow => s!"LeanRuntime.nat_pow({operand 0 false}, {operand 1 false})"
    | .natShr => wrap s!"{operand 0} >> {operand 1}"
    | .natShl => s!"LeanRuntime.nat_shl({operand 0 false}, {operand 1 false})"
    | .intEdiv => s!"LeanRuntime.int_ediv({operand 0 false}, {operand 1 false})"
    | .intEmod => s!"LeanRuntime.int_emod({operand 0 false}, {operand 1 false})"
    | .intAbs => s!"{operand 0}.abs"
    | .maxZero => s!"[{operand 0 false}, 0].max"
    | .le => wrap s!"{operand 0} <= {operand 1}"
    | .lt => wrap s!"{operand 0} < {operand 1}"
    | .eq => wrap s!"{operand 0} == {operand 1}"
    | .boolNot => wrap s!"!{operand 0}"
    | .boolAnd => wrap s!"{operand 0} && {operand 1}"
    | .boolOr => wrap s!"{operand 0} || {operand 1}"
    | .strAppend => wrap s!"{operand 0} + {operand 1}"
    | .strLen => s!"{operand 0}.length"
    | .strByteSize => s!"{operand 0}.bytesize"
    | .strStartsWith => s!"{operand 0}.start_with?({operand 1 false})"
    | .strEndsWith => s!"{operand 0}.end_with?({operand 1 false})"
    | .strContains => s!"{operand 0}.include?({operand 1 false})"
    | .strDeleteSuffix => s!"{operand 0}.delete_suffix({operand 1 false})"
    | .strBlank => s!"LeanRuntime.string_blank?({operand 0 false})"
    | .intToStr => s!"{operand 0}.to_s"
    | .boolToStr => s!"{operand 0}.to_s"
    | .arrayEmpty => "[]"
    | .arrayCons =>
      match args with
      | [_, .var tailVar] =>
        -- `tailVar` is a loop-owned accumulator (see `ownedAccumulatorParams`): `unshift` is
        -- amortised O(1) while `[head, *tail]` copies the whole tail on every iteration.
        if ctx.ownedAccs.contains tailVar then
          s!"{operand 1 false}.unshift({operand 0 false})"
        else
          s!"[{operand 0 false}, *{operand 1 false}]"
      | _ => s!"[{operand 0 false}, *{operand 1 false}]"
    | .arrayReverse => s!"{operand 0}.reverse"
    | .arrayConcat => wrap s!"{operand 0} + {operand 1}"
    | .arrayLen => s!"{operand 0}.length"
    | .optNone => "LeanRuntime::Option::None.new"
    | .optSome => s!"LeanRuntime::Option::Some.new(value: {operand 0 false})"
    | .identity => operand 0 needParens
  | .dataNew tn cn args =>
    let argStrs := args.map printCallArg
    let cName :=
      if tn == "Prod" then "LeanRuntime::Prod"
      else if let some adt := ctx.adts.find? (·.name == tn) then
        if adt.isStruct then ctx.adtConsts.getD tn (toConstPart (shortLeanName tn))
        else lookupCtorRubyConst ctx tn cn
      else lookupCtorRubyConst ctx tn cn
    if argStrs.isEmpty then
      s!"{cName}.new"
    else
      s!"{cName}.new({String.intercalate ", " argStrs})"
  | .dataField idx recv =>
    let rStr := printExpr ctx recv true
    s!"LeanRuntime::DATA_DECONSTRUCT.bind_call({rStr})[{idx}]"
  | .localAssign name rhs body =>
    -- `let x := rhs; x` is just `rhs`.
    if body == .var name then
      printExpr ctx rhs needParens
    else
      let rhsStr := printExpr ctx rhs false
      let (rbName, ctx') := bindLocal ctx name
      let bodyStr := printExpr ctx' body false
      let full :=
        if isBlockExpr rhs then
          s!"{rbName} = begin\n{indentLines 1 rhsStr}\nend\n{bodyStr}"
        else
          s!"{rbName} = {rhsStr}\n{bodyStr}"
      wrapBlockIfNeeded needParens full
  | .caseIn discr arms default? =>
    let dStr :=
      let raw := printExpr ctx discr false
      if isBlockExpr discr then s!"begin\n{indentLines 1 raw}\nend" else raw
    let out :=
      match (isBoolCase arms && default?.isNone),
            arms.find? (·.ctorName == "Bool.true"),
            arms.find? (·.ctorName == "Bool.false") with
      | true, some tArm, some fArm =>
        let tStr := indentLines 1 (printExpr ctx tArm.body false)
        let fStr := indentLines 1 (printExpr ctx fArm.body false)
        s!"if {dStr}\n{tStr}\nelse\n{fStr}\nend"
      | _, _, _ =>
        if arms.isEmpty then
          match default? with
          | some d =>
            -- The model evaluates the discriminant first, so an error in it must not be dropped.
            match discr with
            | .var _ | .litInt _ | .litBool _ | .litStr _ | .litNil => printExpr ctx d false
            | _ => s!"begin\n  _ = {dStr}\n{indentLines 1 (printExpr ctx d false)}\nend"
          | none => "raise RuntimeError, \"empty Ruby case..in\""
        else
          let armBlocks := arms.map fun arm =>
            let (pattern, ctxArm) := printPattern ctx arm.ctorName arm.binders arm.body
            let bStr := indentLines 1 (printExpr ctxArm arm.body false)
            s!"in {pattern}\n{bStr}"
          let defBlock :=
            match default? with
            | some d => [s!"else\n{indentLines 1 (printExpr ctx d false)}"]
            | none => []
          s!"case {dStr}\n{String.intercalate "\n" (armBlocks ++ defBlock)}\nend"
    wrapBlockIfNeeded needParens out
  | .send fn args =>
    let rbFn := ctx.methodNames.getD fn (methodRubyName fn)
    let argStrs := args.map printCallArg
    s!"_impl_{rbFn}({String.intercalate ", " argStrs})"

end LeanRuby.Emit
