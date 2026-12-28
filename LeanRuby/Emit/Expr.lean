import LeanRuby.Emit.Naming

/-! # Expression printing

Prints a Core-derived `RExpr` as Ruby source: `PrintCtx` (Lean variable name -> Ruby local name,
ADT constant tables), `case ... in` patterns for constructor matches, and total `printExpr` for
every `RPrim`/`dataNew`/`send`. Tail-position printing lives in `LeanRuby.Emit.Tail`; the Ruby
runtime functions the output calls are listed in `LeanRuby.Emit.Runtime`. -/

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
def lookupLocal (ctx : PrintCtx) (coreVar : String) : String :=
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

mutual
def exprMentionsVar (v : String) (e : RExpr) : Bool :=
  match e with
  | .litInt _ | .litBool _ | .litStr _ | .litNil | .raiseUnreach => false
  | .var x => x == v
  | .prim _ args | .dataNew _ _ args | .send _ args => exprMentionsVarList v args
  | .dataField _ recv => exprMentionsVar v recv
  | .localAssign x rhs body =>
    exprMentionsVar v rhs || (x != v && exprMentionsVar v body)
  | .caseIn discr arms default? =>
    exprMentionsVar v discr ||
    exprMentionsVarArms v arms ||
    match default? with
    | some d => exprMentionsVar v d
    | none => false
termination_by sizeOf e

def exprMentionsVarList (v : String) (args : List RExpr) : Bool :=
  match args with
  | [] => false
  | a :: rest => exprMentionsVar v a || exprMentionsVarList v rest
termination_by sizeOf args

def exprMentionsVarArms (v : String) (arms : List (CaseArm RExpr)) : Bool :=
  match arms with
  | [] => false
  | { binders, body, .. } :: rest =>
    (!binders.contains v && exprMentionsVar v body) || exprMentionsVarArms v rest
termination_by sizeOf arms
end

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

def wrapBlockIfNeeded (needParens : Bool) (s : String) : String :=
  if needParens then s!"begin\n{indentLines 1 s}\nend" else s

/-- Block-shaped expressions span several lines and must not appear bare inside an argument list
or array literal; `printed` is the already printed form of `e`. -/
def wrapBlockArg (e : RExpr) (printed : String) : String :=
  if isBlockExpr e then s!"begin\n{indentLines 1 printed}\nend" else printed

def isVarNamed (name : String) : RExpr → Bool
  | .var v => v == name
  | _ => false

mutual
def printExpr (ctx : PrintCtx) (e : RExpr) (needParens : Bool := false) : String :=
  let wrap (s : String) : String := if needParens then s!"({s})" else s
  match e with
  | .litInt i =>
    if i < 0 && needParens then s!"({i})" else toString i
  | .litBool b => if b then "true" else "false"
  | .litStr s => escapeRubyStr s
  | .litNil => "nil"
  | .raiseUnreach => wrapBlockIfNeeded needParens "raise RuntimeError, \"unreachable Lean branch\""
  | .var x => lookupLocal ctx x
  | .prim op args =>
    match op with
    | .intLit i => if i < 0 && needParens then s!"({i})" else toString i
    | .boolLit b => if b then "true" else "false"
    | .strLit s => escapeRubyStr s
    | .nilLit => "nil"
    | .add => wrap s!"{printOperand ctx args 0 true} + {printOperand ctx args 1 true}"
    | .sub => wrap s!"{printOperand ctx args 0 true} - {printOperand ctx args 1 true}"
    | .mul => wrap s!"{printOperand ctx args 0 true} * {printOperand ctx args 1 true}"
    | .neg => wrap s!"-{printOperand ctx args 0 true}"
    | .maxZeroSub => s!"[{printOperand ctx args 0 true} - {printOperand ctx args 1 true}, 0].max"
    | .natDiv => s!"LeanRuntime.nat_div({printOperand ctx args 0 false}, {printOperand ctx args 1 false})"
    | .natMod => s!"LeanRuntime.nat_mod({printOperand ctx args 0 false}, {printOperand ctx args 1 false})"
    | .natPow => s!"LeanRuntime.nat_pow({printOperand ctx args 0 false}, {printOperand ctx args 1 false})"
    | .natShr => wrap s!"{printOperand ctx args 0 true} >> {printOperand ctx args 1 true}"
    | .natShl => s!"LeanRuntime.nat_shl({printOperand ctx args 0 false}, {printOperand ctx args 1 false})"
    | .intEdiv => s!"LeanRuntime.int_ediv({printOperand ctx args 0 false}, {printOperand ctx args 1 false})"
    | .intEmod => s!"LeanRuntime.int_emod({printOperand ctx args 0 false}, {printOperand ctx args 1 false})"
    | .intAbs => s!"{printOperand ctx args 0 true}.abs"
    | .maxZero => s!"[{printOperand ctx args 0 false}, 0].max"
    | .le => wrap s!"{printOperand ctx args 0 true} <= {printOperand ctx args 1 true}"
    | .lt => wrap s!"{printOperand ctx args 0 true} < {printOperand ctx args 1 true}"
    | .eq => wrap s!"{printOperand ctx args 0 true} == {printOperand ctx args 1 true}"
    | .boolNot => wrap s!"!{printOperand ctx args 0 true}"
    | .boolAnd => wrap s!"{printOperand ctx args 0 true} && {printOperand ctx args 1 true}"
    | .boolOr => wrap s!"{printOperand ctx args 0 true} || {printOperand ctx args 1 true}"
    | .strAppend => wrap s!"{printOperand ctx args 0 true} + {printOperand ctx args 1 true}"
    | .strLen => s!"{printOperand ctx args 0 true}.length"
    | .strByteSize => s!"{printOperand ctx args 0 true}.bytesize"
    | .strStartsWith => s!"{printOperand ctx args 0 true}.start_with?({printOperand ctx args 1 false})"
    | .strEndsWith => s!"{printOperand ctx args 0 true}.end_with?({printOperand ctx args 1 false})"
    | .strContains => s!"{printOperand ctx args 0 true}.include?({printOperand ctx args 1 false})"
    | .strDeleteSuffix => s!"{printOperand ctx args 0 true}.delete_suffix({printOperand ctx args 1 false})"
    | .strBlank => s!"LeanRuntime.string_blank?({printOperand ctx args 0 false})"
    | .intToStr => s!"{printOperand ctx args 0 true}.to_s"
    | .boolToStr => s!"{printOperand ctx args 0 true}.to_s"
    | .arrayEmpty => "[]"
    | .arrayCons =>
      match _hargs : args with
      | [h, .var tailVar] =>
        let tailStr := lookupLocal ctx tailVar
        if ctx.ownedAccs.contains tailVar then
          s!"{tailStr}.unshift({wrapBlockArg h (printExpr ctx h false)})"
        else
          s!"[{wrapBlockArg h (printExpr ctx h false)}, *{tailStr}]"
      | other => s!"[{printOperand ctx other 0 false}, *{printOperand ctx other 1 false}]"
    | .arrayReverse => s!"{printOperand ctx args 0 true}.reverse"
    | .arrayConcat => wrap s!"{printOperand ctx args 0 true} + {printOperand ctx args 1 true}"
    | .arrayLen => s!"{printOperand ctx args 0 true}.length"
    | .optNone => "LeanRuntime::Option::None.new"
    | .optSome => s!"LeanRuntime::Option::Some.new(value: {printOperand ctx args 0 false})"
    | .identity => printOperand ctx args 0 needParens
  | .dataNew tn cn args =>
    let argStrs := printCallArgs ctx args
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
    if isVarNamed name body then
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
      match default? with
      | none =>
        match printBoolCaseBodies ctx arms with
        | some (tBody, fBody) =>
          let tStr := indentLines 1 tBody
          let fStr := indentLines 1 fBody
          s!"if {dStr}\n{tStr}\nelse\n{fStr}\nend"
        | none =>
          if arms.isEmpty then
            "raise RuntimeError, \"empty Ruby case..in\""
          else
            let armBlocks := printCaseArmBlocks ctx arms
            s!"case {dStr}\n{String.intercalate "\n" armBlocks}\nend"
      | some d =>
        if arms.isEmpty then
          match discr with
          | .var _ | .litInt _ | .litBool _ | .litStr _ | .litNil => printExpr ctx d false
          | _ => s!"begin\n  _ = {dStr}\n{indentLines 1 (printExpr ctx d false)}\nend"
        else
          let armBlocks := printCaseArmBlocks ctx arms
          let defBlock := [s!"else\n{indentLines 1 (printExpr ctx d false)}"]
          s!"case {dStr}\n{String.intercalate "\n" (armBlocks ++ defBlock)}\nend"
    wrapBlockIfNeeded needParens out
  | .send fn args =>
    let rbFn := ctx.methodNames.getD fn (methodRubyName fn)
    let argStrs := printCallArgs ctx args
    s!"_impl_{rbFn}({String.intercalate ", " argStrs})"
termination_by sizeOf e

def printOperand (ctx : PrintCtx) (args : List RExpr) (idx : Nat) (par : Bool) : String :=
  match args, idx with
  | [], _ => "nil"
  | a :: _, 0 =>
    let s := printExpr ctx a par
    if isBlockExpr a && !par then s!"begin\n{indentLines 1 s}\nend" else s
  | _ :: rest, n + 1 => printOperand ctx rest n par
termination_by sizeOf args

def printCallArgs (ctx : PrintCtx) (args : List RExpr) : List String :=
  match args with
  | [] => []
  | a :: rest => wrapBlockArg a (printExpr ctx a false) :: printCallArgs ctx rest
termination_by sizeOf args

def printCaseArmBlocks (ctx : PrintCtx) (arms : List (CaseArm RExpr)) : List String :=
  match arms with
  | [] => []
  | { ctorName, binders, body } :: rest =>
    let (pattern, ctxArm) := printPattern ctx ctorName binders body
    let bStr := indentLines 1 (printExpr ctxArm body false)
    s!"in {pattern}\n{bStr}" :: printCaseArmBlocks ctx rest
termination_by sizeOf arms

def printBoolCaseBodies (ctx : PrintCtx) (arms : List (CaseArm RExpr)) : Option (String × String) :=
  match arms with
  | [{ ctorName := c1, body := b1, .. }, { ctorName := c2, body := b2, .. }] =>
    if c1 == "Bool.true" && c2 == "Bool.false" then
      some (printExpr ctx b1 false, printExpr ctx b2 false)
    else if c1 == "Bool.false" && c2 == "Bool.true" then
      some (printExpr ctx b2 false, printExpr ctx b1 false)
    else none
  | _ => none
termination_by sizeOf arms
end

end LeanRuby.Emit
