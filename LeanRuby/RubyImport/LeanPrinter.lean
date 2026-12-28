import LeanRuby.CoreToRuby.Core

/-!
# Core IR to Lean source

Prints a `Core.Prog` as plain Lean `def`s over `Int`, `Bool` and `String`. It prints only the
primitives `import-ruby` can produce (`Lift.lean`) and reports an error for any other Core
construct instead of guessing. Everything is annotated and parenthesised for readability and
unambiguous elaboration: `let` carries its type because an unannotated `let y := 5` would be a
`Nat`, not an `Int`.
-/

namespace LeanRuby.RubyImport

open LeanRuby.CoreToRuby

/-- Names the printer itself writes unqualified (`decide`, `Int.ofNat`, ...). A Ruby local or
method with one of these names would shadow them in the generated code. -/
private def namesUsedByPrinter : List String := ["decide", "Int", "String", "Bool", "Nat"]

/-- A Ruby method or variable name as a Lean identifier. `can_request?` becomes `can_request`;
other trailing punctuation (`!`, `=`) means mutation or assignment and is rejected. -/
def leanIdent (isReservedWord : String → Bool) (rubyName : String) : Except String String := do
  let stem : String := if rubyName.endsWith "?" then (rubyName.dropEnd 1).toString else rubyName
  let isIdentifierChar (c : Char) : Bool := c.toNat < 128 && (c.isAlphanum || c == '_')
  let startsLikeIdentifier : Bool := !stem.isEmpty && (stem.front.isAlpha || stem.front == '_')
  unless startsLikeIdentifier && stem.all isIdentifierChar do
    throw s!"`{rubyName}` cannot be written as a Lean identifier (supported: ASCII letters, digits and `_`, optionally ending in `?`)"
  if namesUsedByPrinter.contains stem then
    throw s!"`{rubyName}` would shadow `{stem}`, which the generated Lean uses; rename it in the Ruby source"
  pure (if isReservedWord stem then s!"«{stem}»" else stem)

/-- `foo?` is Lean `foo`, unless the record also has a field `foo` (an oracle such as
`on_hold` next to the predicate `on_hold?`): then the predicate keeps its
`?`, because a definition and a field of one structure cannot share a name. -/
private def ownerMemberIdent (isReservedWord : String → Bool) (adts : List AdtInfo) (ownerName last : String) :
    Except String String := do
  let plain ← leanIdent isReservedWord last
  let stem := if last.endsWith "?" then (last.dropEnd 1).toString else last
  let collides := last.endsWith "?" &&
    adts.any fun adt => adt.name == ownerName && adt.isStruct &&
      adt.ctors.any fun c => c.fields.any fun f => f.name == stem
  pure (if collides then s!"«{stem}?»" else plain)

/-- `A::B` is the Lean name `A.B`. -/
private def leanTypeName (name : String) : String := name.replace "::" "."

/-- `qualify` maps a Core type name to the Lean name it is written with. -/
def leanTy (qualify : String → String) : Ty → Except String String
  | .int => pure "Int"
  | .bool => pure "Bool"
  | .string => pure "String"
  | .unit => pure "Unit"
  | .adt name => pure (qualify name)
  | .option inner => do
    let text ← leanTy qualify inner
    let arg := match inner with | .option _ | .list _ | .prod .. => s!"({text})" | _ => text
    pure s!"Option {arg}"
  | .list element => do
    let text ← leanTy qualify element
    let arg := match element with | .option _ | .list _ | .prod .. => s!"({text})" | _ => text
    pure s!"List {arg}"
  | .prod fst snd => do
    let fstText ← leanTy qualify fst
    let fstArg := match fst with | .option _ | .list _ | .prod .. => s!"({fstText})" | _ => fstText
    let sndText ← leanTy qualify snd
    let sndArg := match snd with | .option _ | .list _ | .prod .. => s!"({sndText})" | _ => sndText
    pure s!"Prod {fstArg} {sndArg}"
  | ty => throw s!"the Lean printer has no spelling for type {repr ty}"

structure PrintContext where
  isReservedWord : String → Bool
  /-- Every Core name is `moduleName.rubyName`; the definitions sit in `namespace moduleName`. -/
  moduleName : String
  /-- Enums and records live in `namespace moduleName`, so two imported files cannot clash over a
  name like `Loan`; the class the file defines is the one type that stays at the top level. -/
  qualify : String → String
  adts : List AdtInfo
  decls : List Decl
  /-- Types of the variables in scope, for `let` annotations. -/
  locals : List (String × Ty)

/-- The type of a Core expression built by `import-ruby`; `none` for anything else, including a bare
`none` (its element type comes from context, which `let` annotations cannot use). -/
private def typeOfFuel (fuel : Nat) (ctx : PrintContext) (e : Expr) : Option Ty :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match e with
    | .lit (.int _) => some .int
    | .lit (.bool _) => some .bool
    | .lit (.string _) => some .string
    | .var x => ctx.locals.lookup x
    | .prim .optNone [] => none
    | .prim .optSome [value] => (typeOfFuel fuel' ctx value).map .option
    | .prim .listCons [head, tail] => (typeOfFuel fuel' ctx tail) <|> ((typeOfFuel fuel' ctx head).map .list)
    | .prim .listAppend [first, _] => typeOfFuel fuel' ctx first
    | .prim op args =>
      match op with
      | .intAdd | .intSub | .intMul | .intNeg | .intEdiv | .intEmod | .intOfNat => some .int
      | .intNatAbs | .strLen | .strByteSize | .listLen => some .nat
      | .intLe | .intLt | .intEq | .strEq | .strStartsWith | .strEndsWith | .strContains
      | .boolNot | .boolAnd | .boolOr | .boolEq => some .bool
      | .strAppend | .strDeleteSuffix | .intToStr | .boolToStr => some .string
      | .strBlank => some .bool
      | .listReverse => match args with | [xs] => typeOfFuel fuel' ctx xs | _ => none
      | _ => none
      |>.filter (fun _ => !args.isEmpty)
    | .ctor "Prod" "Prod.mk" [fst, snd] => do
      let fstTy ← typeOfFuel fuel' ctx fst
      let sndTy ← typeOfFuel fuel' ctx snd
      pure (.prod fstTy sndTy)
    | .ctor typeName _ _ => some (.adt typeName)
    | .proj index record =>
      match typeOfFuel fuel' ctx record with
      | some (.prod fst snd) => if index == 0 then some fst else if index == 1 then some snd else none
      | some (.adt name) =>
        (ctx.adts.find? (·.name == name)).bind fun adt =>
          adt.ctors.head?.bind fun ctor => (ctor.fields[index]?).map (·.ty)
      | _ => none
    | .letE x rhs body =>
      (typeOfFuel fuel' ctx rhs).bind fun rhsTy => typeOfFuel fuel' { ctx with locals := (x, rhsTy) :: ctx.locals } body
    | .cases discr arms default? =>
      let discrTy := typeOfFuel fuel' ctx discr
      let armType (arm : CaseArm Expr) : Option Ty :=
        let locals : List (String × Ty) := match discrTy, arm.ctorName, arm.binders with
          | some (.option inner), "Option.some", [binder] => (binder, inner) :: ctx.locals
          | some (.list element), "List.cons", [head, tail] => (head, element) :: (tail, .list element) :: ctx.locals
          | _, _, _ => ctx.locals
        typeOfFuel fuel' { ctx with locals } arm.body
      (arms.findSome? armType) <|> (default?.bind (typeOfFuel fuel' ctx))
    | .call fn _ => (ctx.decls.find? (·.name == fn)).map (·.retTy)
    | _ => none

private def typeOf (ctx : PrintContext) (e : Expr) : Option Ty :=
  typeOfFuel 4096 ctx e

/-- Does `e` read the variable `name`? Used to print `some _` for an unused binder, since Lean's
unused-variable linter warns and CI builds with `--wfail`. -/
private def mentionsFuel (fuel : Nat) (name : String) (e : Expr) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    match e with
    | .var x => x == name
    | .lit _ | .unreach => false
    | .prim _ args | .ctor _ _ args | .call _ args => args.any (mentionsFuel fuel' name)
    | .proj _ e => mentionsFuel fuel' name e
    | .letE x rhs body => mentionsFuel fuel' name rhs || (x != name && mentionsFuel fuel' name body)
    | .cases discr arms default? =>
      mentionsFuel fuel' name discr || arms.any (fun arm => !arm.binders.contains name && mentionsFuel fuel' name arm.body) ||
        (default?.map (mentionsFuel fuel' name)).getD false

private def mentions (name : String) (e : Expr) : Bool :=
  mentionsFuel 4096 name e

/-- The comparison the elaborator builds for `v == other`: `other` if `e` is that, else `none`. -/
private def equalityWith? (v : String) : Expr → Option Expr
  | .prim .strEq [.var x, other] | .prim .intEq [.var x, other] | .prim .boolEq [.var x, other] =>
    if x == v && !mentions v other then some other else none
  | .cases (.var x) [⟨constructorName, [], .lit (.bool true)⟩] (some (.lit (.bool false))) =>
    if x == v && !constructorName.startsWith "Option." && !constructorName.startsWith "Bool." then
      some (.ctor (".".intercalate ((constructorName.splitOn ".").dropLast)) constructorName [])
    else none
  | _ => none

/-- Every arm of a match on `a` has the shape "this constructor, and `b` is the same constructor":
`a = b` on an enum. Returns `b`. -/
private def sameConstructorComparison? : List (CaseArm Expr) → Option Expr
  | [] => none
  | arms@(first :: _) =>
    match first.body with
    | .cases other [⟨_, [], .lit (.bool true)⟩] (some (.lit (.bool false))) =>
      if arms.all (fun arm => arm.binders.isEmpty && match arm.body with
          | .cases o [⟨c, [], .lit (.bool true)⟩] (some (.lit (.bool false))) => o == other && c == arm.ctorName
          | _ => false) then some other else none
    | _ => none

private def isAtom : Expr → Bool
  | .lit (.int n) => n ≥ 0
  | .lit (.bool _) | .lit (.string _) | .var _ => true
  | .call _ [] => true
  | .ctor _ _ [] => true
  | .prim .optNone [] => true
  | .prim .listNil [] => true
  | .proj _ (.var _) => true
  | _ => false

private def indentation (levels : Nat) : String := "".pushn ' ' (2 * levels)

/-- `Role.admin` as written in Lean: the type qualified like any other, the constructor quoted if
it is a keyword. -/
private def printConstructor (ctx : PrintContext) (qualified : String) : Except String String := do
  match qualified.splitOn "." |>.reverse with
  | last :: rest@(_ :: _) =>
    pure s!"{ctx.qualify (".".intercalate rest.reverse)}.{← leanIdent ctx.isReservedWord last}"
  | _ => throw s!"internal error: constructor name `{qualified}` has no type prefix"

mutual
  def printAtomFuel (fuel : Nat) (ctx : PrintContext) (level : Nat) (e : Expr) : Except String String := do
    match fuel with
    | 0 => throw "Lean printer depth limit exceeded"
    | fuel' + 1 =>
      let text ← printExprFuel fuel' ctx level e
      pure (if isAtom e then text else s!"({text})")

  /-- A Bool expression in the position of an `if` condition, where Lean accepts a decidable `Prop`
  (`a ≤ b` instead of `decide (a ≤ b)`). -/
  def printConditionFuel (fuel : Nat) (ctx : PrintContext) (level : Nat) (e : Expr) : Except String String := do
    match fuel with
    | 0 => throw "Lean printer depth limit exceeded"
    | fuel' + 1 =>
      match e with
      | .prim .intLe [a, b] => pure s!"{← printAtomFuel fuel' ctx level a} ≤ {← printAtomFuel fuel' ctx level b}"
      | .prim .intLt [a, b] => pure s!"{← printAtomFuel fuel' ctx level a} < {← printAtomFuel fuel' ctx level b}"
      | .prim .intEq [a, b] => pure s!"{← printAtomFuel fuel' ctx level a} = {← printAtomFuel fuel' ctx level b}"
      | .prim .strEq [a, b] => pure s!"{← printAtomFuel fuel' ctx level a} = {← printAtomFuel fuel' ctx level b}"
      | .cases .. | .letE .. => printAtomFuel fuel' ctx level e
      | _ => printExprFuel fuel' ctx level e

  def printPrimFuel (fuel : Nat) (ctx : PrintContext) (level : Nat) (op : PrimOp) (args : List Expr) :
      Except String String := do
    match fuel with
    | 0 => throw "Lean printer depth limit exceeded"
    | fuel' + 1 =>
      let atoms ← args.mapM (printAtomFuel fuel' ctx level)
      let infixOp (symbol : String) : Except String String :=
        match atoms with
        | [a, b] => pure s!"{a} {symbol} {b}"
        | _ => throw s!"internal error: {repr op} expects two operands"
      let prefixed (function : String) : Except String String :=
        match atoms with
        | [a] => pure s!"{function} {a}"
        | _ => throw s!"internal error: {repr op} expects one operand"
      let binaryFn (function : String) : Except String String :=
        match atoms with
        | [a, b] => pure s!"{function} {a} {b}"
        | _ => throw s!"internal error: {repr op} expects two operands"
      match op with
      | .intAdd => infixOp "+"
      | .intSub => infixOp "-"
      | .intMul => infixOp "*"
      | .intEdiv => infixOp "/"
      | .intEmod => infixOp "%"
      | .strAppend => infixOp "++"
      | .boolAnd => infixOp "&&"
      | .boolOr => infixOp "||"
      | .boolEq => infixOp "=="
      | .intNeg => match atoms with
        | [a] => pure s!"-{a}"
        | _ => throw "internal error: intNeg expects one operand"
      | .boolNot => match args, atoms with
        | [.cases discr [⟨"Option.none", [], .lit (.bool true)⟩] (some (.lit (.bool false)))], _ =>
          pure s!"{← printAtomFuel fuel' ctx level discr}.isSome"
        | _, [a] => pure s!"!{a}"
        | _, _ => throw "internal error: boolNot expects one operand"
      | .intOfNat => prefixed "Int.ofNat"
      | .intNatAbs => prefixed "Int.natAbs"
      | .strLen => prefixed "String.length"
      | .strByteSize => prefixed "String.utf8ByteSize"
      | .strStartsWith => binaryFn "String.startsWith"
      | .strEndsWith => binaryFn "String.endsWith"
      | .strContains => binaryFn "String.contains"
      | .strDeleteSuffix =>
        match atoms with
        | [value, suffix] => pure s!"(if String.endsWith {value} {suffix} then (String.dropEnd {value} {suffix}.length).toString else {value})"
        | _ => throw "internal error: strDeleteSuffix expects two operands"
      | .strBlank =>
        match atoms with
        | [value] => pure s!"{value}.toList.all (fun c => let n := c.toNat; (decide (9 ≤ n) && decide (n ≤ 13)) || n == 32 || n == 133 || n == 160 || n == 5760 || (decide (8192 ≤ n) && decide (n ≤ 8202)) || n == 8232 || n == 8233 || n == 8239 || n == 8287 || n == 12288)"
        | _ => throw "internal error: strBlank expects one operand"
      | .intToStr => prefixed "Int.repr"
      | .boolToStr => prefixed "(fun b => if b then \"true\" else \"false\")"
      | .optSome => prefixed "some"
      | .listNil => pure "[]"
      | .listCons => infixOp "::"
      | .listAppend => infixOp "++"
      | .listReverse => prefixed "List.reverse"
      | .listLen => prefixed "List.length"
      | .optNone => pure "none"
      | .intLe | .intLt | .intEq | .strEq =>
        pure s!"decide ({← printConditionFuel fuel' ctx level (.prim op args)})"
      | _ => throw s!"the Lean printer does not support the primitive {repr op}"

  /-- `match` on an enum or an Option. -/
  def printMatchFuel (fuel : Nat) (ctx : PrintContext) (level : Nat) (discr : Expr)
      (arms : List (CaseArm Expr)) (default? : Option Expr) : Except String String := do
    match fuel with
    | 0 => throw "Lean printer depth limit exceeded"
    | fuel' + 1 =>
      let discrTy := typeOf ctx discr
      let scrutinee ← printExprFuel fuel' ctx level discr
      let body (arm : Expr) (locals : List (String × Ty)) : Except String String := do
        let text ← printExprFuel fuel' { ctx with locals } (level + 2) arm
        pure (if text.contains '\n' then s!"\n{indentation (level + 2)}{text}" else s!" {text}")
      let armLines ← arms.mapM fun arm => do
        match arm.ctorName, arm.binders with
        | "Option.none", [] => pure s!"{indentation level}| none =>{← body arm.body ctx.locals}"
        | "List.nil", [] => pure s!"{indentation level}| [] =>{← body arm.body ctx.locals}"
        | "List.cons", [head, tail] =>
          let elementTy : List (String × Ty) := match discrTy with
            | some (.list element) => [(head, element), (tail, .list element)]
            | _ => []
          let shownHead ← if mentions head arm.body then leanIdent ctx.isReservedWord head else pure "_"
          let shownTail ← if mentions tail arm.body then leanIdent ctx.isReservedWord tail else pure "_"
          pure s!"{indentation level}| {shownHead} :: {shownTail} =>{← body arm.body (elementTy ++ ctx.locals)}"
        | "Option.some", [binder] =>
          let binderTy : List (String × Ty) := match discrTy with
            | some (.option inner) => [(binder, inner)]
            | _ => []
          let shown ← if mentions binder arm.body then leanIdent ctx.isReservedWord binder else pure "_"
          pure s!"{indentation level}| some {shown} =>{← body arm.body (binderTy ++ ctx.locals)}"
        | constructorName, [] =>
          pure s!"{indentation level}| {← printConstructor ctx constructorName} =>{← body arm.body ctx.locals}"
        | constructorName, _ => throw s!"the Lean printer cannot match `{constructorName}` with binders"
      let defaultLine ← match default? with
        | some fallback => pure [s!"{indentation level}| _ =>{← body fallback ctx.locals}"]
        | none => pure []
      pure s!"match {scrutinee} with\n{"\n".intercalate (armLines ++ defaultLine)}"

  def printExprFuel (fuel : Nat) (ctx : PrintContext) (level : Nat) (e : Expr) : Except String String := do
    match fuel with
    | 0 => throw "Lean printer depth limit exceeded"
    | fuel' + 1 =>
      match e with
      | .lit (.int n) => pure (if n ≥ 0 then toString n else s!"({n})")
      | .lit (.bool b) => pure (toString b)
      | .lit (.string s) => pure s.quote
      | .lit _ => throw "the Lean printer supports only Int, Bool and String literals"
      | .var x => leanIdent ctx.isReservedWord x
      | .prim op args => printPrimFuel fuel' ctx level op args
      | .ctor _ constructorName [] => printConstructor ctx constructorName
      | .ctor typeName constructorName args =>
        if typeName == "Prod" && constructorName == "Prod.mk" then
          let [fst, snd] := args | throw "Prod.mk must have exactly two fields"
          pure s!"Prod.mk {← printAtomFuel fuel' ctx level fst} {← printAtomFuel fuel' ctx level snd}"
        else
        -- A record built from its fields (`Policy.new(a, b)`): `Type.mk a b`.
          let some adt := ctx.adts.find? (·.name == typeName)
            | throw s!"unknown record `{typeName}`"
          unless adt.isStruct && constructorName == s!"{typeName}.mk" do
            throw "the Lean printer supports constructor arguments only for records"
          let printed ← args.mapM (printAtomFuel fuel' ctx level)
          pure (" ".intercalate (s!"{ctx.qualify typeName}.mk" :: printed))
      | .proj index record =>
        if let some (.prod _ _) := typeOf ctx record then
          unless index < 2 do throw s!"Prod has no projection {index}"
          pure s!"{← printAtomFuel fuel' ctx level record}.{if index == 0 then "fst" else "snd"}"
        else
        let some (.adt recordName) := typeOf ctx record
          | throw "the Lean printer cannot tell which record a field read is on"
        let some adt := ctx.adts.find? (·.name == recordName)
          | throw s!"unknown record `{recordName}`"
        let some field := adt.ctors.head?.bind fun c => c.fields[index]?
          | throw s!"`{recordName}` has no field number {index}"
        pure s!"{← printAtomFuel fuel' ctx level record}.{← leanIdent ctx.isReservedWord field.name}"
      | .call fn args =>
        let components := fn.splitOn "."
        let some last := components.getLast? | throw "internal error: empty function name"
        let qualified := ".".intercalate ((components.dropLast.map leanTypeName) ++
          [← ownerMemberIdent ctx.isReservedWord ctx.adts (".".intercalate components.dropLast) last])
        let printed ← args.mapM (printAtomFuel fuel' ctx level)
        pure (" ".intercalate (qualified :: printed))
      | .letE x rhs body =>
        let some rhsTy := typeOf ctx rhs
          | throw s!"cannot infer the type of `{x}`"
        let rhsText ← printExprFuel fuel' ctx (level + 1) rhs
        let bodyText ← printExprFuel fuel' { ctx with locals := (x, rhsTy) :: ctx.locals } level body
        let header := s!"let {← leanIdent ctx.isReservedWord x} : {← leanTy ctx.qualify rhsTy} :="
        let binding :=
          if rhsText.contains '\n' then s!"{header}\n{indentation (level + 1)}{rhsText}"
          else s!"{header} {rhsText}"
        pure s!"{binding}\n{indentation level}{bodyText}"
      -- Comparisons and connectives read better than the `if`/`match` they are built from.
      | .cases discr [⟨"Bool.true", [], .lit (.bool true)⟩, ⟨"Bool.false", [], .lit (.bool false)⟩] none =>
        printExprFuel fuel' ctx level discr
      | .cases discr [⟨"Option.some", [v], inner⟩] (some (.lit (.bool false))) =>
        match equalityWith? v inner with
        | some other => pure s!"decide ({← printAtomFuel fuel' ctx level discr} = some {← printAtomFuel fuel' ctx level other})"
        | none =>
          match inner with
          | .lit (.bool true) => pure s!"{← printAtomFuel fuel' ctx level discr}.isSome"
          | _ => printMatchFuel fuel' ctx level discr [⟨"Option.some", [v], inner⟩] (some (.lit (.bool false)))
      | .cases discr [⟨constructorName, [], .lit (.bool true)⟩] (some (.lit (.bool false))) =>
        if constructorName == "Option.none" then
          pure s!"{← printAtomFuel fuel' ctx level discr}.isNone"
        else if constructorName == "List.nil" then
          pure s!"{← printAtomFuel fuel' ctx level discr}.isEmpty"
        else if constructorName.startsWith "Option." || constructorName.startsWith "List." || constructorName.startsWith "Bool." then
          printMatchFuel fuel' ctx level discr [⟨constructorName, [], .lit (.bool true)⟩] (some (.lit (.bool false)))
        else
          pure s!"decide ({← printAtomFuel fuel' ctx level discr} = {← printConstructor ctx constructorName})"
      -- `a && b`, `a || b` and `x.isNone`:
      | .cases discr [⟨"Bool.true", [], thenExpr⟩, ⟨"Bool.false", [], .lit (.bool false)⟩] none =>
        pure s!"{← printAtomFuel fuel' ctx level discr} && {← printAtomFuel fuel' ctx level thenExpr}"
      | .cases discr [⟨"Bool.true", [], .lit (.bool true)⟩, ⟨"Bool.false", [], elseExpr⟩] none =>
        pure s!"{← printAtomFuel fuel' ctx level discr} || {← printAtomFuel fuel' ctx level elseExpr}"
      | .cases discr arms none =>
        if let some other := sameConstructorComparison? arms then
          return s!"decide ({← printAtomFuel fuel' ctx level discr} = {← printAtomFuel fuel' ctx level other})"
        match arms with
        | [⟨"Bool.true", [], thenExpr⟩, ⟨"Bool.false", [], elseExpr⟩] =>
          let condition ← printConditionFuel fuel' ctx level discr
          let thenText ← printExprFuel fuel' ctx (level + 1) thenExpr
          let thenPart := s!"if {condition} then\n{indentation (level + 1)}{thenText}\n{indentation level}else"
          -- `else if` keeps a chain of guards flat instead of nesting one level per guard.
          match elseExpr with
          | .cases _ [⟨"Bool.true", [], _⟩, ⟨"Bool.false", [], _⟩] none =>
            pure s!"{thenPart} {← printExprFuel fuel' ctx level elseExpr}"
          | _ => pure s!"{thenPart}\n{indentation (level + 1)}{← printExprFuel fuel' ctx (level + 1) elseExpr}"
        | _ => printMatchFuel fuel' ctx level discr arms none
      | .cases discr arms (some fallback) => printMatchFuel fuel' ctx level discr arms (some fallback)
      | _ => throw "the Lean printer does not support this Core construct"
end

private def printExpr (ctx : PrintContext) (level : Nat) (e : Expr) : Except String String :=
  printExprFuel 4096 ctx level e

/-- The definition name without its `moduleName.` prefix, which the `namespace` supplies. -/
private def shortName (moduleName fullName : String) : String :=
  fullName.dropPrefix? s!"{moduleName}." |>.map (·.toString) |>.getD fullName

private def printDecl (ctx : PrintContext) (decl : Decl) : Except String String := do
  -- A program can have several containers; a definition sits in the namespace of its own.
  let ownerName := ".".intercalate ((decl.name.splitOn ".").dropLast)
  let ctx := { ctx with locals := decl.params.map fun p => (p.name, p.ty), moduleName := ownerName }
  -- Adjacent parameters of one type share a binder: `(total used : Int)`.
  let groups : List (Ty × List String) := decl.params.foldl (init := []) fun groups p =>
    match groups.getLast? with
    | some (ty, names) => if ty == p.ty then groups.dropLast ++ [(ty, names ++ [p.name])] else groups ++ [(p.ty, [p.name])]
    | none => [(p.ty, [p.name])]
  -- A parameter the body never reads is written `_name`, which keeps Lean's unused-variable linter
  -- quiet (CI builds with `--wfail`); `self` of an inherited default such as `show? = false` is the
  -- common case.
  let binders ← groups.mapM fun (ty, names) => do
    let shown ← names.mapM fun name => do
      let ident ← leanIdent ctx.isReservedWord name
      pure (if mentions name decl.body then ident else s!"_{ident}")
    pure s!"({" ".intercalate shown} : {← leanTy ctx.qualify ty})"
  let memberName ← ownerMemberIdent ctx.isReservedWord ctx.adts ownerName (shortName ctx.moduleName decl.name)
  let signature := " ".intercalate ([s!"def {memberName}"] ++ binders)
  let body ← printExpr ctx 1 decl.body
  pure s!"{signature} : {← leanTy ctx.qualify decl.retTy} :=\n{indentation 1}{body}"

private def printAdt (isReservedWord : String → Bool) (qualify : String → String) (adt : AdtInfo) :
    Except String String := do
  let name := leanTypeName adt.name
  if adt.isStruct then
    let fields := (adt.ctors.head?.map (·.fields)).getD []
    let lines ← fields.mapM fun f => do
      pure s!"  {← leanIdent isReservedWord f.name} : {← leanTy qualify f.ty}"
    pure (if lines.isEmpty then s!"structure {name} where\n  deriving Repr"
          else s!"structure {name} where\n{"\n".intercalate lines}\n  deriving Repr")
  else
    let lines ← adt.ctors.mapM fun c => do
      let shortCtor := (c.name.splitOn ".").getLast!
      pure s!"  | {← leanIdent isReservedWord shortCtor}"
    pure s!"inductive {name} where\n{"\n".intercalate lines}\n  deriving DecidableEq, Repr"

/-- The whole generated file. `sourceName` and `signatureName` appear in the header comment only.
`programName`: the namespace of the shared enums and records; `containers`: every module or class
of the program, whose definitions each get a namespace; a class's own record stays at the top level. -/
def printLeanModule (isReservedWord : String → Bool) (programName sourceName signatureName : String)
    (containers : List (String × Bool)) (prog : Prog) : Except String String := do
  let programNamespace := leanTypeName programName
  let qualify (name : String) : String :=
    if containers.any (fun (c, isClass) => isClass && c == name) then leanTypeName name
    else s!"{programNamespace}.{leanTypeName name}"
  let ctx : PrintContext :=
    { isReservedWord, moduleName := programNamespace, qualify, adts := prog.adts, decls := prog.decls, locals := [] }
  -- Consecutive types that live in the program namespace share one `namespace` block; a class's own
  -- record goes between blocks, at the top level.
  let mut typeBlocks : List String := []
  let mut pending : List String := []
  let flush (pending : List String) : List String :=
    if pending.isEmpty then [] else [s!"namespace {programNamespace}\n\n{"\n\n".intercalate pending}\n\nend {programNamespace}"]
  for adt in prog.adts do
    let text ← printAdt isReservedWord qualify adt
    if containers.any (fun (c, isClass) => isClass && c == adt.name) then
      typeBlocks := typeBlocks ++ flush pending ++ [text]
      pending := []
    else
      pending := pending ++ [text]
  typeBlocks := typeBlocks ++ flush pending
  -- Definitions, in dependency order, grouped into one namespace block per run of the same owner.
  let mut defBlocks : List String := []
  let mut currentOwner : Option String := none
  let mut currentDefs : List String := []
  let closeBlock (owner : Option String) (defs : List String) : List String :=
    match owner with
    | some name => if defs.isEmpty then [] else [s!"namespace {leanTypeName name}\n\n{"\n\n".intercalate defs}\n\nend {leanTypeName name}"]
    | none => []
  for decl in prog.decls do
    let owner := ".".intercalate ((decl.name.splitOn ".").dropLast)
    if currentOwner != some owner then
      defBlocks := defBlocks ++ closeBlock currentOwner currentDefs
      currentOwner := some owner
      currentDefs := []
    currentDefs := currentDefs ++ [← printDecl ctx decl]
  defBlocks := defBlocks ++ closeBlock currentOwner currentDefs
  let recordNote := if prog.adts.any (·.isStruct) then "\n\nRecord fields are the values a decision is made from (database rows, API results, flags): the Ruby\nis verified as a function of them, not the code that computes them." else ""
  let typeSection := if typeBlocks.isEmpty then "" else s!"{"\n\n".intercalate typeBlocks}\n\n"
  pure s!"/-!
Generated by `lean_ruby import-ruby` from `{sourceName}` and `{signatureName}`. Do not edit this file;
change the Ruby and regenerate. Write theorems about these definitions in a separate file that imports it.

`/` and `%` on `Int` are `Int.ediv` and `Int.emod`; the importer only emits them with a positive
literal divisor, where they agree with Ruby's floor division and modulo.{recordNote}
-/

{typeSection}{"\n\n".intercalate defBlocks}
"

end LeanRuby.RubyImport
