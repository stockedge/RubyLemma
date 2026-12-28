import LeanRuby.RubyImport.Lift

/-!
# Typing and lifting a Ruby module or class to Core IR

`liftModule` turns an `RbModule` and the RBS environment into a `Core.Prog`. While elaborating,
every expression is built twice (see `Lift.lean`): once with Lean primitives (`core`) and once with
the Ruby operations the source performs (`ruby`), and `liftModule` checks `compileProg core =
reading`.

Values that decisions are made from are modelled as follows:

* an RBS class is a **record** (`structure`): its zero-argument methods are fields, read with
  `proj`. Their values come from the database, an API or a flag, and are inputs;
* a symbol union (`type role = :admin | :operator`) is an **enum** (`inductive`);
* `T?` is `Option T`, with `nil`, `nil?`, `present?`, `&.`, `||` and Ruby's truthiness rules for
  conditions;
* `case/when`, `[a, b].include?(x)` and `[a, b].max/min` are desugared to `if` chains.

Everything is a `cases`, `ctor`, `proj` or `prim` of the existing Core IR, so `compileProg_sound`
applies unchanged.
-/

namespace LeanRuby.RubyImport

open LeanRuby.CoreToRuby

private def decodeLiteralRegexBody : List Char → Option String
  | [] => some ""
  | '\\' :: c :: rest =>
    if "().[]{}+*?|^$\\-".toList.contains c then
      (decodeLiteralRegexBody rest).map (fun tail => c.toString ++ tail)
    else none
  | '\\' :: [] => none
  | c :: rest =>
    if ".^$|?*+()[]{}\\".toList.contains c then none
    else (decodeLiteralRegexBody rest).map (fun tail => c.toString ++ tail)

private def literalRegexSuffix (pattern : String) : Option String := do
  guard (pattern.endsWith "\\z")
  let body := (pattern.dropEnd 2).toString
  decodeLiteralRegexBody body.toList

/-- Specification of one Ruby parameter in declaration order. -/
structure ParamSpec where
  name : String
  ty : Ty
  kind : RbParamKind := .requiredPositional

/-- An imported method. -/
structure MethodInfo where
  /-- The Core and Lean name: `Container.rubyName`. -/
  coreName : String
  /-- Parameter types without `self`. -/
  paramTypes : List Ty
  /-- Parameter specs in declaration order (with keyword/default info for callers). -/
  paramSpecs : List ParamSpec := []
  returnType : Ty
  isInstance : Bool

/-- Enums and records that the imported methods can mention. -/
structure TypeTables where
  /-- Lean type name and its symbols. -/
  enums : List (String × List String) := []
  /-- Class name and its fields (Ruby name, type); a field's position is its `proj` index. -/
  records : List (String × List (String × Ty)) := []
  adts : List AdtInfo := []

structure ElabContext where
  path : String
  container : String
  isClass : Bool
  rbs : RbsEnv
  tables : TypeTables
  /-- Imported methods of the container being elaborated, by Ruby name. -/
  methods : List (String × MethodInfo)
  /-- The imported methods of every container of the program, by container name. -/
  allMethods : List (String × List (String × MethodInfo)) := []
  /-- Constructor summaries for source classes. A `.new` call can be lowered to a record only
  when the corresponding Ruby `initialize` is proven to be the same field assignment. -/
  allConstructors : List (String × RbConstructor) := []
  /-- Constants per container (`CONST = expr`). -/
  allConstants : List (String × List (String × Except String RbExpr)) := []

/-! ## RBS types to Core types -/

def rbTypeToTy (env : RbsEnv) : RbType → Ty
  | .integer => .int
  | .bool => .bool
  | .string => .string
  | .void => .unit
  | .named name =>
    if name == "Date" && (env.findClass? name).isNone then .adt "RubyDateValue"
    else .adt (if (env.findEnum? name).isSome then camelCase name else name)
  | .option inner => .option (rbTypeToTy env inner)
  | .list element => .list (rbTypeToTy env element)

private def stripOption : Ty → Ty
  | .option inner => inner
  | ty => ty

/-- `admin?` and `admin` would both be the Lean field `admin`. -/
private def leanFieldName (rubyName : String) : String :=
  if rubyName.endsWith "?" then (rubyName.dropEnd 1).toString else rubyName

/-- Field names of the lookup table of an oracle method with one argument. -/
private def oracleArgumentsSuffix : String := "_asked"
private def oracleResultsSuffix : String := "_answers"

private def baseTypeName : RbType → Option String
  | .named name => some name
  | .option inner => baseTypeName inner
  | .list element => baseTypeName element
  | _ => none

/-- Adds `rbType` and what it refers to to `tables`, dependencies first (a Lean `structure` can only
use types defined before it). `path`: the classes being defined, to reject a cycle. -/
private def collectIntoFuel (fuel : Nat) (env : RbsEnv) (importedByClass : String → List String)
    (askedOracles : List String) (path : List String) (rbType : RbType) (tables : TypeTables) : Except String TypeTables := do
  match fuel with
  | 0 => throw "type table nesting depth limit exceeded"
  | fuel' + 1 =>
    let some name := baseTypeName rbType | pure tables
    if let some enumDecl := env.findEnum? name then
      let leanName := camelCase name
      if tables.enums.any (·.1 == leanName) then return tables
      return { tables with
        enums := tables.enums ++ [(leanName, enumDecl.constructors)]
        adts := tables.adts ++ [{ name := leanName, isStruct := false
                                  ctors := enumDecl.constructors.map fun c => { name := s!"{leanName}.{c}", fields := [] } }] }
    if name == "Date" && (env.findClass? name).isNone then
      let dateName := "RubyDateValue"
      if tables.records.any (·.1 == dateName) then return tables
      let dateFields : List FieldInfo := [
        { name := "ajd_numerator", ty := .int },
        { name := "ajd_denominator", ty := .int }
      ]
      let dateInfo : AdtInfo := {
        name := dateName
        isStruct := true
        ctors := [{ name := s!"{dateName}.mk", fields := dateFields }]
      }
      return { tables with
        records := tables.records ++ [(dateName, [("ajd_numerator", .int), ("ajd_denominator", .int)])]
        adts := tables.adts ++ [dateInfo]
      }
    let some cls := env.findClass? name
      | throw s!"`{name}` is neither a symbol-union type alias nor a class of the RBS file"
    if tables.records.any (·.1 == name) then return tables
    if path.contains name then
      throw s!"classes reference each other in a cycle ({" -> ".intercalate (path.reverse ++ [name])}); a Lean structure cannot contain itself"
    -- Imported methods are functions of the record, not fields of it.
    let imported := importedByClass name
    let zeroArgMethods : List (String × Except String RbType) := cls.methods.filterMap fun m =>
      match m.signature with
      | .ok sig =>
        if sig.requiredPositionals.isEmpty && sig.optionalPositionals.isEmpty &&
            sig.requiredKeywords.isEmpty && sig.optionalKeywords.isEmpty &&
            !m.isSingleton && !imported.contains m.name then
          some (m.name, .ok sig.returnType)
        else none
      | _ => none
    -- A method with one argument and a `bool` result that is not imported is an oracle (a one-argument
    -- predicate such as `permits?(record)` whose value the importer cannot see). It becomes a lookup table, two parallel lists:
    -- the arguments it was asked about and its answers; any other argument is answered `false`.
    let oracleTables : List (String × Except String RbType) := cls.methods.flatMap fun m =>
      match m.signature with
      | .ok sig =>
        match sig.requiredPositionals, sig.returnType with
        | [argumentType], .bool =>
          if sig.optionalPositionals.isEmpty && sig.requiredKeywords.isEmpty && sig.optionalKeywords.isEmpty &&
              !m.isSingleton && !imported.contains m.name && askedOracles.contains m.name then
            [(s!"{leanFieldName m.name}{oracleArgumentsSuffix}", .ok (.list argumentType)),
             (s!"{leanFieldName m.name}{oracleResultsSuffix}", .ok (.list .bool))]
          else []
        | _, _ => []
      | _ => []
    let candidates : List (String × Except String RbType) := (cls.attrs.map fun a => (a.name, a.type)) ++ zeroArgMethods ++ oracleTables
    let mut fields : List (String × RbType) := []
    for (fieldName, fieldType) in candidates do
      -- A field of an unsupported type is dropped; the Ruby only fails if it reads it.
      if let .ok rbFieldType := fieldType then
        if fields.any (·.1 == fieldName) then continue
        if fields.any (fun f => leanFieldName f.1 == leanFieldName fieldName) then
          throw s!"`{name}` has both `{fieldName}` and another member that maps to the same Lean field `{leanFieldName fieldName}`"
        fields := fields ++ [(fieldName, rbFieldType)]
    let mut updated := tables
    for (_, fieldType) in fields do
      updated ← collectIntoFuel fuel' env importedByClass askedOracles (name :: path) fieldType updated
    let fieldInfos : List FieldInfo := fields.map fun (n, t) => { name := n, ty := rbTypeToTy env t }
    pure { updated with
      records := updated.records ++ [(name, fieldInfos.map fun f => (f.name, f.ty))]
      adts := updated.adts ++ [{ name, isStruct := true, ctors := [{ name := s!"{name}.mk", fields := fieldInfos }] }] }

def collectTypeTables (env : RbsEnv) (importedByClass : String → List String) (askedOracles : List String)
    (roots : List RbType) : Except String TypeTables :=
  roots.foldlM (fun tables root => collectIntoFuel 4096 env importedByClass askedOracles [] root tables) {}

/-! ## Elaboration -/

/-- Block methods (`any?`, `map`, ...) become recursive helper definitions over a list; they are
collected here and added to the program next to the method that needed them. -/
structure HelperState where
  helpers : List (Decl × RMethod) := []

private abbrev ElabM := ReaderT ElabContext (StateT HelperState (Except String))

private def failAt {α : Type} (pos : SourcePos) (message : String) : ElabM α := do
  throw s!"{pos.render (← read).path}: {message}"

private def expectTy (pos : SourcePos) (what : String) (expected actual : Ty) : ElabM Unit := do
  unless expected == actual do
    failAt pos s!"{what} must be {tyName expected}, found {tyName actual}"

private def mkLit (ty : Ty) (lit : Lit) (rlit : RLit) : Elaborated := { ty, core := .lit lit, ruby := .lit rlit }
private def mkBool (b : Bool) : Elaborated := mkLit .bool (.bool b) (.bool b)
private def mkVar (name : String) (ty : Ty) : Elaborated := { ty, core := .var name, ruby := .var name }

private def optionNone (inner : Ty) : Elaborated :=
  { ty := .option inner, core := .prim .optNone [], ruby := .prim .optNone [] }

private def optionSome (value : Elaborated) : Elaborated :=
  { ty := .option value.ty, core := .prim .optSome [value.core], ruby := .prim .optSome [value.ruby] }

/-- `cases` on `scrutinee`; arms are (constructor, binders, body). -/
private def casesOn (scrutinee : Elaborated) (arms : List (String × List String × Elaborated))
    (fallback : Option Elaborated) (ty : Ty) : Elaborated :=
  { ty
    core := .cases scrutinee.core (arms.map fun (c, bs, e) => ⟨c, bs, e.core⟩) (fallback.map (·.core))
    ruby := .cases scrutinee.ruby (arms.map fun (c, bs, e) => ⟨c, bs, e.ruby⟩) (fallback.map (·.ruby)) }

private def boolCases (cond thenExpr elseExpr : Elaborated) : Elaborated :=
  casesOn cond [("Bool.true", [], thenExpr), ("Bool.false", [], elseExpr)] none thenExpr.ty

private def isNone (value : Elaborated) : Elaborated :=
  casesOn value [("Option.none", [], mkBool true)] (some (mkBool false)) .bool

private def boolNot (value : Elaborated) : Elaborated :=
  { ty := .bool, core := .prim .boolNot [value.core], ruby := .prim .boolNot [value.ruby] }

/-- Ruby's truthiness for a condition: `false` and `nil` are falsy, everything else is truthy. Only
`bool` and nullable values are accepted; `if n` for an Integer or String is almost surely a bug. -/
private def truthy (pos : SourcePos) (what : String) (value : Elaborated) : ElabM Elaborated := do
  match value.ty with
  | .bool => pure value
  | .option .bool =>
    pure (casesOn value [("Option.some", ["__v"], mkVar "__v" .bool)] (some (mkBool false)) .bool)
  | .option _ =>
    pure (casesOn value [("Option.some", ["__v"], mkBool true)] (some (mkBool false)) .bool)
  | ty => failAt pos s!"{what} must be bool or nullable, found {tyName ty}"

/-- A symbol literal: the enum that has it. `hint` settles a symbol that two enums share. -/
private def resolveSymbol (pos : SourcePos) (name : String) (hint : Option Ty) : ElabM Elaborated := do
  let context ← read
  let owners : List (String × List String) := context.tables.enums.filter fun (_, symbols) => symbols.contains name
  let hinted : List (String × List String) := match hint with
    | some ty => owners.filter fun (enumName, _) => stripOption ty == Ty.adt enumName
    | none => []
  let chosen : Option String :=
    match hinted, owners with
    | [(enumName, _)], _ => some enumName
    | [], [(enumName, _)] => some enumName
    | _, _ => none
  match chosen with
  | some enumName =>
    pure { ty := .adt enumName, core := .ctor enumName s!"{enumName}.{name}" [], ruby := .ctor enumName s!"{enumName}.{name}" [] }
  | none =>
    if owners.isEmpty then failAt pos s!"`:{name}` is not a member of any symbol-union type that the imported methods' signatures use"
    else failAt pos s!"`:{name}` belongs to several symbol-union types; compare it with a typed value so the type is clear"

/-- `==` on two elaborated values. nil never equals a non-nil value; records are rejected because
Ruby compares them by identity or ActiveRecord id, which the model does not have. -/
private def equalElabFuel (fuel : Nat) (pos : SourcePos) (lhs rhs : Elaborated) : ElabM Elaborated := do
  match fuel with
  | 0 => failAt pos "equality elaboration depth limit exceeded"
  | fuel' + 1 =>
    let context ← read
    let isNilLiteral (e : Elaborated) : Bool := match e.core with | .prim .optNone [] => true | _ => false
    -- `x == nil` is the nil test, whatever the type of `x`.
    if isNilLiteral rhs then
      unless (match lhs.ty with | .option _ => true | _ => false) do
        failAt pos s!"`== nil` on {tyName lhs.ty}, which the RBS says is never nil (it would always be false)"
      return isNone lhs
    if isNilLiteral lhs then return ← equalElabFuel fuel' pos rhs lhs
    match lhs.ty, rhs.ty with
    | .option x, .option y =>
      unless x == y do failAt pos s!"cannot compare {tyName lhs.ty} with {tyName rhs.ty}"
      let inner ← equalElabFuel fuel' pos (mkVar "__l" x) (mkVar "__r" x)
      pure (casesOn lhs
        [("Option.none", [], isNone rhs),
         ("Option.some", ["__l"], casesOn rhs [("Option.some", ["__r"], inner)] (some (mkBool false)) .bool)] none .bool)
    | .option x, y =>
      unless x == y do failAt pos s!"cannot compare {tyName lhs.ty} with {tyName rhs.ty}"
      let inner ← equalElabFuel fuel' pos (mkVar "__l" x) rhs
      pure (casesOn lhs [("Option.some", ["__l"], inner)] (some (mkBool false)) .bool)
    | _, .option _ => equalElabFuel fuel' pos rhs lhs
    | x, y =>
      unless x == y do failAt pos s!"cannot compare {tyName x} with {tyName y}"
      match x with
      | .int | .string | .bool =>
        let some leanPlan := leanBinary? .eq x | failAt pos s!"`==` is not supported on {tyName x}"
        let some rubyPlan := rubyBinary? .eq x | failAt pos s!"internal error: no Ruby reading of `==` on {tyName x}"
        pure { ty := .bool
               core := leanPlan.build (fun p args => .prim p args) (fun e => .prim .boolNot [e]) lhs.core rhs.core
               ruby := rubyPlan.build (fun p args => .prim p args) (fun e => .prim .boolNot [e]) lhs.ruby rhs.ruby }
      | .adt name =>
        let some (_, symbols) := context.tables.enums.find? (·.1 == name)
          | -- ActiveRecord compares two records by class and primary key, so a record with an `id` field
            -- is equal to another of the same type exactly when the ids are equal. A record without an
            -- `id` (a plain object) is compared by identity in Ruby, which the subset does not model.
            match (context.tables.records.lookup name).bind fun fields =>
                (fields.findIdx? (·.1 == "id")).bind fun index => (fields[index]?).map fun field => (index, field) with
            | some (index, (_, idTy)) =>
              equalElabFuel fuel' pos
                { ty := idTy, core := .proj index lhs.core, ruby := .proj index lhs.ruby }
                { ty := idTy, core := .proj index rhs.core, ruby := .proj index rhs.ruby }
            | none => failAt pos s!"`==` on `{name}` is not supported: records without an `id` are compared by identity in Ruby"
        match rhs.core with
        | .ctor _ constructorName [] =>
          pure (casesOn lhs [(constructorName, [], mkBool true)] (some (mkBool false)) .bool)
        | _ =>
          pure (casesOn lhs (symbols.map fun symbol =>
            (s!"{name}.{symbol}", [], casesOn rhs [(s!"{name}.{symbol}", [], mkBool true)] (some (mkBool false)) .bool)) none .bool)
      | _ => failAt pos s!"`==` is not supported on {tyName x}"

private def equalElab (pos : SourcePos) (lhs rhs : Elaborated) : ElabM Elaborated :=
  equalElabFuel 4096 pos lhs rhs

private def listNil (element : Ty) : Elaborated :=
  { ty := .list element, core := .prim .listNil [], ruby := .prim .arrayEmpty [] }

private def listCons (head tail : Elaborated) : Elaborated :=
  { ty := tail.ty, core := .prim .listCons [head.core, tail.core], ruby := .prim .arrayCons [head.ruby, tail.ruby] }

private def intLiteral (n : Int) : Elaborated := mkLit .int (.int n) (.int n)

private def addInts (a b : Elaborated) : Elaborated :=
  { ty := .int, core := .prim .intAdd [a.core, b.core], ruby := .prim .add [a.ruby, b.ruby] }

private def listLength (list : Elaborated) : Elaborated :=
  { ty := .int, core := .prim .intOfNat [.prim .listLen [list.core]], ruby := .prim .identity [.prim .arrayLen [list.ruby]] }

private def isEmptyList (list : Elaborated) : Elaborated :=
  casesOn list [("List.nil", [], mkBool true)] (some (mkBool false)) .bool

/-- Variables a Core expression reads but does not bind. -/
private def freeVariablesFuel (fuel : Nat) (e : Expr) : List String :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    match e with
    | .var x => [x]
    | .lit _ | .unreach => []
    | .prim _ args | .ctor _ _ args | .call _ args => args.flatMap (freeVariablesFuel fuel')
    | .proj _ inner => freeVariablesFuel fuel' inner
    | .letE x rhs body => freeVariablesFuel fuel' rhs ++ (freeVariablesFuel fuel' body).filter (· != x)
    | .cases discr arms default? =>
      freeVariablesFuel fuel' discr ++ arms.flatMap (fun arm => (freeVariablesFuel fuel' arm.body).filter (!arm.binders.contains ·)) ++
        (default?.map (freeVariablesFuel fuel')).getD []

private def freeVariables (e : Expr) : List String :=
  freeVariablesFuel 4096 e

/-- `folder: { owner: x }` is the field path `folder.owner` tested against `x`. -/
private def flattenFieldTestsFuel (fuel : Nat) (path : List String) (pairs : List (String × RbExpr)) :
    List (List String × RbExpr) :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    match pairs with
    | [] => []
    | (field, .hash _ inner) :: rest =>
      flattenFieldTestsFuel fuel' (path ++ [field]) inner ++ flattenFieldTestsFuel fuel' path rest
    | (field, value) :: rest =>
      (path ++ [field], value) :: flattenFieldTestsFuel fuel' path rest

private def flattenFieldTests (path : List String) (pairs : List (String × RbExpr)) :
    List (List String × RbExpr) :=
  flattenFieldTestsFuel 4096 path pairs

private def isInertLiteral : RbExpr → Bool
  | .nil _ | .int _ _ | .bool _ _ | .str _ _ | .sym _ _ => true
  | _ => false

private def blockMethodNames : List String :=
  ["any?", "all?", "none?", "map", "select", "filter", "reject", "count", "find", "detect",
   "filter_map", "compact_map", "sum", "each", "each_with_index"]

/-- Resolves a constant name like `THRESHOLD` or `Outer::THRESHOLD` against imported constants. -/
private def resolveConstant? (context : ElabContext) (constName : String) : Option (Except String RbExpr) :=
  let own := (context.allConstants.lookup context.container).bind (·.lookup constName)
  own <|> (match (constName.splitOn "::").reverse with
    | short :: rest@(_ :: _) =>
      let owner := "::".intercalate rest.reverse
      (context.allConstants.lookup owner).bind (·.lookup short)
    | [short] =>
      let parts := context.container.splitOn "::"
      (List.range parts.length).reverse.findSome? fun len =>
        let owner := "::".intercalate (parts.take len)
        (context.allConstants.lookup owner).bind (·.lookup short)
    | [] => none)

/-- If `cond` is a pure nil/presence check on a nullable local variable (whose inner type is not `Bool`
for truthiness, and not `String`/`Bool` for `.present?`/`.blank?`), returns `(varName, innerTy, trueMeansSome)`. -/
private def narrowableVar? (locals : List (String × Ty)) : RbExpr → Option (String × Ty × Bool)
  | .call _ (some (.var _ name)) "nil?" []
  | .call _ (some (.var _ name)) "==" [.nil _]
  | .call _ (some (.nil _)) "==" [.var _ name] =>
    match locals.lookup name with
    | some (.option inner) => some (name, inner, false)
    | _ => none
  | .call _ (some (.var _ name)) "!=" [.nil _]
  | .call _ (some (.nil _)) "!=" [.var _ name] =>
    match locals.lookup name with
    | some (.option inner) => some (name, inner, true)
    | _ => none
  | .call _ (some (.var _ name)) "present?" [] =>
    match locals.lookup name with
    | some (.option (.list _)) => none
    | some (.option inner) => if inner != .bool && inner != .string then some (name, inner, true) else none
    | _ => none
  | .call _ (some (.var _ name)) "blank?" [] =>
    match locals.lookup name with
    | some (.option (.list _)) => none
    | some (.option inner) => if inner != .bool && inner != .string then some (name, inner, false) else none
    | _ => none
  | .var _ name =>
    match locals.lookup name with
    | some (.option inner) => if inner != .bool then some (name, inner, true) else none
    | _ => none
  | .call _ (some innerCond) "!" [] =>
    (narrowableVar? locals innerCond).map fun (n, ty, b) => (n, ty, !b)
  | _ => none

private def endsInReturn : List RbStmt → Bool
  | [] => false
  | [.ret ..] => true
  | [.next ..] => true
  | _ :: rest => endsInReturn rest

private def assignedNamesFuel (fuel : Nat) (statements : List RbStmt) : List String :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    match statements with
    | [] => []
    | .assign _ name _ :: rest => name :: assignedNamesFuel fuel' rest
    | .expr _ (.ifE _ _ thenBody elseBody?) :: rest =>
        assignedNamesFuel fuel' thenBody ++ assignedNamesFuel fuel' (elseBody?.getD []) ++ assignedNamesFuel fuel' rest
    | .expr _ (.caseWhen _ _ clauses elseBody?) :: rest =>
        clauses.flatMap (fun (_, body) => assignedNamesFuel fuel' body) ++
          assignedNamesFuel fuel' (elseBody?.getD []) ++ assignedNamesFuel fuel' rest
    | _ :: rest => assignedNamesFuel fuel' rest

private def assignedNames (statements : List RbStmt) : List String :=
  assignedNamesFuel 4096 statements

private def replaceNextWithAccumulatorReturnFuel (fuel : Nat) (stateValue : RbExpr) (statement : RbStmt) : RbStmt :=
  match fuel with
  | 0 => statement
  | fuel' + 1 =>
    match statement with
    | .next pos => .ret pos stateValue
    | .expr pos (.ifE ifPos cond thenBody elseBody?) =>
        .expr pos (.ifE ifPos cond (thenBody.map (replaceNextWithAccumulatorReturnFuel fuel' stateValue))
          (elseBody?.map (List.map (replaceNextWithAccumulatorReturnFuel fuel' stateValue))))
    | .expr pos (.caseWhen casePos subject clauses elseBody?) =>
        .expr pos (.caseWhen casePos subject
          (clauses.map fun (values, body) => (values, body.map (replaceNextWithAccumulatorReturnFuel fuel' stateValue)))
          (elseBody?.map (List.map (replaceNextWithAccumulatorReturnFuel fuel' stateValue))))
    | other => other

private def replaceNextWithAccumulatorReturn (stateValue : RbExpr) (statement : RbStmt) : RbStmt :=
  replaceNextWithAccumulatorReturnFuel 4096 stateValue statement

private def hasExplicitReturnFuel (fuel : Nat) (statements : List RbStmt) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match statements with
    | [] => false
    | .ret .. :: _ => true
    | .expr _ (.ifE _ _ thenBody elseBody?) :: rest =>
        hasExplicitReturnFuel fuel' thenBody || hasExplicitReturnFuel fuel' (elseBody?.getD []) || hasExplicitReturnFuel fuel' rest
    | .expr _ (.caseWhen _ _ clauses elseBody?) :: rest =>
        clauses.any (fun (_, body) => hasExplicitReturnFuel fuel' body) ||
          hasExplicitReturnFuel fuel' (elseBody?.getD []) || hasExplicitReturnFuel fuel' rest
    | _ :: rest => hasExplicitReturnFuel fuel' rest

private def hasExplicitReturn (statements : List RbStmt) : Bool :=
  hasExplicitReturnFuel 4096 statements

private def isPlainOperand : RbExpr → Bool
  | .var .. | .int .. | .bool .. | .str .. | .sym .. | .nil .. => true
  | _ => false

/-- Binds `operand` to a fresh name unless it is already a variable or literal, returning the
expression to use for it and the bindings to put first. The `__` prefix cannot clash with Ruby
locals, and the source position makes each call site unique. -/
private def bindOnce (pos : SourcePos) (label : String) (operand : RbExpr) : RbExpr × List RbStmt :=
  if isPlainOperand operand then (operand, [])
  else
    let name := s!"__{label}_{pos.line}_{pos.column}"
    (.var pos name, [.assign pos name operand])


/-- A non-last statement that is not an `if` guard, an assignment or a `return`: always an error. -/
private def elabDiscardedStatement (value : RbExpr) : ElabM Elaborated := do
  let pos := value.pos
    -- `if c; x = 1; else; x = 2; end` followed by more code is the usual way to write a
    -- conditional assignment, so say how to write it instead.
    let assignedIn (body : List RbStmt) : Option String :=
      body.findSome? fun | .assign _ name _ => some name | _ => none
    match value with
    | .ifE _ _ thenBody elseBody? =>
      match assignedIn thenBody <|> elseBody?.bind assignedIn with
      | some name =>
        failAt pos s!"assigning to `{name}` inside an `if` is not supported (a `let` cannot leave the branch); write `{name} = if ... else ... end` instead"
      | none => failAt pos "a statement that is not the last one has no effect (the subset has no side effects)"
    | _ =>
      failAt pos "a statement that is not the last one has no effect (the subset has no side effects); assign it to a variable or remove it"

mutual
  /-- `outerNames`: variables that exist outside the enclosing `if` branches. Ruby would let an
  assignment inside a branch change them, and a `let` inside the branch cannot, so assigning to one
  is rejected instead of silently reading the stale outer value afterwards. `hint`: the type the
  context expects, used only to type `nil` and shared symbols. -/
  private def elabExprFuel (fuel : Nat) (locals : List (String × Ty)) (outerNames : List String) (tail : Bool)
      (hint : Option Ty) (expr : RbExpr) : ElabM Elaborated := do
    match fuel with
    | 0 => failAt expr.pos "Ruby elaboration depth limit exceeded"
    | fuel' + 1 =>
      match expr with
        | .int _ value => pure (mkLit .int (.int value) (.int value))
        | .bool _ value => pure (mkBool value)
        | .str _ value => pure (mkLit .string (.string value) (.str value))
        | .regexp pos _ => failAt pos "regular expressions are only accepted as the first argument of `String#gsub` with a supported end-anchored literal pattern"
        | .sym pos name => resolveSymbol pos name hint
        | .nil pos =>
          match hint with
          | some (.option inner) => pure (optionNone inner)
          | _ => failAt pos "`nil` needs a known nullable type here (compare it with a nullable value, or use `.nil?`)"
        | .var pos name =>
          match locals.lookup name with
          | some ty => pure (mkVar name ty)
          | none => failAt pos s!"variable `{name}` is not assigned on every path that reaches here"
        | .constRef pos name => do
          match resolveConstant? (← read) name with
          | some (.ok constExpr) => elabExprFuel fuel' [] [] false hint constExpr
          | some (.error msg) => throw msg
          | none => failAt pos s!"`{name}` cannot be used as a value"
        | .range pos _ _ _ => failAt pos "range literals can only be used with `.cover?`, `.include?`, or `case`/`when`"
        | .hash pos _ => failAt pos "`key: value` is only supported as the argument of `where`, `exists?` and `find_by` on an Array"
        | .and pos lhs rhs => do
          let l ← elabExprFuel fuel' locals outerNames false none lhs
          expectTy lhs.pos "operand of `&&` (use `.nil?`/`.present?` to test a nullable value)" .bool l.ty
          let r ← elabExprFuel fuel' locals outerNames false none rhs
          expectTy rhs.pos "operand of `&&`" .bool r.ty
          let _ := pos
          pure (boolCases l r (mkBool false))
        | .or pos lhs rhs => do
          let l ← elabExprFuel fuel' locals outerNames false none lhs
          match l.ty with
          | .bool =>
            let r ← elabExprFuel fuel' locals outerNames false none rhs
            expectTy rhs.pos "operand of `||`" .bool r.ty
            pure (boolCases l (mkBool true) r)
          | .option inner =>
            let r ← elabExprFuel fuel' locals outerNames false (some l.ty) rhs
            if inner == .bool then
              expectTy rhs.pos "right operand of `||` after a nullable bool" .bool r.ty
              let asBool ← truthy pos "operand of `||`" l
              pure (boolCases asBool (mkBool true) r)
            else if r.ty == inner then
              pure (casesOn l [("Option.some", ["__v"], mkVar "__v" inner)] (some r) inner)
            else if r.ty == l.ty then
              pure (casesOn l [("Option.some", ["__v"], optionSome (mkVar "__v" inner))] (some r) l.ty)
            else failAt rhs.pos s!"right operand of `||` must be {tyName inner} or {tyName l.ty}, found {tyName r.ty}"
          | ty => failAt lhs.pos s!"left operand of `||` must be bool or nullable, found {tyName ty}"
        | .ifE pos cond thenBody elseBody? => do
          let branchOuter := locals.map (·.1)
          let liftToOption (inner : Ty) (t : Elaborated) : ElabM Elaborated :=
            if t.ty == inner then pure (optionSome t)
            else if t.ty == .option inner then pure t
            else do
              expectTy pos "branch of `if`" (.option inner) t.ty
              pure t
          let unifyBranches (t e : Elaborated) : ElabM (Elaborated × Elaborated) :=
            if t.ty == e.ty then pure (t, e)
            else if t.ty == .option e.ty then pure (t, optionSome e)
            else if e.ty == .option t.ty then pure (optionSome t, e)
            else do
              expectTy pos "the `else` branch" t.ty e.ty
              pure (t, e)
          let branchHint (tTy? : Option Ty) : Option Ty :=
            match hint with
            | some (.option _) => hint
            | _ => tTy? <|> hint
          match elseBody? with
          | none =>
            let some (.option inner) := hint
              | failAt pos "`if` without `else` evaluates to nil when the condition is false"
            if let some (varName, varInner, trueMeansSome) := narrowableVar? locals cond then
              if trueMeansSome then
                let t ← elabBodyFuel fuel' ((varName, varInner) :: locals) branchOuter tail hint thenBody
                let lifted ← liftToOption inner t
                pure (casesOn (mkVar varName (.option varInner)) [("Option.some", [varName], lifted)] (some (optionNone inner)) (.option inner))
              else
                let t ← elabBodyFuel fuel' locals branchOuter tail hint thenBody
                let lifted ← liftToOption inner t
                pure (casesOn (mkVar varName (.option varInner)) [("Option.some", [varName], optionNone inner)] (some lifted) (.option inner))
            else
              let c ← elabExprFuel fuel' locals outerNames false none cond
              let c ← truthy cond.pos "condition" c
              let t ← elabBodyFuel fuel' locals branchOuter tail hint thenBody
              let lifted ← liftToOption inner t
              pure (boolCases c lifted (optionNone inner))
          | some elseBody =>
            if let some (varName, inner, trueMeansSome) := narrowableVar? locals cond then
              if trueMeansSome then
                let t ← elabBodyFuel fuel' ((varName, inner) :: locals) branchOuter tail (branchHint none) thenBody
                let e ← elabBodyFuel fuel' locals branchOuter tail (branchHint (some t.ty)) elseBody
                let (t', e') ← unifyBranches t e
                pure (casesOn (mkVar varName (.option inner)) [("Option.some", [varName], t')] (some e') t'.ty)
              else
                let t ← elabBodyFuel fuel' locals branchOuter tail (branchHint none) thenBody
                let e ← elabBodyFuel fuel' ((varName, inner) :: locals) branchOuter tail (branchHint (some t.ty)) elseBody
                let (t', e') ← unifyBranches t e
                pure (casesOn (mkVar varName (.option inner)) [("Option.some", [varName], e')] (some t') t'.ty)
            else
              let c ← elabExprFuel fuel' locals outerNames false none cond
              let c ← truthy cond.pos "condition" c
              let t ← elabBodyFuel fuel' locals branchOuter tail (branchHint none) thenBody
              let e ← elabBodyFuel fuel' locals branchOuter tail (branchHint (some t.ty)) elseBody
              let (t', e') ← unifyBranches t e
              pure (boolCases c t' e')
        | .array pos elements => do
          let elementHint : Option Ty := match hint with | some (.list element) => some element | _ => none
          let values ← elements.mapM (elabExprFuel fuel' locals outerNames false elementHint)
          let elementTy ← match values.head?, elementHint with
            | some first, _ => pure first.ty
            | none, some ty => pure ty
            | none, none => failAt pos "an empty array literal needs a known element type here"
          for (value, element) in values.zip elements do
            expectTy element.pos "element of the array" elementTy value.ty
          pure (values.foldr listCons (listNil elementTy))
        | .blockCall pos receiver name args param body => elabBlockCallFuel fuel' locals outerNames pos receiver name args param body
        | .unitBlockCall pos .. => failAt pos "a block needs one named parameter, as in `{ |x| ... }` or `{ it... }`"
        | .indexedBlockCall pos receiver name args param indexParam body =>
          elabIndexedBlockCallFuel fuel' locals outerNames pos receiver name args param indexParam body
        | .safeBlockCall pos receiver name args param body => do
          let r ← elabExprFuel fuel' locals outerNames false none receiver
          let .option inner := r.ty
            | failAt pos s!"`&.` needs a nullable receiver, found {tyName r.ty} (the RBS says it is never nil)"
          let valueName := "__recv"
          let access ← elabBlockCallFuel fuel' ((valueName, inner) :: locals) outerNames pos (.var pos valueName) name args param body
          let wrapped := match access.ty with
            | .option _ => access
            | _ => optionSome access
          pure (casesOn r [("Option.some", [valueName], wrapped)] (some (optionNone (stripOption access.ty))) wrapped.ty)
        | .call pos receiver name args => elabCallFuel fuel' locals outerNames pos receiver name args
        | .safeCall pos receiver name args => do
          let r ← elabExprFuel fuel' locals outerNames false none receiver
          let .option inner := r.ty
            | failAt pos s!"`&.` needs a nullable receiver, found {tyName r.ty} (the RBS says it is never nil)"
          let valueName := "__recv"
          let access ← elabCallFuel fuel' ((valueName, inner) :: locals) outerNames pos (some (.var pos valueName)) name args
          -- Ruby's `a&.b` is nil when `a` is nil, and the value of `a.b` otherwise (itself possibly nil).
          let wrapped := match access.ty with
            | .option _ => access
            | _ => optionSome access
          pure (casesOn r [("Option.some", [valueName], wrapped)] (some (optionNone (stripOption access.ty))) wrapped.ty)
        | .caseWhen pos subject clauses elseBody? => do
          let context ← read
          let subjectValue ← elabExprFuel fuel' locals outerNames false none subject
          let (subjectRef, bindings) := bindOnce pos "case" subject
          let matchOneValue (v : RbExpr) : RbExpr :=
            match v with
            | .range .. => RbExpr.call v.pos (some v) "cover?" [subjectRef]
            | .constRef _ cName =>
              match resolveConstant? context cName with
              | some (.ok resolved@(.range ..)) => RbExpr.call v.pos (some resolved) "cover?" [subjectRef]
              | _ => RbExpr.call v.pos (some subjectRef) "==" [v]
            | _ => RbExpr.call v.pos (some subjectRef) "==" [v]
          let valuesMatch (values : List RbExpr) : RbExpr :=
            match values.map matchOneValue with
            | [] => .bool pos false
            | first :: more => more.foldl (fun acc c => RbExpr.or pos acc c) first
          -- An enum with every member listed has no "no clause matched" case, so the last clause
          -- is the `else`.
          let listed : List String := clauses.flatMap fun (values, _) => values.filterMap fun
            | .sym _ s => some s
            | _ => none
          let enumTables := (← read).tables.enums
          let exhaustive := match subjectValue.ty with
            | .adt enumName =>
              match enumTables.find? (·.1 == enumName) with
              | some (_, symbols) => symbols.all listed.contains
              | none => false
            | _ => false
          let (usedClauses, finalElse, optInner?) ← match elseBody?, exhaustive, clauses.getLast?, hint with
            | some body, _, _, _ => pure (clauses, body, none)
            | none, true, some (_, lastBody), _ => pure (clauses.dropLast, lastBody, none)
            | none, false, _, some (.option inner) => pure (clauses, [.expr pos (.nil pos)], some inner)
            | none, _, _, _ => failAt pos "`case` without `else` evaluates to nil when no clause matches"
          if let some inner := optInner? then
            let caseLocals := match bindings with
              | [.assign _ bName _] => (bName, subjectValue.ty) :: locals
              | _ => locals
            let branchOuter := caseLocals.map (·.1)
            let mut acc : Elaborated := optionNone inner
            for (values, body) in usedClauses.reverse do
              let cond ← elabExprFuel fuel' caseLocals branchOuter false none (valuesMatch values)
              let c ← truthy pos "when condition" cond
              let b ← elabBodyFuel fuel' caseLocals branchOuter tail (some (.option inner)) body
              let lifted ← if b.ty == inner then pure (optionSome b)
                else if b.ty == .option inner then pure b
                else do
                  expectTy pos "branch of `case`" (.option inner) b.ty
                  pure b
              acc := boolCases c lifted acc
            match bindings with
            | [.assign _ bName _] =>
              pure { ty := acc.ty, core := .letE bName subjectValue.core acc.core, ruby := .letE bName subjectValue.ruby acc.ruby }
            | _ => pure acc
          else
            let chain := usedClauses.foldr (fun (values, body) (acc : List RbStmt) =>
              [RbStmt.expr pos (RbExpr.ifE pos (valuesMatch values) body (some acc))]) finalElse
            elabBodyFuel fuel' locals outerNames tail hint (bindings ++ chain)

  private def elabCallFuel (fuel : Nat) (locals : List (String × Ty)) (outerNames : List String)
      (pos : SourcePos) (receiver : Option RbExpr) (name : String) (args : List RbExpr) :
      ElabM Elaborated := do
    match fuel with
    | 0 => failAt pos "Ruby elaboration depth limit exceeded"
    | fuel' + 1 =>
      let context ← read
      match receiver with
      | none =>
        if name == "new" && context.isClass then
          -- In a class method, `new(...)` constructs the current class, like `ClassName.new(...)`.
          elabCallFuel fuel' locals outerNames pos (some (.constRef pos context.container)) name args
        else elabReceiverlessFuel fuel' locals outerNames pos name args
      | some (.constRef _ constName) =>
        if constName == "self" then
          if locals.lookup "self" |>.isSome then
            elabCallFuel fuel' locals outerNames pos (some (.var pos "self")) name args
          else elabReceiverlessFuel fuel' locals outerNames pos name args
        else if constName == "Prod" && name == "new" then
          let [fstExpr, sndExpr] := args | failAt pos "internal product construction takes exactly two fields"
          let fst ← elabExprFuel fuel' locals outerNames false none fstExpr
          let snd ← elabExprFuel fuel' locals outerNames false none sndExpr
          return {
            ty := .prod fst.ty snd.ty
            core := .ctor "Prod" "Prod.mk" [fst.core, snd.core]
            ruby := .ctor "Prod" "Prod.mk" [fst.ruby, snd.ruby]
          }
        else if name == "none" && args.isEmpty && context.tables.records.any (·.1 == constName) then
          -- `Model.none`: the empty relation of that model's rows.
          pure (listNil (.adt constName))
        else if name == "new" then
          let some fields := context.tables.records.lookup constName
            | failAt pos s!"`{constName}.new` is only supported for a class declared in the RBS with attr_readers"
          let some constructor := context.allConstructors.lookup constName
            | failAt pos s!"`{constName}.new` cannot be modelled because the Ruby class source was not imported"
          let fieldArguments ← match constructor with
            | .default => do
              unless fields.isEmpty && args.isEmpty do
                failAt pos s!"`{constName}.new` does not match Ruby's default `initialize`: it accepts no arguments and initializes no RBS fields"
              pure []
            | .unsupported =>
              failAt pos s!"`{constName}.new` has an `initialize` body that is not a direct one-to-one field assignment; extract or simplify the constructor before importing it"
            | .fieldAssignments parameters assignments => do
              unless parameters.length == args.length do
                failAt pos s!"`{constName}.new` passes {args.length} argument(s), but Ruby `initialize` requires {parameters.length}"
              unless assignments.length == fields.length &&
                  assignments.all (fun (fieldName, parameter) =>
                    fields.any (fun field => s!"@{field.1}" == fieldName) && parameters.contains parameter) do
                failAt pos s!"`{constName}.initialize` does not assign every RBS field exactly once"
              fields.mapM fun (fieldName, fieldTy) => do
                let some parameter := assignments.lookup s!"@{fieldName}"
                  | failAt pos s!"`{constName}.initialize` does not assign RBS field `{fieldName}`"
                let some argument := (parameters.zip args).lookup parameter
                  | failAt pos s!"`{constName}.initialize` does not initialize `{fieldName}` from a positional parameter"
                let value ← elabExprFuel fuel' locals outerNames false (some fieldTy) argument
                expectTy argument.pos s!"`{constName}.new` argument for `{fieldName}`" fieldTy value.ty
                pure value
          let mut values : List Elaborated := []
          for value in fieldArguments do
            values := values ++ [value]
          pure { ty := .adt constName
                 core := .ctor constName s!"{constName}.mk" (values.map (·.core))
                 ruby := .ctor constName s!"{constName}.mk" (values.map (·.ruby)) }
        else if constName == context.container then
          elabReceiverlessFuel fuel' (locals.filter (·.1 != "self")) outerNames pos name args
        else if let some otherMethods := context.allMethods.lookup constName then
          match (otherMethods.lookup name).filter (!·.isInstance) with
          | some info => finishCallFuel fuel' locals outerNames pos name info none args
          | none => failAt pos s!"`{constName}` has no imported `def self.{name}`"
        else if let some constEntry := resolveConstant? context constName then
          match constEntry with
          | .ok constExpr => elabCallFuel fuel' locals outerNames pos (some constExpr) name args
          | .error msg => throw msg
        else
          failAt pos s!"calls on `{constName}` are not supported; only methods of the imported modules and classes can be called"
      | some (.range _ lo hi excludeEnd) =>
        if name == "freeze" && args.isEmpty then
          failAt pos "range literals cannot be returned directly as values"
        unless (name == "cover?" || name == "include?" || name == "exclude?") && args.length == 1 do
          failAt pos s!"unsupported method `{name}` on a range (supported: `cover?`, `include?`, `exclude?` with one Integer argument)"
        let [candidate] := args | failAt pos "internal error"
        let (loRef, loBind) := bindOnce pos "rlo" lo
        let (hiRef, hiBind) := bindOnce pos "rhi" hi
        let (candRef, candBind) := bindOnce pos "rval" candidate
        let loCheck := RbExpr.call pos (some loRef) "<=" [candRef]
        let hiCheck := RbExpr.call pos (some candRef) (if excludeEnd then "<" else "<=") [hiRef]
        let loElab ← elabExprFuel fuel' locals outerNames false none lo
        let hiElab ← elabExprFuel fuel' locals outerNames false none hi
        let candElab ← elabExprFuel fuel' locals outerNames false none candidate
        expectTy lo.pos "range lower bound" .int loElab.ty
        expectTy hi.pos "range upper bound" .int hiElab.ty
        expectTy candidate.pos s!"argument of `{name}`" .int candElab.ty
        let inside := RbExpr.and pos loCheck hiCheck
        let testExpr := if name == "exclude?" then RbExpr.call pos (some inside) "!" [] else inside
        elabBodyFuel fuel' locals outerNames false none (loBind ++ hiBind ++ candBind ++ [.expr pos testExpr])
      | some (.call _ (some inner@(.range ..)) "freeze" []) =>
        elabCallFuel fuel' locals outerNames pos (some inner) name args
      -- `[a, b].max` / `.min`, and `[x, y].include?(z)`, which is `z == x || z == y`.
      | some (.array arrayPos elements) =>
        match elements, name, args with
        | [first, second], "max", [] | [first, second], "min", [] =>
          let comparison : BinaryOp := if name == "max" then .lt else .gt
          let (firstRef, firstBinding) := bindOnce pos s!"{name}_lhs" first
          let (secondRef, secondBinding) := bindOnce pos s!"{name}_rhs" second
          let choose := RbExpr.call pos (some firstRef) comparison.token [secondRef]
          elabBodyFuel fuel' locals outerNames false none
            (firstBinding ++ secondBinding ++
              [.expr pos (.ifE pos choose [.expr pos secondRef] (some [.expr pos firstRef]))])
        | first :: rest, "include?", [candidate] | first :: rest, "exclude?", [candidate] =>
          let (candidateRef, binding) := bindOnce pos "include" candidate
          let test (element : RbExpr) := RbExpr.call element.pos (some candidateRef) "==" [element]
          let chain := rest.foldl (fun acc element => RbExpr.or arrayPos acc (test element)) (test first)
          let resExpr := if name == "exclude?" then RbExpr.call pos (some chain) "!" [] else chain
          elabBodyFuel fuel' locals outerNames false none (binding ++ [.expr pos resExpr])
        | _, _, _ =>
          failAt pos s!"unsupported method `{name}` on an array literal (supported: `include?`/`exclude?` with one argument, `max` and `min` of two elements)"
      | some receiverExpr =>
        if name == "gsub" then
          match args with
          | [.regexp regexPos pattern, .str _ replacement] =>
            unless replacement.isEmpty do
              failAt regexPos "`gsub` only supports an empty replacement for an end-anchored literal pattern"
            let r ← elabExprFuel fuel' locals outerNames false none receiverExpr
            expectTy receiverExpr.pos "receiver of `gsub`" .string r.ty
            let some suffix := literalRegexSuffix pattern
              | failAt regexPos "`gsub` only supports a literal pattern ending in `\\z`"
            return { ty := .string
                     core := .prim .strDeleteSuffix [r.core, .lit (.string suffix)]
                     ruby := .prim .strDeleteSuffix [r.ruby, .lit (.str suffix)] }
          | _ => pure ()
        -- Predicates are comparisons with zero.
        let zeroPredicate? : Option BinaryOp :=
          match name with
          | "zero?" => some .eq
          | "positive?" => some .gt
          | "negative?" => some .lt
          | _ => none
        if let some op := zeroPredicate? then
          unless args.isEmpty do failAt pos s!"`{name}` takes no arguments"
          return ← elabCallFuel fuel' locals outerNames pos (some receiverExpr) op.token [.int pos 0]
        let r ← elabExprFuel fuel' locals outerNames false none receiverExpr
        if let some parityOp := IntParityOp.ofName? name then
          unless args.isEmpty do failAt pos s!"`{name}` takes no arguments"
          expectTy receiverExpr.pos s!"receiver of `{name}`" .int r.ty
          return { ty := .bool, core := leanIntParity parityOp r.core, ruby := rubyIntParity parityOp r.ruby }
        if name == "freeze" && args.isEmpty then
          return r
        if name == "to_s" && (r.ty == .string || (ToStrOp.ofTy? r.ty).isSome) then
          unless args.isEmpty do failAt pos "`to_s` takes no arguments"
          if r.ty == .string then
            return r
          if let some op := ToStrOp.ofTy? r.ty then
            return { ty := .string, core := .prim op.leanPrim [r.core], ruby := .prim op.rubyPrim [r.ruby] }
        if r.ty == .int && name == "between?" then
          let [loExpr, hiExpr] := args | failAt pos "`between?` takes two Integer arguments"
          let (recvRef, recvBind) := bindOnce pos "bet_v" receiverExpr
          let (loRef, loBind) := bindOnce pos "bet_lo" loExpr
          let (hiRef, hiBind) := bindOnce pos "bet_hi" hiExpr
          let loElab ← elabExprFuel fuel' locals outerNames false none loExpr
          let hiElab ← elabExprFuel fuel' locals outerNames false none hiExpr
          expectTy loExpr.pos "lower bound of `between?`" .int loElab.ty
          expectTy hiExpr.pos "upper bound of `between?`" .int hiElab.ty
          let loCheck := RbExpr.call pos (some loRef) "<=" [recvRef]
          let hiCheck := RbExpr.call pos (some recvRef) "<=" [hiRef]
          return ← elabBodyFuel fuel' locals outerNames false none (recvBind ++ loBind ++ hiBind ++ [.expr pos (.and pos loCheck hiCheck)])
        if r.ty == .string then
          if name == "empty?" then
            unless args.isEmpty do failAt pos "`empty?` takes no arguments"
            return { ty := .bool
                     core := .prim .intEq [.prim .intOfNat [.prim .strLen [r.core]], .lit (.int 0)]
                     ruby := .prim .eq [.prim .identity [.prim .strLen [r.ruby]], .lit (.int 0)] }
          if let some predOp := StringPredOp.ofName? name then
            match predOp with
            | .contains =>
              let [arg] := args | failAt pos "`include?` on String takes one String argument"
              let a ← elabExprFuel fuel' locals outerNames false none arg
              expectTy arg.pos "argument of `include?`" .string a.ty
              return { ty := .bool, core := .prim predOp.leanPrim [r.core, a.core], ruby := .prim predOp.rubyPrim [r.ruby, a.ruby] }
            | .startsWith | .endsWith =>
              if args.isEmpty then failAt pos s!"`{name}` takes at least one String argument"
              let elabArgs ← args.mapM fun arg => do
                let a ← elabExprFuel fuel' locals outerNames false none arg
                expectTy arg.pos s!"argument of `{name}`" .string a.ty
                pure a
              match elabArgs with
              | [single] =>
                return { ty := .bool, core := .prim predOp.leanPrim [r.core, single.core], ruby := .prim predOp.rubyPrim [r.ruby, single.ruby] }
              | _ =>
                let recvVar := mkVar "__str_recv" .string
                let tests := elabArgs.map fun a =>
                  ({ ty := .bool, core := .prim predOp.leanPrim [recvVar.core, a.core], ruby := .prim predOp.rubyPrim [recvVar.ruby, a.ruby] } : Elaborated)
                let combined := match tests.reverse with
                  | last :: rest => rest.foldl (fun acc t => boolCases t (mkBool true) acc) last
                  | [] => mkBool false
                return { ty := .bool, core := .letE "__str_recv" r.core combined.core, ruby := .letE "__str_recv" r.ruby combined.ruby }
        if let .list element := r.ty then
          return ← elabListMethodFuel fuel' locals outerNames pos r element name args
        -- `==` and `!=` work on every comparable type, including enums and nullable values.
        if name == "==" || name == "!=" then
          let [argument] := args | failAt pos s!"operator `{name}` takes exactly one operand"
          if let .nil _ := argument then
            unless (match r.ty with | .option _ => true | _ => false) do
              failAt pos s!"`{name} nil` on {tyName r.ty}, which the RBS says is never nil (it would always be {name == "!="})"
          let a ← elabExprFuel fuel' locals outerNames false (some r.ty) argument
          let equal ← equalElab pos r a
          return (if name == "==" then equal else boolNot equal)
        if name == "nil?" then
          unless args.isEmpty do failAt pos "`nil?` takes no arguments"
          let .option _ := r.ty
            | failAt pos s!"`nil?` on {tyName r.ty}, which the RBS says is never nil (it would always be false)"
          return isNone r
        if name == "present?" || name == "blank?" then
          unless args.isEmpty do failAt pos s!"`{name}` takes no arguments"
          let isPresent : Elaborated ← match r.ty with
            | .option .bool => failAt pos "`present?` on a nullable bool is false for `false`, unlike a nil check; use `.nil?`"
            | .option .string =>
              let value := mkVar "__present_string" .string
              let blank := { ty := .bool, core := .prim .strBlank [value.core], ruby := .prim .strBlank [value.ruby] }
              pure (casesOn r [
                ("Option.none", [], mkBool false),
                ("Option.some", ["__present_string"], boolNot blank)
              ] none .bool)
            | .option (.list element) =>
              let items := mkVar "__present_items" (.list element)
              pure (casesOn r [("Option.some", ["__present_items"], boolNot (isEmptyList items))]
                (some (mkBool false)) .bool)
            | .string =>
              let blank := { ty := .bool, core := .prim .strBlank [r.core], ruby := .prim .strBlank [r.ruby] }
              pure (boolNot blank)
            | .option _ => pure (boolNot (isNone r))
            | .adt _ => pure (mkBool true)
            | ty => failAt pos s!"`{name}` on {tyName ty} tests emptiness in Rails, which the subset does not model"
          return (if name == "present?" then isPresent else boolNot isPresent)
        -- `x.presence` is `x` when present and nil otherwise; for a record that is `x` itself.
        if name == "presence" then
          unless args.isEmpty do failAt pos "`presence` takes no arguments"
          match r.ty with
          | .option (.adt _) | .adt _ => return r
          | .string =>
            let blank := { ty := .bool, core := .prim .strBlank [r.core], ruby := .prim .strBlank [r.ruby] }
            return boolCases blank (optionNone .string) (optionSome r)
          | ty => failAt pos s!"`presence` on {tyName ty} tests emptiness in Rails, which the subset does not model (supported on records and nullable records)"
        -- An enum attribute is stored as a String and read as a symbol; the RBS declares the enum type, so
        -- `to_sym` is the identity on it.
        if name == "to_sym" then
          unless args.isEmpty do failAt pos "`to_sym` takes no arguments"
          match r.ty with
          | .adt enumName =>
            if (← read).tables.enums.any (·.1 == enumName) then return r
            else failAt pos s!"`to_sym` on {tyName r.ty} is not supported (only on enum-typed attributes)"
          | ty => failAt pos s!"`to_sym` on {tyName ty} is not supported (declare the attribute with an enum type in the RBS)"
        if name == "!" then
          unless args.isEmpty do failAt pos "`!` takes no operand"
          return boolNot (← truthy pos "operand of `!`" r)
        if let .adt recordName := r.ty then
          if recordName == "RubyDateValue" && name == "between?" then
            let [lowerExpr, upperExpr] := args | failAt pos "Date `between?` takes exactly two bounds"
            let lower ← elabExprFuel fuel' locals outerNames false (some r.ty) lowerExpr
            let upper ← elabExprFuel fuel' locals outerNames false (some r.ty) upperExpr
            expectTy lowerExpr.pos "lower bound of Date `between?`" r.ty lower.ty
            expectTy upperExpr.pos "upper bound of Date `between?`" r.ty upper.ty
            let coreField (value : Elaborated) (index : Nat) : Expr := .proj index value.core
            let rubyField (value : Elaborated) (index : Nat) : RExpr := .proj index value.ruby
            let lowerLeft : Elaborated := {
              ty := .int
              core := .prim .intMul [coreField lower 0, coreField r 1]
              ruby := .prim .mul [rubyField lower 0, rubyField r 1]
            }
            let lowerRight : Elaborated := {
              ty := .int
              core := .prim .intMul [coreField r 0, coreField lower 1]
              ruby := .prim .mul [rubyField r 0, rubyField lower 1]
            }
            let upperLeft : Elaborated := {
              ty := .int
              core := .prim .intMul [coreField r 0, coreField upper 1]
              ruby := .prim .mul [rubyField r 0, rubyField upper 1]
            }
            let upperRight : Elaborated := {
              ty := .int
              core := .prim .intMul [coreField upper 0, coreField r 1]
              ruby := .prim .mul [rubyField upper 0, rubyField r 1]
            }
            let some leanPlan := leanBinary? .le .int
              | failAt pos "internal error: missing Integer comparison for Date `between?`"
            let some rubyPlan := rubyBinary? .le .int
              | failAt pos "internal error: missing Ruby Integer comparison for Date `between?`"
            let compare (left right : Elaborated) : Elaborated := {
              ty := .bool
              core := leanPlan.build (fun p xs => .prim p xs) (fun e => .prim .boolNot [e]) left.core right.core
              ruby := rubyPlan.build (fun p xs => .prim p xs) (fun e => .prim .boolNot [e]) left.ruby right.ruby
            }
            return boolCases (compare lowerLeft lowerRight) (compare upperLeft upperRight) (mkBool false)
          if recordName == "RubyDateValue" && ["+", "-"].contains name then
            let [argument] := args | failAt pos s!"Date arithmetic `{name}` takes exactly one operand"
            let days ← elabExprFuel fuel' locals outerNames false (some .int) argument
            expectTy argument.pos s!"right operand of Date `{name}`" .int days.ty
            let numerator (value : Elaborated) : Expr := .proj 0 value.core
            let denominator (value : Elaborated) : Expr := .proj 1 value.core
            let rubyNumerator (value : Elaborated) : RExpr := .proj 0 value.ruby
            let rubyDenominator (value : Elaborated) : RExpr := .proj 1 value.ruby
            let coreDelta : Expr := .prim .intMul [days.core, denominator r]
            let rubyDelta : RExpr := .prim .mul [days.ruby, rubyDenominator r]
            let coreNumerator : Expr := .prim (if name == "+" then .intAdd else .intSub) [numerator r, coreDelta]
            let rubyNumeratorResult : RExpr := .prim (if name == "+" then .add else .sub) [rubyNumerator r, rubyDelta]
            return {
              ty := .adt recordName
              core := .ctor recordName s!"{recordName}.mk" [coreNumerator, denominator r]
              ruby := .ctor recordName s!"{recordName}.mk" [rubyNumeratorResult, rubyDenominator r]
            }
          if recordName == "RubyDateValue" && ["tomorrow", "yesterday"].contains name then
            unless args.isEmpty do failAt pos s!"Date `{name}` takes no arguments"
            let offset := { ty := .int, core := .lit (.int 1), ruby := .lit (.int 1) : Elaborated }
            let numerator : Expr := .proj 0 r.core
            let denominator : Expr := .proj 1 r.core
            let rubyNumerator : RExpr := .proj 0 r.ruby
            let rubyDenominator : RExpr := .proj 1 r.ruby
            let coreDelta : Expr := .prim .intMul [offset.core, denominator]
            let rubyDelta : RExpr := .prim .mul [offset.ruby, rubyDenominator]
            let coreNumerator : Expr := .prim (if name == "tomorrow" then .intAdd else .intSub) [numerator, coreDelta]
            let rubyNumeratorResult : RExpr := .prim (if name == "tomorrow" then .add else .sub) [rubyNumerator, rubyDelta]
            return {
              ty := .adt recordName
              core := .ctor recordName s!"{recordName}.mk" [coreNumerator, denominator]
              ruby := .ctor recordName s!"{recordName}.mk" [rubyNumeratorResult, rubyDenominator]
            }
          if recordName == "RubyDateValue" && ["<", "<=", ">", ">="].contains name then
            let [argument] := args | failAt pos s!"Date operator `{name}` takes exactly one operand"
            let other ← elabExprFuel fuel' locals outerNames false none argument
            expectTy argument.pos s!"right operand of Date `{name}`" (.adt recordName) other.ty
            let toInt (value : Elaborated) (index : Nat) : Expr := .proj index value.core
            let toRubyInt (value : Elaborated) (index : Nat) : RExpr := .proj index value.ruby
            let leftCross : Elaborated := {
              ty := .int
              core := .prim .intMul [toInt r 0, toInt other 1]
              ruby := .prim .mul [toRubyInt r 0, toRubyInt other 1]
            }
            let rightCross : Elaborated := {
              ty := .int
              core := .prim .intMul [toInt other 0, toInt r 1]
              ruby := .prim .mul [toRubyInt other 0, toRubyInt r 1]
            }
            let (op, left, right) : BinaryOp × Elaborated × Elaborated := match name with
              | "<" => (.lt, leftCross, rightCross)
              | "<=" => (.le, leftCross, rightCross)
              | ">" => (.lt, rightCross, leftCross)
              | _ => (.le, rightCross, leftCross)
            let some leanPlan := leanBinary? op .int
              | failAt pos "internal error: missing Integer comparison for Date"
            let some rubyPlan := rubyBinary? op .int
              | failAt pos "internal error: missing Ruby Integer comparison for Date"
            let result : Elaborated := {
              ty := .bool
              core := leanPlan.build (fun p xs => .prim p xs) (fun e => .prim .boolNot [e]) left.core right.core
              ruby := rubyPlan.build (fun p xs => .prim p xs) (fun e => .prim .boolNot [e]) left.ruby right.ruby
            }
            return result
          else
            return ← elabRecordMemberFuel fuel' locals outerNames pos r recordName name args
        if let some op := BinaryOp.ofToken? name then
          let [argument] := args | failAt pos s!"operator `{name}` takes exactly one operand"
          let a ← elabExprFuel fuel' locals outerNames false none argument
          expectTy argument.pos s!"right operand of `{name}`" r.ty a.ty
          let some leanPlan := leanBinary? op r.ty
            | failAt pos s!"operator `{name}` is not supported on {tyName r.ty}"
          let some rubyPlan := rubyBinary? op r.ty
            | failAt pos s!"internal error: no Ruby reading of `{name}` on {tyName r.ty}"
          pure { ty := op.resultTy r.ty
                 core := leanPlan.build (fun p args => .prim p args) (fun e => .prim .boolNot [e]) r.core a.core
                 ruby := rubyPlan.build (fun p args => .prim p args) (fun e => .prim .boolNot [e]) r.ruby a.ruby }
        else if let some op := DivisionOp.ofToken? name then
          let [argument] := args | failAt pos s!"operator `{name}` takes exactly one operand"
          expectTy receiverExpr.pos s!"left operand of `{name}`" .int r.ty
          match argument with
          | .int _ divisor =>
            if divisor > 0 then
              pure { ty := .int
                     core := .prim op.leanPrim [r.core, .lit (.int divisor)]
                     ruby := .prim op.rubyPrim [r.ruby, .lit (.int divisor)] }
            else
              failAt argument.pos s!"the divisor of `{name}` must be a positive literal (Ruby floors toward negative infinity, Lean's `/` is Euclidean, and they differ for negative divisors)"
          | _ =>
            failAt argument.pos s!"the divisor of `{name}` must be a positive integer literal: Ruby raises ZeroDivisionError for 0 where Lean returns 0, so a variable divisor cannot be translated exactly"
        else if let some op := UnaryOp.ofName? name then
          unless args.isEmpty do failAt pos s!"`{name}` takes no arguments"
          let (operandTy, resultTy) := op.signature
          expectTy receiverExpr.pos s!"receiver of `{name}`" operandTy r.ty
          pure { ty := resultTy, core := leanUnary op r.core, ruby := rubyUnary op r.ruby }
        else
          failAt pos s!"unsupported method `{name}` on {tyName r.ty}"

  /-- Methods of an `Array[T]` without a block. -/
  private def elabListMethodFuel (fuel : Nat) (locals : List (String × Ty)) (outerNames : List String)
      (pos : SourcePos) (list : Elaborated) (element : Ty) (name : String) (args : List RbExpr) :
      ElabM Elaborated := do
    match fuel with
    | 0 => failAt pos "Ruby elaboration depth limit exceeded"
    | fuel' + 1 =>
      let context ← read
      let noArguments : ElabM Unit := unless args.isEmpty do failAt pos s!"`{name}` takes no arguments"
      match name with
      | "empty?" | "blank?" => noArguments; pure (isEmptyList list)
      | "present?" => noArguments; pure (boolNot (isEmptyList list))
      | "any?" | "none?" =>
        noArguments
        match element with
        | .bool | .option _ =>
          elabBlockOnListFuel fuel' locals pos list name "__truthy_item" [.expr pos (.var pos "__truthy_item")]
        | _ =>
          let empty := isEmptyList list
          pure (if name == "none?" then empty else boolNot empty)
      | "size" | "length" | "count" => noArguments; pure (listLength list)
      | "reverse" =>
        noArguments
        pure { ty := list.ty, core := .prim ListUnaryOp.reverse.leanPrim [list.core],
               ruby := .prim ListUnaryOp.reverse.rubyPrim [list.ruby] }
      | "join" =>
        expectTy pos "elements of `join`" .string element
        let sep : Elaborated ← match args with
          | [] => pure { ty := .string, core := .lit (.string ""), ruby := .lit (.str "") }
          | [sepExpr] =>
            let s ← elabExprFuel fuel' locals outerNames false (some .string) sepExpr
            expectTy sepExpr.pos "separator of `join`" .string s.ty
            pure s
          | _ => failAt pos "`join` takes at most one String argument"
        let helperName := s!"{context.container}.__join_{pos.line}_{pos.column}"
        let restVar := mkVar "__rest" list.ty
        let headVar := mkVar "__head" .string
        let sepVar := mkVar "__sep" .string
        let recCall : Elaborated :=
          { ty := .string, core := .call helperName [restVar.core, sepVar.core],
            ruby := .call helperName [restVar.ruby, sepVar.ruby] }
        let joinedTail : Elaborated :=
          { ty := .string
            core := .prim .strAppend [headVar.core, .prim .strAppend [sepVar.core, recCall.core]]
            ruby := .prim .strAppend [headVar.ruby, .prim .strAppend [sepVar.ruby, recCall.ruby]] }
        let nonEmpty := casesOn restVar [("List.nil", [], headVar), ("List.cons", ["__h2", "__t2"], joinedTail)] none .string
        let helperBody := casesOn (mkVar "__xs" list.ty)
          [("List.nil", [], { ty := .string, core := .lit (.string ""), ruby := .lit (.str "") }),
           ("List.cons", ["__head", "__rest"], nonEmpty)] none .string
        let helperParams : List Param := [⟨"__xs", list.ty⟩, ⟨"__sep", .string⟩]
        modify fun state =>
          if state.helpers.any (·.1.name == helperName) then state
          else { state with helpers := state.helpers ++ [(
            { name := helperName, params := helperParams, retTy := .string, body := helperBody.core },
            { name := helperName, params := helperParams, retTy := .string, body := helperBody.ruby })] }
        pure { ty := .string, core := .call helperName [list.core, sep.core], ruby := .call helperName [list.ruby, sep.ruby] }
      | "first" =>
        noArguments
        let (inner, firstValue) := match element with
          | .option inner => (inner, mkVar "__head" element)
          | _ => (element, optionSome (mkVar "__head" element))
        pure (casesOn list [("List.nil", [], optionNone inner),
          ("List.cons", ["__head", "__tail"], firstValue)] none (.option inner))
      | "last" =>
        noArguments
        let retTy := match element with | .option _ => element | _ => .option element
        let helperName := s!"{context.container}.__last_{pos.line}_{pos.column}"
        let restVar := mkVar "__rest" list.ty
        let headVar := mkVar "__head" element
        let lastVal := match element with | .option _ => headVar | _ => optionSome headVar
        let recCall : Elaborated :=
          { ty := retTy, core := .call helperName [restVar.core], ruby := .call helperName [restVar.ruby] }
        let inner := casesOn restVar [("List.nil", [], lastVal), ("List.cons", ["__h2", "__t2"], recCall)] none retTy
        let helperBody := casesOn (mkVar "__xs" list.ty)
          [("List.nil", [], match retTy with | .option innerTy => optionNone innerTy | _ => optionNone element),
           ("List.cons", ["__head", "__rest"], inner)] none retTy
        let helperParams : List Param := [⟨"__xs", list.ty⟩]
        modify fun state =>
          if state.helpers.any (·.1.name == helperName) then state
          else { state with helpers := state.helpers ++ [(
            { name := helperName, params := helperParams, retTy, body := helperBody.core },
            { name := helperName, params := helperParams, retTy, body := helperBody.ruby })] }
        pure { ty := retTy, core := .call helperName [list.core], ruby := .call helperName [list.ruby] }
      | "grep" =>
        match args with
        | [.constRef _ "String"] =>
          match element with
          | .option .string => elabListMethodFuel fuel' locals outerNames pos list element "compact" []
          | .string => pure list
          | _ => failAt pos s!"`grep(String)` is supported for String and nullable String arrays, found {tyName list.ty}"
        | _ => failAt pos "`grep` is supported only as `grep(String)` on String arrays"
      | "compact" =>
        noArguments
        match element with
        | .option inner =>
          let helperName := s!"{context.container}.__compact_{pos.line}_{pos.column}"
          let retTy := .list inner
          let restVar := mkVar "__rest" list.ty
          let recCall : Elaborated :=
            { ty := retTy, core := .call helperName [restVar.core], ruby := .call helperName [restVar.ruby] }
          let consCase := casesOn (mkVar "__head" element)
            [("Option.none", [], recCall),
             ("Option.some", ["__v"], listCons (mkVar "__v" inner) recCall)] none retTy
          let helperBody := casesOn (mkVar "__xs" list.ty)
            [("List.nil", [], listNil inner), ("List.cons", ["__head", "__rest"], consCase)] none retTy
          let helperParams : List Param := [⟨"__xs", list.ty⟩]
          modify fun state =>
            if state.helpers.any (·.1.name == helperName) then state
            else { state with helpers := state.helpers ++ [(
              { name := helperName, params := helperParams, retTy, body := helperBody.core },
              { name := helperName, params := helperParams, retTy, body := helperBody.ruby })] }
          pure { ty := retTy, core := .call helperName [list.core], ruby := .call helperName [list.ruby] }
        | _ => pure list
      | "sort" =>
        noArguments
        unless element == .adt "RubyDateValue" do
          failAt pos s!"`sort` is supported for Date arrays, found {tyName list.ty}"
        let insertName := s!"{context.container}.__date_insert_{pos.line}_{pos.column}"
        let sortName := s!"{context.container}.__date_sort_{pos.line}_{pos.column}"
        let date := mkVar "__date" element
        let dates := mkVar "__dates" list.ty
        let head := mkVar "__head" element
        let tail := mkVar "__tail" list.ty
        let leftNumerator : Expr := .proj 0 date.core
        let leftDenominator : Expr := .proj 1 date.core
        let rightNumerator : Expr := .proj 0 head.core
        let rightDenominator : Expr := .proj 1 head.core
        let leftNumeratorRuby : RExpr := .proj 0 date.ruby
        let leftDenominatorRuby : RExpr := .proj 1 date.ruby
        let rightNumeratorRuby : RExpr := .proj 0 head.ruby
        let rightDenominatorRuby : RExpr := .proj 1 head.ruby
        let leftCross : Elaborated := {
          ty := .int
          core := .prim .intMul [leftNumerator, rightDenominator]
          ruby := .prim .mul [leftNumeratorRuby, rightDenominatorRuby]
        }
        let rightCross : Elaborated := {
          ty := .int
          core := .prim .intMul [rightNumerator, leftDenominator]
          ruby := .prim .mul [rightNumeratorRuby, leftDenominatorRuby]
        }
        let some leanPlan := leanBinary? .le .int
          | failAt pos "internal error: missing Integer comparison for Date sort"
        let some rubyPlan := rubyBinary? .le .int
          | failAt pos "internal error: missing Ruby Integer comparison for Date sort"
        let dateLe : Elaborated := {
          ty := .bool
          core := leanPlan.build (fun p xs => .prim p xs) (fun e => .prim .boolNot [e]) leftCross.core rightCross.core
          ruby := rubyPlan.build (fun p xs => .prim p xs) (fun e => .prim .boolNot [e]) leftCross.ruby rightCross.ruby
        }
        let insertCall : Elaborated := {
          ty := list.ty
          core := .call insertName [date.core, tail.core]
          ruby := .call insertName [date.ruby, tail.ruby]
        }
        let insertBody := casesOn dates [
          ("List.nil", [], listCons date (listNil element)),
          ("List.cons", ["__head", "__tail"],
            boolCases dateLe (listCons date dates) (listCons head insertCall))
        ] none list.ty
        let insertParams : List Param := [⟨"__date", element⟩, ⟨"__dates", list.ty⟩]
        let sortedTail : Elaborated := {
          ty := list.ty
          core := .call sortName [tail.core]
          ruby := .call sortName [tail.ruby]
        }
        let sortInsert : Elaborated := {
          ty := list.ty
          core := .call insertName [head.core, sortedTail.core]
          ruby := .call insertName [head.ruby, sortedTail.ruby]
        }
        let sortBody := casesOn (mkVar "__dates" list.ty) [
          ("List.nil", [], listNil element),
          ("List.cons", ["__head", "__tail"], sortInsert)
        ] none list.ty
        let sortParams : List Param := [⟨"__dates", list.ty⟩]
        modify fun state =>
          let withInsert := if state.helpers.any (·.1.name == insertName) then state else
            { state with helpers := state.helpers ++ [(
              { name := insertName, params := insertParams, retTy := list.ty, body := insertBody.core },
              { name := insertName, params := insertParams, retTy := list.ty, body := insertBody.ruby })] }
          if withInsert.helpers.any (·.1.name == sortName) then withInsert else
            { withInsert with helpers := withInsert.helpers ++ [(
              { name := sortName, params := sortParams, retTy := list.ty, body := sortBody.core },
              { name := sortName, params := sortParams, retTy := list.ty, body := sortBody.ruby })] }
        pure { ty := list.ty, core := .call sortName [list.core], ruby := .call sortName [list.ruby] }
      | "compact_blank" =>
        noArguments
        match element with
        | .string | .option .string =>
          let helperName := s!"{context.container}.__compact_blank_{pos.line}_{pos.column}"
          let retTy := .list .string
          let restVar := mkVar "__rest" list.ty
          let recCall : Elaborated :=
            { ty := retTy, core := .call helperName [restVar.core], ruby := .call helperName [restVar.ruby] }
          let head := mkVar "__head" element
          let appendNonBlank (value : Elaborated) : Elaborated :=
            let blank : Elaborated :=
              { ty := .bool, core := .prim .strBlank [value.core], ruby := .prim .strBlank [value.ruby] }
            boolCases blank recCall (listCons value recCall)
          let consCase := match element with
            | .string => appendNonBlank head
            | .option .string =>
              casesOn head [
                ("Option.none", [], recCall),
                ("Option.some", ["__value"], appendNonBlank (mkVar "__value" .string))
              ] none retTy
            | _ => recCall
          let helperBody := casesOn (mkVar "__xs" list.ty)
            [("List.nil", [], listNil .string), ("List.cons", ["__head", "__rest"], consCase)] none retTy
          let helperParams : List Param := [⟨"__xs", list.ty⟩]
          modify fun state =>
            if state.helpers.any (·.1.name == helperName) then state
            else { state with helpers := state.helpers ++ [(
              { name := helperName, params := helperParams, retTy, body := helperBody.core },
              { name := helperName, params := helperParams, retTy, body := helperBody.ruby })] }
          pure { ty := retTy, core := .call helperName [list.core], ruby := .call helperName [list.ruby] }
        | _ => failAt pos s!"`compact_blank` is supported for String arrays and nullable String arrays, found {tyName list.ty}"
      | "flatten" =>
        noArguments
        match element with
        | .list inner =>
          let retTy := .list inner
          let helperName := s!"{context.container}.__flatten_{pos.line}_{pos.column}"
          let restVar := mkVar "__rest" list.ty
          let headVar := mkVar "__head" element
          let recCall : Elaborated :=
            { ty := retTy, core := .call helperName [restVar.core], ruby := .call helperName [restVar.ruby] }
          let appendHead : Elaborated :=
            { ty := retTy, core := .prim .listAppend [headVar.core, recCall.core], ruby := .prim .arrayConcat [headVar.ruby, recCall.ruby] }
          let helperBody := casesOn (mkVar "__xs" list.ty)
            [("List.nil", [], listNil inner), ("List.cons", ["__head", "__rest"], appendHead)] none retTy
          let helperParams : List Param := [⟨"__xs", list.ty⟩]
          modify fun state =>
            if state.helpers.any (·.1.name == helperName) then state
            else { state with helpers := state.helpers ++ [(
              { name := helperName, params := helperParams, retTy, body := helperBody.core },
              { name := helperName, params := helperParams, retTy, body := helperBody.ruby })] }
          pure { ty := retTy, core := .call helperName [list.core], ruby := .call helperName [list.ruby] }
        | _ => failAt pos s!"`flatten` on {tyName list.ty} is supported for nested arrays `Array[Array[T]]`"
      | "sum" =>
        expectTy pos "elements of `sum`" .int element
        let helperName := s!"{context.container}.__sum_{pos.line}_{pos.column}"
        let restVar := mkVar "__rest" list.ty
        let recCall : Elaborated :=
          { ty := .int, core := .call helperName [restVar.core], ruby := .call helperName [restVar.ruby] }
        let helperBody := casesOn (mkVar "__xs" list.ty)
          [("List.nil", [], intLiteral 0),
           ("List.cons", ["__head", "__rest"], addInts (mkVar "__head" .int) recCall)] none .int
        let helperParams : List Param := [⟨"__xs", list.ty⟩]
        modify fun state =>
          if state.helpers.any (·.1.name == helperName) then state
          else { state with helpers := state.helpers ++ [(
            { name := helperName, params := helperParams, retTy := .int, body := helperBody.core },
            { name := helperName, params := helperParams, retTy := .int, body := helperBody.ruby })] }
        let sumCall : Elaborated := { ty := .int, core := .call helperName [list.core], ruby := .call helperName [list.ruby] }
        match args with
        | [] => pure sumCall
        | [initExpr] =>
          let initVal ← elabExprFuel fuel' locals outerNames false (some .int) initExpr
          expectTy initExpr.pos "initial value of `sum`" .int initVal.ty
          pure (addInts initVal sumCall)
        | _ => failAt pos "`sum` takes at most one argument (initial value)"
      | "uniq" =>
        noArguments
        let _ ← equalElab pos (mkVar "__a" element) (mkVar "__b" element)
        let hasName := s!"{context.container}.__uniq_has_{pos.line}_{pos.column}"
        let uniqName := s!"{context.container}.__uniq_{pos.line}_{pos.column}"
        let seenVar := mkVar "__seen" list.ty
        let xVar := mkVar "__x" element
        let hVar := mkVar "__h" element
        let tVar := mkVar "__t" list.ty
        let same ← equalElab pos hVar xVar
        let hasRec : Elaborated :=
          { ty := .bool, core := .call hasName [tVar.core, xVar.core], ruby := .call hasName [tVar.ruby, xVar.ruby] }
        let hasBody := casesOn seenVar
          [("List.nil", [], mkBool false),
           ("List.cons", ["__h", "__t"], boolCases same (mkBool true) hasRec)] none .bool
        let hasCall : Elaborated :=
          { ty := .bool, core := .call hasName [seenVar.core, hVar.core], ruby := .call hasName [seenVar.ruby, hVar.ruby] }
        let recSkip : Elaborated :=
          { ty := list.ty, core := .call uniqName [tVar.core, seenVar.core], ruby := .call uniqName [tVar.ruby, seenVar.ruby] }
        let pushedSeen := listCons hVar seenVar
        let recKeep : Elaborated :=
          { ty := list.ty, core := .call uniqName [tVar.core, pushedSeen.core], ruby := .call uniqName [tVar.ruby, pushedSeen.ruby] }
        let uniqBody := casesOn (mkVar "__xs" list.ty)
          [("List.nil", [], listNil element),
           ("List.cons", ["__h", "__t"], boolCases hasCall recSkip (listCons hVar recKeep))] none list.ty
        modify fun state =>
          let s1 := if state.helpers.any (·.1.name == hasName) then state else
            { state with helpers := state.helpers ++ [(
              { name := hasName, params := [⟨"__seen", list.ty⟩, ⟨"__x", element⟩], retTy := .bool, body := hasBody.core },
              { name := hasName, params := [⟨"__seen", list.ty⟩, ⟨"__x", element⟩], retTy := .bool, body := hasBody.ruby })] }
          if s1.helpers.any (·.1.name == uniqName) then s1 else
            { s1 with helpers := s1.helpers ++ [(
              { name := uniqName, params := [⟨"__xs", list.ty⟩, ⟨"__seen", list.ty⟩], retTy := list.ty, body := uniqBody.core },
              { name := uniqName, params := [⟨"__xs", list.ty⟩, ⟨"__seen", list.ty⟩], retTy := list.ty, body := uniqBody.ruby })] }
        let emptySeen := listNil element
        pure { ty := list.ty, core := .call uniqName [list.core, emptySeen.core], ruby := .call uniqName [list.ruby, emptySeen.ruby] }
      | "+" =>
        let [argument] := args | failAt pos "`+` takes exactly one operand"
        let other ← elabExprFuel fuel' locals outerNames false (some list.ty) argument
        expectTy argument.pos "right operand of `+`" list.ty other.ty
        pure { ty := list.ty, core := .prim .listAppend [list.core, other.core], ruby := .prim .arrayConcat [list.ruby, other.ruby] }
      -- ActiveRecord relations as lists: `scope.none` has no rows, `scope.all` is every row.
      | "none" =>
        noArguments
        pure (listNil element)
      | "all" =>
        noArguments
        pure list
      -- `scope.joins(:folder)` keeps the rows that have a `folder`; for a record that is never nil that is
      -- every row, so it is accepted only then (a nullable association would need a filter).
      | "joins" | "includes" | "preload" | "eager_load" =>
        let associations ← args.mapM fun
          | .sym _ association => pure association
          | other => failAt other.pos s!"`{name}` takes association names such as `:folder`"
        let context ← read
        for association in associations do
          let probe ← elabExprFuel fuel' (("__element", element) :: locals) [] false none (.call pos (some (.var pos "__element")) association [])
          match probe.ty with
          | .adt record =>
            unless context.tables.records.any (·.1 == record) do
              failAt pos s!"`{name}(:{association})`: `{association}` is not an association (a record) of {tyName element}"
          | .option (.adt record) =>
            -- `eager_load`/`includes`/`preload` do not drop the rows without an association (LEFT JOIN);
            -- `joins` is an INNER JOIN, which would need a filter.
            if name == "joins" then
              failAt pos s!"`joins(:{association})` on a nullable association drops the rows without one; the subset does not model that"
            unless context.tables.records.any (·.1 == record) do
              failAt pos s!"`{name}(:{association})`: `{association}` is not an association (a record) of {tyName element}"
          | .option _ => failAt pos s!"`{name}(:{association})`: `{association}` is not an association (a record) of {tyName element}"
          | _ => failAt pos s!"`{name}(:{association})`: `{association}` is not an association (a record) of {tyName element}"
        pure list
      -- `a.or(b)` is the rows of `a` followed by the rows of `b` that `a` does not already have (SQL's
      -- `WHERE a OR b` returns each row once); rows are compared like records, by `id`.
      | "or" =>
        let [other] := args | failAt pos "`or` takes exactly one relation"
        let rejectDuplicates := RbExpr.blockCall pos other "reject" [] "__duplicate"
          [.expr pos (.call pos (some (.var pos "__first")) "include?" [.var pos "__duplicate"])]
        let union ← elabExprFuel fuel' (("__first", list.ty) :: locals) [] false none
          (.call pos (some (.var pos "__first")) "+" [rejectDuplicates])
        pure { union with core := .letE "__first" list.core union.core, ruby := .letE "__first" list.ruby union.ruby }
      -- `rows.select(:id, :title)` chooses columns; the rows themselves are the same rows.
      | "distinct" | "order" | "reorder" =>
        failAt pos s!"`{name}` changes relation multiplicity or order; the subset does not model it"
      | "select" | "pluck" | "limit" | "readonly" | "unscope" | "extending" =>
        if name == "select" || name == "pluck" then
          for argument in args do
            match argument with
            | .sym .. => pure ()
            | .hash .. => pure ()
            | other => failAt other.pos s!"`{name}` takes column names such as `:id` here"
        if name == "pluck" then failAt pos "`pluck` returns values, not rows; the subset does not model it"
        if name == "limit" then failAt pos "`limit` cuts the rows; the subset does not model it"
        pure list
      -- `rows.presence` is nil for an empty relation and the relation itself otherwise.
      | "presence" =>
        noArguments
        pure (casesOn list [("List.nil", [], optionNone list.ty)] (some (optionSome list)) (.option list.ty))
      | "exists?" | "where" | "find_by" =>
        -- An association or relation is an Array of its rows. `rows.where(id: x)` keeps the rows whose
        -- `id` equals `x`; `exists?` and `find_by` are `any?` and the first such row.
        let pairs ← match args with
          | [] => pure []
          | [.hash _ pairs] => pure pairs
          | _ => failAt pos s!"`{name}` takes `field: value` pairs on an Array"
        if pairs.isEmpty then
          unless name == "exists?" do failAt pos s!"`{name}` needs at least one `field: value` pair"
          return boolNot (isEmptyList list)
        -- `where(folder: { owner: x })` tests `row.folder.owner == x`: a nested hash is a path of fields.
        let tests' := flattenFieldTests [] pairs
        let mut bound : List (String × Elaborated) := []
        for (path, valueExpr) in tests' do
          let value ← elabExprFuel fuel' locals outerNames false none valueExpr
          bound := bound ++ [(s!"__{"_".intercalate path}_value", value)]
        -- A value that is itself a list of rows (`where(document: member.readable_documents)`) is
        -- SQL's `IN (subquery)`: the field's value is one of the rows (compared by `id`, as ActiveRecord
        -- compares records) or, for a list of plain values, one of the elements.
        -- The field path of one test; a nullable association on the way is crossed with `&.`, so a row
        -- without it simply fails the test (SQL: NULL = x is not true).
        let relationContext ← read
        let mut tests : List RbExpr := []
        for ((path, _), (boundName, value)) in tests'.zip bound do
          let mut fieldValue : RbExpr := .var pos "__element"
          let mut currentTy : Ty := element
          for field in path do
            -- `where(catalog_id: x)` names a foreign-key column; the record has the association
            -- `catalog` instead: the column is that record's `id` (or, against a relation of
            -- rows, the record itself, which is compared with them by `id`).
            let recordFields : List (String × Ty) :=
              match currentTy with
              | .adt record | .option (.adt record) => (relationContext.tables.records.lookup record).getD []
              | _ => []
            let association := (field.dropEnd 3).toString
            let steps : List String :=
              if field.endsWith "_id" && !(recordFields.any (·.1 == field)) && recordFields.any (·.1 == association) then
                (match value.ty with | .list _ => [association] | _ => [association, "id"])
              else [field]
            for step in steps do
              fieldValue := match currentTy with
                | .option _ => RbExpr.safeCall pos fieldValue step []
                | _ => RbExpr.call pos (some fieldValue) step []
              let probe ← elabExprFuel fuel' (("__element", element) :: locals) [] false none fieldValue
              currentTy := probe.ty
          tests := tests ++ [match value.ty with
            | .list _ => RbExpr.call pos (some (.var pos boundName)) "include?" [fieldValue]
            | _ => RbExpr.call pos (some fieldValue) "==" [.var pos boundName]]
        let some firstTest := tests.head? | failAt pos "internal error: no field test"
        let condition := tests.tail.foldl (fun acc test => RbExpr.and pos acc test) firstTest
        let blockLocals := bound.map (fun (boundName, value) => (boundName, value.ty)) ++ locals
        let kind := match name with | "where" => "select" | "find_by" => "find" | _ => "any?"
        let search ← elabBlockOnListFuel fuel' blockLocals pos list kind "__element" [.expr pos condition]
        pure (bound.foldr (fun (boundName, value) acc =>
          { acc with core := .letE boundName value.core acc.core, ruby := .letE boundName value.ruby acc.ruby }) search)
      | "include?" | "exclude?" =>
        let [candidate] := args | failAt pos s!"`{name}` takes exactly one argument"
        -- `xs.include?(x)` is `xs.any? { |e| e == x }`, with `x` evaluated once.
        let value ← elabExprFuel fuel' locals outerNames false (some element) candidate
        let test := RbExpr.call pos (some (.var pos "__element")) "==" [.var pos "__candidate"]
        let search ← elabBlockOnListFuel fuel' (("__candidate", value.ty) :: locals) pos list "any?" "__element" [.expr pos test]
        let res := if name == "exclude?" then boolNot search else search
        pure { res with core := .letE "__candidate" value.core res.core, ruby := .letE "__candidate" value.ruby res.ruby }
      | _ => failAt pos s!"unsupported method `{name}` on {tyName list.ty}"

  /-- `list.any? { |x| ... }` and friends: a recursive helper over the list, which Lean proves
  things about by induction. The helper takes the variables the block reads as extra parameters. -/
  private def elabBlockCallFuel (fuel : Nat) (locals : List (String × Ty)) (outerNames : List String)
      (pos : SourcePos) (receiver : RbExpr) (name : String) (args : List RbExpr) (param : String)
      (body : List RbStmt) : ElabM Elaborated := do
    match fuel with
    | 0 => failAt pos "Ruby elaboration depth limit exceeded"
    | fuel' + 1 =>
      if name == "sum" && args.length <= 1 then
        let list ← elabExprFuel fuel' locals outerNames false none receiver
        let summed ← elabBlockOnListFuel fuel' locals pos list name param body
        match args with
        | [] => pure summed
        | [initExpr] =>
          let initVal ← elabExprFuel fuel' locals outerNames false (some .int) initExpr
          expectTy initExpr.pos "initial value of `sum`" .int initVal.ty
          pure (addInts initVal summed)
        | _ => failAt pos "`sum` takes at most one argument"
      else
        unless args.isEmpty do failAt pos s!"`{name}` with a block takes no arguments"
        let list ← elabExprFuel fuel' locals outerNames false none receiver
        elabBlockOnListFuel fuel' locals pos list name param body

  /-- `each_with_index` yields one list element and its zero-based Ruby Integer index. Its block
  is typechecked in the pure subset; because the result is discarded and the block is total, the
  method's observable value is the original receiver. -/
  private def elabIndexedBlockCallFuel (fuel : Nat) (locals : List (String × Ty)) (outerNames : List String)
      (pos : SourcePos) (receiver : RbExpr) (name : String) (args : List RbExpr)
      (param indexParam : String) (body : List RbStmt) : ElabM Elaborated := do
    match fuel with
    | 0 => failAt pos "Ruby elaboration depth limit exceeded"
    | fuel' + 1 =>
      unless name == "each_with_index" do
        failAt pos s!"two-parameter block calls are supported only for `each_with_index`, not `{name}`"
      unless args.isEmpty do failAt pos "`each_with_index` with a block takes no arguments"
      let list ← elabExprFuel fuel' locals outerNames false none receiver
      let .list element := list.ty
        | failAt pos s!"`each_with_index` with a block needs an Array, found {tyName list.ty}"
      let blockLocals := (indexParam, .int) :: (param, element) :: locals
      let _ ← elabBodyFuel fuel' blockLocals (locals.map (·.1)) false none body
      pure list

  /-- The block methods once the list is elaborated. -/
  private def elabBlockOnListFuel (fuel : Nat) (locals : List (String × Ty)) (pos : SourcePos) (list : Elaborated)
      (name : String) (param : String) (body : List RbStmt) : ElabM Elaborated := do
    match fuel with
    | 0 => failAt pos "Ruby elaboration depth limit exceeded"
    | fuel' + 1 =>
      let context ← read
      unless blockMethodNames.contains name do
        failAt pos s!"unsupported block method `{name}` (supported: {", ".intercalate blockMethodNames})"
      let .list element := list.ty
        | failAt pos s!"`{name}` with a block needs an Array, found {tyName list.ty}"
      let blockLocals := (param, element) :: locals
      let blockValue ← elabBodyFuel fuel' blockLocals (locals.map (·.1)) false none body
      let kind := match name with
        | "filter" => "select"
        | "detect" => "find"
        | "compact_map" => "filter_map"
        | other => other
      -- For a pure, total block, evaluating and discarding each value is unobservable. Ruby's
      -- Array#each returns its receiver, so preserve that result after validating the block body.
      if kind == "each" || kind == "each_with_index" then return list
      let negated := kind == "none?"
      let kind := if negated then "any?" else kind
      let test ← if ["map", "sum", "filter_map"].contains kind then pure blockValue else truthy pos s!"block of `{name}`" blockValue
      if kind == "sum" then
        expectTy pos s!"block of `{name}`" .int blockValue.ty
      let filterMapInner? : Option Ty ←
        if kind == "filter_map" then
          match blockValue.ty with
          | .option inner => pure (some inner)
          | other => failAt pos s!"block of `{name}` must return an optional value (T?), found {tyName other}"
        else pure none
      -- The variables the block reads, other than its own parameter, become parameters of the helper.
      let used := freeVariables blockValue.core
      let captured : List (String × Ty) := (locals.filter fun (n, _) => used.contains n && n != param).foldl
        (fun acc entry => if acc.any (·.1 == entry.1) then acc else acc ++ [entry]) []
      let helperName := s!"{context.container}.__{kind.replace "?" ""}_{pos.line}_{pos.column}"
      let capturedVars := captured.map fun (n, t) => mkVar n t
      let resultTy : Ty := match kind with
        | "any?" | "all?" => .bool
        | "map" => .list blockValue.ty
        | "filter_map" => .list (filterMapInner?.getD element)
        | "select" | "reject" => list.ty
        | "count" | "sum" => .int
        | _ => .option element
      let restList := mkVar "__rest" list.ty
      let rest : Elaborated :=
        { ty := resultTy
          core := .call helperName (restList.core :: capturedVars.map (·.core))
          ruby := .call helperName (restList.ruby :: capturedVars.map (·.ruby)) }
      let current := mkVar param element
      let (nilCase, consCase) : Elaborated × Elaborated :=
        match kind with
        | "any?" => (mkBool false, boolCases test (mkBool true) rest)
        | "all?" => (mkBool true, boolCases test rest (mkBool false))
        | "count" => (intLiteral 0, addInts (boolCases test (intLiteral 1) (intLiteral 0)) rest)
        | "sum" => (intLiteral 0, addInts blockValue rest)
        | "map" => (listNil blockValue.ty, listCons blockValue rest)
        | "filter_map" =>
          let inner := filterMapInner?.getD element
          let pushed :=
            if inner == .bool then
              casesOn blockValue [("Option.some", ["__v"], boolCases (mkVar "__v" .bool) (listCons (mkBool true) rest) rest)] (some rest) (.list .bool)
            else
              casesOn blockValue [("Option.some", ["__v"], listCons (mkVar "__v" inner) rest)] (some rest) (.list inner)
          (listNil inner, pushed)
        | "select" => (listNil element, boolCases test (listCons current rest) rest)
        | "reject" => (listNil element, boolCases test rest (listCons current rest))
        | _ => (optionNone element, boolCases test (optionSome current) rest)
      let helperBody := casesOn (mkVar "__xs" list.ty)
        [("List.nil", [], nilCase), ("List.cons", [param, "__rest"], consCase)] none resultTy
      let helperParams : List Param := ⟨"__xs", list.ty⟩ :: captured.map fun (n, t) => ⟨n, t⟩
      modify fun state =>
        if state.helpers.any (·.1.name == helperName) then state
        else { state with helpers := state.helpers ++ [(
          { name := helperName, params := helperParams, retTy := resultTy, body := helperBody.core },
          { name := helperName, params := helperParams, retTy := resultTy, body := helperBody.ruby })] }
      let called : Elaborated :=
        { ty := resultTy
          core := .call helperName (list.core :: capturedVars.map (·.core))
          ruby := .call helperName (list.ruby :: capturedVars.map (·.ruby)) }
      pure (if negated then boolNot called else called)

  /-- `receiver.name` where the receiver is a record: a field read, or a call of an imported
  instance method with the receiver as `self`. -/
  private def elabRecordMemberFuel (fuel : Nat) (locals : List (String × Ty)) (outerNames : List String)
      (pos : SourcePos) (receiver : Elaborated) (recordName name : String) (args : List RbExpr) :
      ElabM Elaborated := do
    match fuel with
    | 0 => failAt pos "Ruby elaboration depth limit exceeded"
    | fuel' + 1 =>
      let context ← read
      if let some info := ((context.allMethods.lookup recordName).bind (·.lookup name)).filter (·.isInstance) then
        return ← finishCallFuel fuel' locals outerNames pos name info (some receiver) args
      let some (_, fields) := context.tables.records.find? (·.1 == recordName)
        | failAt pos s!"`{name}` is not defined on {recordName} (an enum has no methods the subset knows)"
      -- `record.permits?(x)` on an oracle declared `def permits?: (X) -> bool`: look `x` up in the tables.
      let askedName := s!"{leanFieldName name}{oracleArgumentsSuffix}"
      let answersName := s!"{leanFieldName name}{oracleResultsSuffix}"
      if let (some askedIndex, some answersIndex) := (fields.findIdx? (·.1 == askedName), fields.findIdx? (·.1 == answersName)) then
        let [argument] := args | failAt pos s!"`{name}` takes exactly one argument"
        let some (_, .list argumentTy) := fields[askedIndex]? | failAt pos "internal error: oracle table without a list of arguments"
        let value ← elabExprFuel fuel' locals outerNames false (some argumentTy) argument
        expectTy argument.pos s!"argument of `{name}`" argumentTy value.ty
        let helperName := s!"{recordName}.__oracle_{leanFieldName name}"
        let asked := mkVar "__asked" (.list argumentTy)
        let answers := mkVar "__answers" (.list .bool)
        let question := mkVar "__question" argumentTy
        let head := mkVar "__head" argumentTy
        let recursive : Elaborated :=
          { ty := .bool
            core := .call helperName [(mkVar "__more" (.list argumentTy)).core, (mkVar "__rest" (.list .bool)).core, question.core]
            ruby := .call helperName [(mkVar "__more" (.list argumentTy)).ruby, (mkVar "__rest" (.list .bool)).ruby, question.ruby] }
        let same ← equalElab pos head question
        let helperBody := casesOn asked
          [("List.nil", [], mkBool false),
           ("List.cons", ["__head", "__more"],
             casesOn answers
               [("List.nil", [], mkBool false),
                ("List.cons", ["__answer", "__rest"], boolCases same (mkVar "__answer" .bool) recursive)] none .bool)] none .bool
        let helperParams : List Param := [⟨"__asked", .list argumentTy⟩, ⟨"__answers", .list .bool⟩, ⟨"__question", argumentTy⟩]
        modify fun state =>
          if state.helpers.any (·.1.name == helperName) then state
          else { state with helpers := state.helpers ++ [(
            { name := helperName, params := helperParams, retTy := .bool, body := helperBody.core },
            { name := helperName, params := helperParams, retTy := .bool, body := helperBody.ruby })] }
        let askedField : Elaborated := { ty := .list argumentTy, core := .proj askedIndex receiver.core, ruby := .proj askedIndex receiver.ruby }
        let answersField : Elaborated := { ty := .list .bool, core := .proj answersIndex receiver.core, ruby := .proj answersIndex receiver.ruby }
        return { ty := .bool
                 core := .call helperName [askedField.core, answersField.core, value.core]
                 ruby := .call helperName [askedField.ruby, answersField.ruby, value.ruby] }
      let some index := fields.findIdx? (·.1 == name)
        | failAt pos s!"`{name}` is not a usable field of `{recordName}`: declare it in the RBS as `attr_reader {name}: T` or `def {name}: () -> T` with a supported type, or import it with --methods"
      unless args.isEmpty do failAt pos s!"`{name}` is a field of `{recordName}` and takes no arguments"
      let some (_, fieldTy) := fields[index]? | failAt pos "internal error: field index out of range"
      pure { ty := fieldTy, core := .proj index receiver.core, ruby := .proj index receiver.ruby }

  /-- `name(args)` with no receiver: a method or field of `self` inside a class, else a static
  method. -/
  private def elabReceiverlessFuel (fuel : Nat) (locals : List (String × Ty)) (outerNames : List String)
      (pos : SourcePos) (name : String) (args : List RbExpr) : ElabM Elaborated := do
    match fuel with
    | 0 => failAt pos "Ruby elaboration depth limit exceeded"
    | fuel' + 1 =>
      let context ← read
      match locals.lookup "self", context.methods.lookup name with
      | some selfTy, some info =>
        if info.isInstance then
          finishCallFuel fuel' locals outerNames pos name info (some (mkVar "self" selfTy)) args
        else finishCallFuel fuel' locals outerNames pos name info none args
      | none, some info =>
        if info.isInstance then
          failAt pos s!"`{name}` is an instance method; it needs a receiver here (this is a `def self.` method)"
        else finishCallFuel fuel' locals outerNames pos name info none args
      | some selfTy, none =>
        match selfTy with
        | .adt recordName => elabRecordMemberFuel fuel' locals outerNames pos (mkVar "self" selfTy) recordName name args
        | _ => failAt pos s!"unknown method `{name}`"
      | none, none =>
        failAt pos s!"unknown method `{name}` (only operators, fields of the RBS classes and methods of `{context.container}` can be called)"

  private def finishCallFuel (fuel : Nat) (locals : List (String × Ty)) (outerNames : List String)
      (pos : SourcePos) (name : String) (info : MethodInfo) (receiver : Option Elaborated)
      (args : List RbExpr) : ElabM Elaborated := do
    match fuel with
    | 0 => failAt pos "Ruby elaboration depth limit exceeded"
    | fuel' + 1 =>
      if info.paramSpecs.isEmpty then
        unless info.paramTypes.length == args.length do
          failAt pos s!"`{name}` takes {info.paramTypes.length} argument(s), got {args.length}"
        let mut elaborated : List Elaborated := []
        for (expectedTy, argument) in info.paramTypes.zip args do
          let value ← elabExprFuel fuel' locals outerNames false (some expectedTy) argument
          expectTy argument.pos s!"argument of `{name}`" expectedTy value.ty
          elaborated := elaborated ++ [value]
        let all := receiver.toList ++ elaborated
        return { ty := info.returnType
                 core := .call info.coreName (all.map (·.core))
                 ruby := .call info.coreName (all.map (·.ruby)) }
      let hasKeywords := info.paramSpecs.any (·.kind matches .requiredKeyword | .optionalKeyword _)
      let (posArgs, kwPairs) :=
        if hasKeywords then
          match args.getLast? with
          | some (.hash _ pairs) => (args.dropLast, pairs)
          | _ => (args, [])
        else (args, [])
      let posSpecs := info.paramSpecs.filter fun s => match s.kind with
        | .requiredPositional | .optionalPositional _ => true
        | _ => false
      let minPos := (posSpecs.filter fun s => match s.kind with | .requiredPositional => true | _ => false).length
      let maxPos := posSpecs.length
      unless minPos <= posArgs.length && posArgs.length <= maxPos do
        if minPos == maxPos then
          failAt pos s!"`{name}` takes {minPos} positional argument(s), got {posArgs.length}"
        else
          failAt pos s!"`{name}` takes {minPos}..{maxPos} positional argument(s), got {posArgs.length}"
      let kwNames := info.paramSpecs.filterMap fun s => match s.kind with
        | .requiredKeyword | .optionalKeyword _ => some s.name
        | _ => none
      let mut seenKws : List String := []
      for (k, _) in kwPairs do
        unless kwNames.contains k do
          failAt pos s!"unknown keyword `{k}:` in call to `{name}`"
        if seenKws.contains k then
          failAt pos s!"duplicate keyword `{k}:` in call to `{name}`"
        seenKws := seenKws ++ [k]
      let mut posIdx : Nat := 0
      let mut elaborated : List Elaborated := []
      for spec in info.paramSpecs do
        match spec.kind with
        | .requiredPositional =>
          let some arg := posArgs[posIdx]? | failAt pos s!"missing positional argument `{spec.name}` for `{name}`"
          posIdx := posIdx + 1
          let value ← elabExprFuel fuel' locals outerNames false (some spec.ty) arg
          expectTy arg.pos s!"argument of `{name}`" spec.ty value.ty
          elaborated := elaborated ++ [value]
        | .optionalPositional defaultExpr =>
          match posArgs[posIdx]? with
          | some arg =>
            posIdx := posIdx + 1
            let value ← elabExprFuel fuel' locals outerNames false (some spec.ty) arg
            expectTy arg.pos s!"argument of `{name}`" spec.ty value.ty
            elaborated := elaborated ++ [value]
          | none =>
            let value ← elabExprFuel fuel' [] [] false (some spec.ty) defaultExpr
            expectTy defaultExpr.pos s!"default value of `{spec.name}` in `{name}`" spec.ty value.ty
            elaborated := elaborated ++ [value]
        | .requiredKeyword =>
          let some (_, arg) := kwPairs.find? (·.1 == spec.name)
            | failAt pos s!"missing keyword argument `{spec.name}:` in call to `{name}`"
          let value ← elabExprFuel fuel' locals outerNames false (some spec.ty) arg
          expectTy arg.pos s!"keyword argument `{spec.name}:` of `{name}`" spec.ty value.ty
          elaborated := elaborated ++ [value]
        | .optionalKeyword defaultExpr =>
          match kwPairs.find? (·.1 == spec.name) with
          | some (_, arg) =>
            let value ← elabExprFuel fuel' locals outerNames false (some spec.ty) arg
            expectTy arg.pos s!"keyword argument `{spec.name}:` of `{name}`" spec.ty value.ty
            elaborated := elaborated ++ [value]
          | none =>
            let value ← elabExprFuel fuel' [] [] false (some spec.ty) defaultExpr
            expectTy defaultExpr.pos s!"default value of `{spec.name}:` in `{name}`" spec.ty value.ty
            elaborated := elaborated ++ [value]
      let all := receiver.toList ++ elaborated
      pure { ty := info.returnType
             core := .call info.coreName (all.map (·.core))
             ruby := .call info.coreName (all.map (·.ruby)) }

  /-- A statement list. `tail`: its value is the method's result, so `return` is allowed. -/
  private def elabStatefulEachFuel (fuel : Nat) (locals : List (String × Ty)) (outerNames : List String)
      (pos : SourcePos) (receiver : RbExpr) (args : List RbExpr) (param : String)
      (body : List RbStmt) : ElabM (List (String × Ty) × Elaborated) := do
    match fuel with
    | 0 => failAt pos "Ruby elaboration depth limit exceeded"
    | fuel' + 1 =>
      unless args.isEmpty do failAt pos "`each` with a block takes no arguments"
      if hasExplicitReturn body then
        failAt pos "`return` from inside a stateful `each` block is not supported"
      let list ← elabExprFuel fuel' locals outerNames false none receiver
      let .list element := list.ty
        | failAt pos s!"`each` with a block needs an Array, found {tyName list.ty}"
      let assigned := assignedNames body
      let mut candidates : List (String × Ty) := []
      for (localName, localTy) in locals do
        if assigned.contains localName && !(candidates.any (·.1 == localName)) then
          candidates := candidates ++ [(localName, localTy)]
      unless candidates.length == 1 || candidates.length == 2 do
        failAt pos "stateful `each` supports one or two previously initialized accumulator locals"
      let stateNames := candidates.map (·.1)
      let stateTy := match candidates with
        | [(_, ty)] => ty
        | [(_, fstTy), (_, sndTy)] => .prod fstTy sndTy
        | _ => .unit
      let packedStateExpr : RbExpr := match stateNames with
        | [stateName] => .var pos stateName
        | [fstName, sndName] =>
          .call pos (some (.constRef pos "Prod")) "new" [.var pos fstName, .var pos sndName]
        | _ => .nil pos
      let blockBody := (body.map (replaceNextWithAccumulatorReturn packedStateExpr)) ++
        [.expr pos packedStateExpr]
      let blockLocals := (param, element) :: locals
      let blockOuterNames := outerNames.filter (!stateNames.contains ·)
      let blockValue ← elabBodyFuel fuel' blockLocals blockOuterNames true (some stateTy) blockBody
      expectTy pos "updated accumulator state" stateTy blockValue.ty
      let used := freeVariables blockValue.core
      let captured := locals.filter fun (localName, _) =>
        !stateNames.contains localName && localName != param && used.contains localName
      let capturedVars := captured.map fun (localName, localTy) => mkVar localName localTy
      let context ← read
      let helperName := s!"{context.container}.__each_fold_{pos.line}_{pos.column}"
      let restList := mkVar "__rest" list.ty
      let accumulators := candidates.map fun (stateName, stateTy) => mkVar stateName stateTy
      let accumulatorState : Elaborated := match accumulators with
        | [acc] => acc
        | [fst, snd] => {
            ty := stateTy
            core := .ctor "Prod" "Prod.mk" [fst.core, snd.core]
            ruby := .ctor "Prod" "Prod.mk" [fst.ruby, snd.ruby]
          }
        | _ => mkVar "__invalid_accumulator_state" .unit
      let nextAccumulators : List Elaborated := match accumulators with
        | [_] => [blockValue]
        | [_, _] => [
            { ty := candidates[0]!.2, core := .proj 0 blockValue.core, ruby := .proj 0 blockValue.ruby },
            { ty := candidates[1]!.2, core := .proj 1 blockValue.core, ruby := .proj 1 blockValue.ruby }
          ]
        | _ => []
      let recursiveCall : Elaborated := {
        ty := stateTy
        core := .call helperName (restList.core :: nextAccumulators.map (·.core) ++ capturedVars.map (·.core))
        ruby := .call helperName (restList.ruby :: nextAccumulators.map (·.ruby) ++ capturedVars.map (·.ruby))
      }
      let helperBody := casesOn (mkVar "__xs" list.ty) [
        ("List.nil", [], accumulatorState),
        ("List.cons", [param, "__rest"], recursiveCall)
      ] none stateTy
      let helperParams : List Param := [⟨"__xs", list.ty⟩] ++
        (candidates.map fun (stateName, ty) => ⟨stateName, ty⟩) ++
        (captured.map fun (localName, localTy) => ⟨localName, localTy⟩)
      modify fun state =>
        if state.helpers.any (·.1.name == helperName) then state
        else { state with helpers := state.helpers ++ [(
          { name := helperName, params := helperParams, retTy := stateTy, body := helperBody.core },
          { name := helperName, params := helperParams, retTy := stateTy, body := helperBody.ruby })] }
      let called : Elaborated := {
        ty := stateTy
        core := .call helperName (list.core :: accumulators.map (·.core) ++ capturedVars.map (·.core))
        ruby := .call helperName (list.ruby :: accumulators.map (·.ruby) ++ capturedVars.map (·.ruby))
      }
      return (candidates, called)

  private def elabBodyFuel (fuel : Nat) (locals : List (String × Ty)) (outerNames : List String) (tail : Bool)
      (hint : Option Ty) (stmts : List RbStmt) : ElabM Elaborated := do
    match fuel with
    | 0 => throw "Ruby elaboration depth limit exceeded"
    | fuel' + 1 =>
      match stmts with
        | [] => throw "internal error: empty statement list"
        | [.expr _ value] => elabExprFuel fuel' locals outerNames tail hint value
        | [.ret pos value] => do
          unless tail do
            failAt pos "`return` is only supported as the last statement of a method or of a branch in tail position"
          elabExprFuel fuel' locals outerNames false hint value
        | [.assign pos name _] =>
          failAt pos s!"a body must end with an expression, not the assignment to `{name}`"
        | [.next pos] => failAt pos "`next` is only supported inside an accumulated `each` block"
        | .next pos :: _ => failAt pos "unreachable code after `next`"
        | .expr pos (.blockCall _ receiver "each" args param body) :: rest@(_ :: _) => do
          let assignments := assignedNames body
          let updatesOuter := assignments.any fun name => (locals.lookup name).isSome
          if updatesOuter then
            let (stateLocals, eachValue) ← elabStatefulEachFuel fuel' locals outerNames pos receiver args param body
            let result ← elabBodyFuel fuel' locals outerNames tail hint rest
            match stateLocals with
            | [(stateName, _)] =>
              pure { ty := result.ty
                     core := .letE stateName eachValue.core result.core
                     ruby := .letE stateName eachValue.ruby result.ruby }
            | [(firstName, _), (secondName, _)] =>
              let stateName := s!"__each_state_{pos.line}_{pos.column}"
              let state := mkVar stateName eachValue.ty
              let resultAfterSecond : Elaborated := {
                ty := result.ty
                core := .letE secondName (.proj 1 state.core) result.core
                ruby := .letE secondName (.proj 1 state.ruby) result.ruby
              }
              let resultAfterFirst : Elaborated := {
                ty := result.ty
                core := .letE firstName (.proj 0 state.core) resultAfterSecond.core
                ruby := .letE firstName (.proj 0 state.ruby) resultAfterSecond.ruby
              }
              pure { ty := result.ty
                     core := .letE stateName eachValue.core resultAfterFirst.core
                     ruby := .letE stateName eachValue.ruby resultAfterFirst.ruby }
            | _ => failAt pos "internal error: invalid each accumulator state"
          else
            let _ ← elabExprFuel fuel' locals outerNames false none (.blockCall pos receiver "each" args param body)
            elabBodyFuel fuel' locals outerNames tail hint rest
        | .assign pos name value :: rest => do
          if outerNames.contains name then
            failAt pos s!"assigning to `{name}`, which exists outside this branch, is not supported (Ruby would update it, a `let` cannot)"
          let v ← elabExprFuel fuel' locals outerNames false none value
          let r ← elabBodyFuel fuel' ((name, v.ty) :: locals) outerNames tail hint rest
          pure { ty := r.ty, core := .letE name v.core r.core, ruby := .letE name v.ruby r.ruby }
        | .ret pos _ :: _ => failAt pos "unreachable code after `return`"
        -- `x = f(x) unless c` / `if c; x = v; end` followed by more code: the new value of `x` is `v` when the
        -- condition selects it and the old one otherwise, i.e. `x = if c then v else x end`.
        | .expr _pos (.ifE ifPos cond [.assign assignPos name value] none) :: rest@(_ :: _) =>
          if outerNames.contains name || (locals.lookup name).isSome then
            elabBodyFuel fuel' locals outerNames tail hint
              (.assign assignPos name (.ifE ifPos cond [.expr assignPos value] (some [.expr assignPos (.var assignPos name)])) :: rest)
          else do
            -- Ruby creates a local when an assignment appears anywhere in the method. If this
            -- conditional assignment is skipped, the local's value is nil. Model that explicitly
            -- as an Option so later reads cannot accidentally use a stale or uninitialized value.
            let assigned ← elabExprFuel fuel' locals outerNames false none value
            let condValue ← elabExprFuel fuel' locals outerNames false none cond
            let condValue ← truthy cond.pos "condition" condValue
            let localTy := match assigned.ty with
              | .option _ => assigned.ty
              | inner => .option inner
            let assignedValue := match assigned.ty with
              | .option _ => assigned
              | _ => optionSome assigned
            let initialized := boolCases condValue assignedValue (optionNone (match localTy with
              | .option inner => inner
              | _ => assigned.ty))
            let r ← elabBodyFuel fuel' ((name, localTy) :: locals) outerNames tail hint rest
            pure { ty := r.ty, core := .letE name initialized.core r.core,
                   ruby := .letE name initialized.ruby r.ruby }
        -- `return v if x.nil?` / `return v unless x.present?` narrows `x` to its non-nil type in the code that follows.
        | .expr pos (.ifE _ cond thenBody none) :: rest@(_ :: _) => do
          unless endsInReturn thenBody do
            failAt pos "`if` without `else` is only supported as a guard clause whose body ends in `return`"
          unless tail do
            failAt pos "a guard clause is only supported in tail position"
          if let some (varName, inner, false) := narrowableVar? locals cond then
            let t ← elabBodyFuel fuel' locals (locals.map (·.1)) tail hint thenBody
            let r ← elabBodyFuel fuel' ((varName, inner) :: locals) outerNames tail (some t.ty) rest
            expectTy pos "the code after a guard clause" t.ty r.ty
            pure (casesOn (mkVar varName (.option inner)) [("Option.some", [varName], r)] (some t) t.ty)
          else
            let c ← elabExprFuel fuel' locals outerNames false none cond
            let c ← truthy cond.pos "condition" c
            let branchOuter := locals.map (·.1)
            let t ← elabBodyFuel fuel' locals branchOuter tail hint thenBody
            let r ← elabBodyFuel fuel' locals outerNames tail (some t.ty) rest
            expectTy pos "the code after a guard clause" t.ty r.ty
            pure (boolCases c t r)
        -- A literal in statement position is evaluated and thrown away: nothing observable happens, so it is
        -- the same program without it (this is what a deleted guard clause looks like: `nil`).
        | .expr _ value :: rest@(_ :: _) =>
          if isInertLiteral value then elabBodyFuel fuel' locals outerNames tail hint rest
          else elabDiscardedStatement value
end

/-! ## Modules -/

def calleesFuel {Lit Prim : Type} (fuel : Nat) (t : Term Lit Prim) : List String :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    match t with
    | .lit _ | .var _ | .unreach => []
    | .prim _ args | .ctor _ _ args => args.flatMap (calleesFuel fuel')
    | .proj _ e => calleesFuel fuel' e
    | .letE _ rhs body => calleesFuel fuel' rhs ++ calleesFuel fuel' body
    | .cases discr arms default? =>
      calleesFuel fuel' discr ++ arms.flatMap (fun arm => calleesFuel fuel' arm.body) ++ (default?.map (calleesFuel fuel')).getD []
    | .call fn args => fn :: args.flatMap (calleesFuel fuel')

def callees {Lit Prim : Type} (t : Term Lit Prim) : List String :=
  calleesFuel 4096 t

private def isBlockHelper (name : String) : Bool := (name.splitOn ".__").length > 1

/-- Methods ordered so every method comes after the methods it calls; an error names a cycle,
because the Lean output is a plain `def`, which needs a termination proof recursion does not get. -/
def orderByDependency (decls : List Decl) : Except String (List Decl) := do
  let mut ordered : List Decl := []
  let mut done : List String := []
  let mut remaining := decls
  while !remaining.isEmpty do
    let (ready, blocked) := remaining.partition fun d =>
      -- A block helper recurses over its list; a user method must not call itself.
      (callees d.body).all fun callee => done.contains callee || (callee == d.name && isBlockHelper d.name)
    if ready.isEmpty then
      let names := ", ".intercalate (blocked.map (·.name))
      throw s!"recursive methods are not supported (no termination argument): {names}"
    ordered := ordered ++ ready
    done := done ++ ready.map (·.name)
    remaining := blocked
  pure ordered

structure ImportedProgram where
  /-- The namespace the program's types live in: the first container's name. -/
  moduleName : String
  /-- Every container of the program: name and whether it is a class. -/
  containers : List (String × Bool)
  /-- Methods in dependency order. -/
  core : Prog
  /-- What the Ruby source says, built independently of `core` by `rubyBinary?` and `rubyUnary`. -/
  reading : RProgram

private def liftMethod (fuel : Nat) (context : ElabContext) (method : RbMethod) (info : MethodInfo) :
    Except String ((Decl × RMethod) × List (Decl × RMethod)) := do
  let context := { context with path := method.sourcePath }
  let path := context.path
  let paramNames := method.params.map (·.name)
  if let some duplicate := paramNames.find? fun n => paramNames.count n > 1 then
    throw s!"{method.pos.render path}: duplicate parameter `{duplicate}` in `{method.name}`"
  let declared : List Param := (paramNames.zip info.paramTypes).map fun (n, t) => ⟨n, t⟩
  let selfParam : List Param := if info.isInstance then [⟨"self", .adt context.container⟩] else []
  let params := selfParam ++ declared
  let locals := params.map fun p => (p.name, p.ty)
  let (body, helperState) ← ((do
    for (spec : ParamSpec) in info.paramSpecs do
      match spec.kind with
      | .optionalPositional defExpr | .optionalKeyword defExpr =>
        let v ← elabExprFuel fuel [] [] false (some spec.ty) defExpr
        expectTy defExpr.pos s!"default value of `{spec.name}` in `{method.name}`" spec.ty v.ty
      | _ => pure ()
    elabBodyFuel fuel locals [] true (some info.returnType) method.body).run context).run {}
  unless body.ty == info.returnType do
    throw s!"{method.pos.render path}: `{method.name}` returns {tyName body.ty} but the RBS says {tyName info.returnType}"
  pure (({ name := info.coreName, params, retTy := info.returnType, body := body.core },
         { name := info.coreName, params, retTy := info.returnType, body := body.ruby }), helperState.helpers)

mutual
  /-- Names of the methods called on a receiver with exactly one argument (`member.permits?(record)`):
  the candidates for oracle tables. -/
  private def askedCallsFuel (fuel : Nat) (e : RbExpr) : List String :=
    match fuel with
    | 0 => []
    | fuel' + 1 =>
      match e with
      | .call _ (some receiver) name [argument] => name :: askedCallsFuel fuel' receiver ++ askedCallsFuel fuel' argument
      | .call _ none _ args => args.flatMap (askedCallsFuel fuel')
      | .call _ (some receiver) _ args => askedCallsFuel fuel' receiver ++ args.flatMap (askedCallsFuel fuel')
      | .and _ a b | .or _ a b | .range _ a b _ => askedCallsFuel fuel' a ++ askedCallsFuel fuel' b
      | .ifE _ c t e => askedCallsFuel fuel' c ++ t.flatMap (askedCallsStmtFuel fuel') ++ (e.getD []).flatMap (askedCallsStmtFuel fuel')
      | .array _ elements => elements.flatMap (askedCallsFuel fuel')
      | .hash _ pairs => pairs.flatMap fun (_, value) => askedCallsFuel fuel' value
      | .safeCall _ receiver _ args => askedCallsFuel fuel' receiver ++ args.flatMap (askedCallsFuel fuel')
      | .blockCall _ receiver _ args _ body | .safeBlockCall _ receiver _ args _ body
      | .unitBlockCall _ receiver _ args body =>
        askedCallsFuel fuel' receiver ++ args.flatMap (askedCallsFuel fuel') ++ body.flatMap (askedCallsStmtFuel fuel')
      | .indexedBlockCall _ receiver _ args _ _ body =>
        askedCallsFuel fuel' receiver ++ args.flatMap (askedCallsFuel fuel') ++ body.flatMap (askedCallsStmtFuel fuel')
      | .caseWhen _ subject clauses e =>
        askedCallsFuel fuel' subject ++ clauses.flatMap (fun (values, body) => values.flatMap (askedCallsFuel fuel') ++ body.flatMap (askedCallsStmtFuel fuel'))
          ++ (e.getD []).flatMap (askedCallsStmtFuel fuel')
      | _ => []

  private def askedCallsStmtFuel (fuel : Nat) (s : RbStmt) : List String :=
    match fuel with
    | 0 => []
    | fuel' + 1 =>
      match s with
      | .assign _ _ value | .expr _ value | .ret _ value => askedCallsFuel fuel' value
      | .next _ => []
end

private def askedCallsStmt (s : RbStmt) : List String :=
  askedCallsStmtFuel 4096 s

mutual
  /-- Names of the methods an expression calls without a receiver (`create?` inside `new?`). -/
  private def receiverlessCallsFuel (fuel : Nat) (e : RbExpr) : List String :=
    match fuel with
    | 0 => []
    | fuel' + 1 =>
      match e with
      | .call _ none name args => name :: args.flatMap (receiverlessCallsFuel fuel')
      | .call _ (some receiver) _ args => receiverlessCallsFuel fuel' receiver ++ args.flatMap (receiverlessCallsFuel fuel')
      | .and _ a b | .or _ a b | .range _ a b _ => receiverlessCallsFuel fuel' a ++ receiverlessCallsFuel fuel' b
      | .ifE _ c t e => receiverlessCallsFuel fuel' c ++ t.flatMap (receiverlessCallsStmtFuel fuel') ++ (e.getD []).flatMap (receiverlessCallsStmtFuel fuel')
      | .array _ elements => elements.flatMap (receiverlessCallsFuel fuel')
      | .hash _ pairs => pairs.flatMap fun (_, value) => receiverlessCallsFuel fuel' value
      | .safeCall _ receiver _ args => receiverlessCallsFuel fuel' receiver ++ args.flatMap (receiverlessCallsFuel fuel')
      | .blockCall _ receiver _ args _ body | .safeBlockCall _ receiver _ args _ body
      | .unitBlockCall _ receiver _ args body =>
        receiverlessCallsFuel fuel' receiver ++ args.flatMap (receiverlessCallsFuel fuel') ++ body.flatMap (receiverlessCallsStmtFuel fuel')
      | .indexedBlockCall _ receiver _ args _ _ body =>
        receiverlessCallsFuel fuel' receiver ++ args.flatMap (receiverlessCallsFuel fuel') ++ body.flatMap (receiverlessCallsStmtFuel fuel')
      | .caseWhen _ subject clauses e =>
        receiverlessCallsFuel fuel' subject ++ clauses.flatMap (fun (values, body) => values.flatMap (receiverlessCallsFuel fuel') ++ body.flatMap (receiverlessCallsStmtFuel fuel'))
          ++ (e.getD []).flatMap (receiverlessCallsStmtFuel fuel')
      | _ => []

  private def receiverlessCallsStmtFuel (fuel : Nat) (s : RbStmt) : List String :=
    match fuel with
    | 0 => []
    | fuel' + 1 =>
      match s with
      | .assign _ _ value | .expr _ value | .ret _ value => receiverlessCallsFuel fuel' value
      | .next _ => []
end

private def receiverlessCallsStmt (s : RbStmt) : List String :=
  receiverlessCallsStmtFuel 4096 s

/-- A class gets the methods of its parent class (when the parent is also imported) that it does not
override. They are copied, so a call such as `create?` inside an inherited `new?` is resolved
against the child, as Ruby's dynamic dispatch would.

A method the child defines in Ruby but did not import (`unimportedMethods`) is not the parent's any
more: the parent's version is not copied, nor is any inherited method that calls it (directly or
through other inherited methods), because the copy would describe a different program than the Ruby. -/
private def withInheritedMethods (modules : List RbModule) : List RbModule :=
  modules.map fun m =>
    match m.superclass.bind fun parent => modules.find? (·.name == parent) with
    | some parent =>
      let candidates := parent.methods.filter fun pm => !m.methods.any fun cm => cm.name == pm.name && cm.isInstance == pm.isInstance
      -- Fixed point: drop methods that call a blocked name, which blocks their own name in turn.
      let rec prune (fuel : Nat) (blocked : List String) : List RbMethod :=
        let kept := candidates.filter fun pm => !blocked.contains pm.name && !(pm.body.flatMap receiverlessCallsStmt).any blocked.contains
        match fuel with
        | 0 => kept
        | fuel + 1 =>
          let newlyBlocked := candidates.filter (fun pm => !kept.any (·.name == pm.name)) |>.map (·.name)
          if newlyBlocked.all blocked.contains then kept else prune fuel (blocked ++ newlyBlocked)
      { m with methods := prune candidates.length m.unimportedMethods ++ m.methods }
    | none => m

/-- Aligns Ruby parameters (in Ruby declaration order) with the RBS signature. -/
private def matchSignatureParams (path : String) (method : RbMethod) (sig : RbsSignature) :
    Except String (List (RbParam × RbType)) := do
  let reqPos := method.params.filter fun p => p.kind matches .requiredPositional
  let optPos := method.params.filter fun p => p.kind matches .optionalPositional _
  let reqKws := method.params.filter fun p => p.kind matches .requiredKeyword
  let optKws := method.params.filter fun p => p.kind matches .optionalKeyword _
  unless optPos.length == sig.optionalPositionals.length do
    throw s!"{method.pos.render path}: `{method.name}` has {optPos.length} optional parameter(s) (optionals) in Ruby but {sig.optionalPositionals.length} in the RBS"
  unless reqKws.length == sig.requiredKeywords.length && optKws.length == sig.optionalKeywords.length do
    throw s!"{method.pos.render path}: `{method.name}` keyword parameters (keywords) do not match the RBS"
  unless reqPos.length == sig.requiredPositionals.length do
    throw s!"{method.pos.render path}: `{method.name}` has {reqPos.length} parameter(s) in Ruby but {sig.requiredPositionals.length} in the RBS"
  let reqPairs := reqPos.zip sig.requiredPositionals |>.map fun (p, t) => (p.name, t)
  let optPairs := optPos.zip sig.optionalPositionals |>.map fun (p, t) => (p.name, t)
  for p in reqKws do
    unless (sig.requiredKeywords.lookup p.name).isSome do
      throw s!"{method.pos.render path}: required keyword parameter `{p.name}:` (keywords) is not in the RBS"
  for p in optKws do
    unless (sig.optionalKeywords.lookup p.name).isSome do
      throw s!"{method.pos.render path}: optional keyword parameter `{p.name}:` (keywords) is not in the RBS"
  method.params.mapM fun p => do
    let ty ← match p.kind with
      | .requiredPositional =>
        match reqPairs.lookup p.name with
        | some t => pure t
        | none => throw "internal error: missing required positional type"
      | .optionalPositional _ =>
        match optPairs.lookup p.name with
        | some t => pure t
        | none => throw "internal error: missing optional positional type"
      | .requiredKeyword =>
        match sig.requiredKeywords.lookup p.name with
        | some t => pure t
        | none => throw "internal error: missing required keyword type"
      | .optionalKeyword _ =>
        match sig.optionalKeywords.lookup p.name with
        | some t => pure t
        | none => throw "internal error: missing optional keyword type"
    pure (p, ty)

/-- Bounded-fuel entry point for lifting Ruby modules into `ImportedProgram`. -/
def liftProgramWithFuel (fuel : Nat) (rbsPath : String) (inputs : List (String × RbModule)) (env : RbsEnv) :
    Except String ImportedProgram := do
  match fuel with
  | 0 => throw s!"{rbsPath}: Ruby elaboration depth limit exceeded"
  | fuel' + 1 =>
    let modules := withInheritedMethods (inputs.map (·.2))
    let some firstModule := modules.head? | throw "no Ruby module or class to import"
    -- Signatures: from the module's own RBS declaration, else from its parent's.
    let signaturesOf (m : RbModule) : Except String (List (RbMethod × (List (RbParam × RbType) × RbType))) := do
      let some container := env.findContainer? m.name
        | throw s!"{rbsPath}: no `{if m.isClass then "class" else "module"} {m.name}` declaration"
      unless container.isClass == m.isClass do
        throw s!"{rbsPath}: `{m.name}` is a {if container.isClass then "class" else "module"} in the RBS but a {if m.isClass then "class" else "module"} in the Ruby"
      let rubyNames := m.methods.map fun x => s!"{x.isInstance}:{x.name}"
      if let some duplicate := rubyNames.find? fun n => rubyNames.count n > 1 then
        throw s!"{m.name}: method `{(duplicate.splitOn ":").getLast!}` is defined more than once"
      let parentContainer := m.superclass.bind env.findContainer?
      m.methods.mapM fun method => do
        let find (c : RbsContainer) := c.methods.find? fun x => x.name == method.name && x.isSingleton == !method.isInstance
        let some rbsMethod := (find container) <|> (parentContainer.bind find)
          | throw s!"{method.pos.render method.sourcePath}: `{method.name}` has no signature in {rbsPath} (add `def {if method.isInstance then "" else "self."}{method.name}: (...) -> ...` to `{m.name}`)"
        let sig ← rbsMethod.signature
        if sig.returnType == .void then
          throw s!"{method.pos.render method.sourcePath}: unsupported RBS type `void` in Level 1 pure `import-ruby` (use `import-ruby-effects`)"
        let matched ← matchSignatureParams method.sourcePath method sig
        pure (method, (matched, sig.returnType))
    let signatures ← modules.mapM fun m => do pure (m, ← signaturesOf m)
    for m in modules do
      if let some container := env.findContainer? m.name then
        for rbsMethod in container.methods do
          unless m.isClass || m.methods.any (·.name == rbsMethod.name) do
            throw s!"{rbsPath}: `{rbsMethod.name}` has an RBS signature but no `def self.{rbsMethod.name}` in the Ruby for `{m.name}`"
    let importedInstanceNames (className : String) : List String :=
      (modules.find? (·.name == className)).map (fun m => (m.methods.filter (·.isInstance)).map (·.name)) |>.getD []
    let roots : List RbType :=
      (modules.filter (·.isClass)).map (fun m => RbType.named m.name) ++
        signatures.flatMap fun (_, sigs) => sigs.flatMap fun (_, (paramPairs, ret)) => ret :: paramPairs.map (·.2)
    let askedOracles := modules.flatMap fun m => m.methods.flatMap fun method => method.body.flatMap askedCallsStmt
    let tables ← (collectTypeTables env importedInstanceNames askedOracles roots).mapError (s!"{rbsPath}: {·}")
    let methodTable (m : RbModule) (sigs : List (RbMethod × (List (RbParam × RbType) × RbType))) : List (String × MethodInfo) :=
      sigs.map fun (method, (paramPairs, ret)) =>
        let specs : List ParamSpec := paramPairs.map fun (p, rbTy) =>
          { name := p.name, ty := rbTypeToTy env rbTy, kind := p.kind }
        (method.name, { coreName := s!"{m.name}.{method.name}"
                        paramTypes := specs.map (·.ty)
                        paramSpecs := specs
                        returnType := rbTypeToTy env ret
                        isInstance := method.isInstance })
    let allMethods := signatures.map fun (m, sigs) => (m.name, methodTable m sigs)
    let allConstructors := modules.filterMap fun m => m.constructor.map (m.name, ·)
    let allConstants := modules.map fun m => (m.name, m.constants)
    let mut lifted : List (Decl × RMethod) := []
    for (m, sigs) in signatures do
      let context : ElabContext :=
        { path := "", container := m.name, isClass := m.isClass, rbs := env, tables
          methods := methodTable m sigs, allMethods, allConstructors, allConstants }
      let mut helperPairs : List (Decl × RMethod) := []
      for (method, _) in sigs do
        let some info := (methodTable m sigs).lookup method.name | throw "internal error: method without info"
        let (pair, helpers) ← liftMethod fuel' context method info
        lifted := lifted ++ [pair]
        helperPairs := helperPairs ++ helpers
      lifted := lifted ++ helperPairs.foldl (fun acc pair => if acc.any (·.1.name == pair.1.name) || lifted.any (·.1.name == pair.1.name) then acc else acc ++ [pair]) []
    let core ← (orderByDependency (lifted.map (·.1))).mapError fun message => s!"{(inputs.head?.map (·.1)).getD rbsPath}: {message}"
    let reading : RProgram :=
      { adts := tables.adts, decls := core.filterMap fun d => (lifted.find? (·.1.name == d.name)).map (·.2) }
    let coreProgram : Prog := { adts := tables.adts, decls := core }
    -- Translation validation: compiling the Lean reading must give exactly the Ruby reading.
    for (decl, rubyDecl) in (compileProg coreProgram).decls.zip reading.decls do
      unless decl == rubyDecl do
        throw s!"internal error: the Lean reading of `{decl.name}` does not compile to its Ruby reading; this is a bug in lean_ruby, not in your code"
    unless compileProg coreProgram == reading do
      throw "internal error: the compiled Lean reading differs from the Ruby reading; this is a bug in lean_ruby, not in your code"
    pure { moduleName := firstModule.name, containers := modules.map fun m => (m.name, m.isClass)
           core := coreProgram, reading }

/-- `rbsPath` only appears in messages. Each module is `(path of its Ruby file, module)`. -/
def liftProgram (rbsPath : String) (inputs : List (String × RbModule)) (env : RbsEnv) :
    Except String ImportedProgram :=
  liftProgramWithFuel 4096 rbsPath inputs env

end LeanRuby.RubyImport
